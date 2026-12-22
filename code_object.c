/**
 * @file code_object.c
 * @brief Code object management and GC integration
 *
 * This file manages compiled code objects - their creation, destruction,
 * and integration with the garbage collector.
 *
 * ## Code Object Lifecycle
 * 1. code_new() creates a new code object and registers it with GC
 * 2. Compiler fills in bytecode, constants, and children
 * 3. GC updates constants during collection (gc_update_all_code_objects)
 * 4. gc_sweep_code_objects() frees unreachable code objects
 */

#include "bytecode.h"
#include "compile_internal.h"
#include "context.h"
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// ============================================================================
// Code Object Registry
// ============================================================================

// Global registry of all code objects for GC integration
code_object *code_object_registry = NULL;

// Membership set over the same objects. The list above is what the GC walks;
// this answers "is this pointer a live code object" without walking it.
// That question is asked on every call to a bytecode closure - it is how a
// corrupt cell is stopped from being dereferenced as a code object - and as a
// list walk it cost time proportional to how early the callee was defined,
// since registration prepends. Measured at 2M calls: 9.7s for a procedure
// defined early in stdlib.scm against 2.2s for one defined late.
static code_object **code_set;
static size_t code_set_cap;      // power of two, 0 until first use
static size_t code_set_used;     // live entries
static size_t code_set_occupied; // live entries plus tombstones
// Set when an allocation failure left a registered object out of the table.
// While it is set the table is missing entries, so it cannot answer "no" -
// lookups fall back to the registry list until a rebuild succeeds.
static bool code_set_incomplete;
#define CODE_SET_TOMBSTONE ((code_object *)(uintptr_t)1)

static size_t code_set_start(size_t cap, const code_object *code)
{
    uintptr_t v = (uintptr_t)code >> 4;
    v *= 0x9E3779B97F4A7C15ull;
    return (size_t)v & (cap - 1);
}

// Insert position: a tombstone is a fine place to land.
static size_t code_set_slot_insert(code_object **table, size_t cap,
                                   const code_object *code)
{
    size_t i = code_set_start(cap, code);
    while (table[i] && table[i] != CODE_SET_TOMBSTONE && table[i] != code)
        i = (i + 1) & (cap - 1);
    return i;
}

// Lookup position: a tombstone must NOT stop the probe, or an entry inserted
// after one was created becomes invisible - which reports a live code object
// as unregistered and fails every call into it.
static size_t code_set_slot_find(code_object **table, size_t cap,
                                 const code_object *code)
{
    size_t i = code_set_start(cap, code);
    while (table[i] && table[i] != code)
        i = (i + 1) & (cap - 1);
    return i;
}

static bool code_set_alloc_always_fails;

void code_set_force_alloc_failure(bool fail)
{
    code_set_alloc_always_fails = fail;
}

// Rebuild the table from code_object_registry, not from the old table. The
// list is the authoritative membership: code_register puts an object on it
// before adding to the set, and code_unregister removes from both. Rebuilding
// from the list is therefore identical in the ordinary case, and it is what
// lets a table that lost entries to a failed allocation heal - rehashing the
// old table would only carry the loss forward.
static bool code_set_grow(void)
{
    size_t live = 0;
    for (const code_object *c = code_object_registry; c; c = c->gc_next)
        live++;
    size_t cap = code_set_cap ? code_set_cap : 256;
    while (cap < (live + 1) * 2)
        cap *= 2;
    code_object **table =
        code_set_alloc_always_fails ? NULL : calloc(cap, sizeof(code_object *));
    if (!table)
        return false;
    for (code_object *c = code_object_registry; c; c = c->gc_next)
        table[code_set_slot_insert(table, cap, c)] = c;
    free(code_set);
    code_set = table;
    code_set_cap = cap;
    code_set_used = live;
    code_set_occupied = live; // rehashing drops the tombstones
    code_set_incomplete = false;
    return true;
}

static void code_set_add(code_object *code)
{
    // Tombstones count here, not just live entries. A long session registers
    // and sweeps code objects continuously; if only live entries were counted
    // the table would never rehash, tombstones would fill every slot, and the
    // lookup probe - which cannot stop at one - would spin forever looking for
    // an empty slot that no longer exists.
    // A previous failure leaves entries missing, so keep retrying the rebuild
    // until one succeeds; nothing else restores them.
    if (code_set_incomplete || code_set_occupied + 1 > code_set_cap / 2) {
        if (!code_set_grow()) {
            // The caller has already put this object on the registry list, so
            // it stays reachable, but the table no longer mirrors that list.
            code_set_incomplete = true;
            return;
        }
    }
    size_t i = code_set_slot_insert(code_set, code_set_cap, code);
    if (code_set[i] == code)
        return;
    if (!code_set[i])
        code_set_occupied++; // an empty slot, not a reused tombstone
    code_set[i] = code;
    code_set_used++;
}

// Every call into a closure confirms its code object is registered. Most
// calls go to a few code objects at a time, so a small direct-mapped table of
// recently confirmed members answers them without probing the full set, which
// is large enough to live outside the first-level cache. An object leaves it
// with the set, here - on code_unregister and on the sweep, which frees
// without unregistering. A swept address left in it would make the next
// code object malloc puts there look registered, so code_register would
// never add it and the collector would never trace its constants.
#define CODE_RECENT_SLOTS 64
static const code_object *code_recent[CODE_RECENT_SLOTS];

static void code_set_remove(const code_object *code)
{
    size_t recent = code_set_start(CODE_RECENT_SLOTS, code);
    if (code_recent[recent] == code)
        code_recent[recent] = NULL;
    if (!code_set_cap)
        return;
    size_t i = code_set_slot_find(code_set, code_set_cap, code);
    if (code_set[i] == code) {
        code_set[i] = CODE_SET_TOMBSTONE;
        code_set_used--;
    }
}

// Registrations since the last sweep, how many objects survived it, and the
// full-collection count it ran at. gc_sweep_code_objects_if_due uses them to
// rate-limit sweeps from inside a run.
static size_t code_objects_since_sweep;
static size_t code_objects_live_after_sweep;
static unsigned major_collections_at_last_sweep;

// Register a code object with the GC registry
void code_register(code_object *code)
{
    if (!code || code_object_is_registered(code))
        return;
    code->gc_next = code_object_registry;
    code_object_registry = code;
    code_set_add(code);
    code_objects_since_sweep++;
}

static void code_unregister(code_object *code)
{
    code_object **prev = &code_object_registry;
    while (*prev) {
        if (*prev == code) {
            *prev = code->gc_next;
            code->gc_next = NULL;
            code_set_remove(code);
            return;
        }
        prev = &(*prev)->gc_next;
    }
}

static bool code_arrays_well_formed(const code_object *code)
{
    return code && code->code_len <= code->code_cap &&
           code->const_len <= code->const_cap &&
           code->children_len <= code->children_cap &&
           (code->code_len == 0 || code->code != NULL) &&
           (code->const_len == 0 || code->constants != NULL) &&
           (code->children_len == 0 || code->children != NULL);
}

// A child can be shared by more than one code object (the public code-object
// API permits DAGs, not just trees).  Only release it once no registered
// parent still owns a reference to it.
static bool code_has_registered_parent(const code_object *child)
{
    for (code_object *parent = code_object_registry; parent;
         parent = parent->gc_next) {
        if (!code_arrays_well_formed(parent))
            continue;
        for (unsigned i = 0; i < parent->children_len; i++) {
            if (parent->children[i] == child)
                return true;
        }
    }
    return false;
}

// ============================================================================
// Code Object Creation and Destruction
// ============================================================================

static void code_destroy_shallow(code_object *code)
{
    if (!code)
        return;
    free(code->code);
    free(code->constants);
    free(code->const_slots);
    free(code->children);
    free(code->instruction_boundaries);
    free(code->ic_entries);
    free(code->fast);
    if (code->source)
        free(code->source->line_table);
    free(code->source);
    free(code);
}

static void drop_translation(code_object *code)
{
    free(code->fast);
    code->fast = NULL;
    code->fast_argc = CODE_NO_FAST_CALL;
    code->fast_rest = false;
    code->heat = 0;
}

void code_unverify(code_object *code)
{
    code->verified = false;
    drop_translation(code);
}

void code_become(code_object *code, code_object *other)
{
    code_object old = *code;
    *code = *other;
    code->source = old.source;
    code->source_line = old.source_line;
    code->closures = old.closures;
    old.source = other->source;
    // Each keeps its place in the registry.
    code->gc_next = old.gc_next;
    code->gc_marked = old.gc_marked;
    code->gc_updating = old.gc_updating;
    old.gc_next = other->gc_next;
    old.gc_marked = other->gc_marked;
    old.gc_updating = other->gc_updating;
    *other = old;
}

void code_drop_all_translations(void)
{
    for (code_object *c = code_object_registry; c; c = c->gc_next)
        drop_translation(c);
}

code_object *code_new(void)
{
    code_object *c = checked_calloc_array(1, sizeof(code_object));
    if (!c)
        return NULL;

    code_unverify(c);
    c->code_cap = 64;
    c->code = checked_malloc_array(c->code_cap, sizeof(unsigned));
    if (!c->code) {
        code_destroy_shallow(c);
        return NULL;
    }

    c->const_cap = 16;
    c->constants = checked_malloc_array(c->const_cap, sizeof(unsigned));
    if (!c->constants) {
        code_destroy_shallow(c);
        return NULL;
    }

    c->children_cap = 4;
    c->children = checked_malloc_array(c->children_cap, sizeof(code_object *));
    if (!c->children) {
        code_destroy_shallow(c);
        return NULL;
    }

    // Register with GC
    code_register(c);
    return c;
}

void code_free(code_object *code)
{
    if (!code || !code_object_is_registered(code))
        return;
    code_unregister(code);
    if (code->children_len <= code->children_cap && code->children) {
        for (unsigned i = 0; i < code->children_len; i++) {
            code_object *child = code->children[i];
            if (!code_has_registered_parent(child))
                code_free(child);
        }
    }
    code_destroy_shallow(code);
}

// ============================================================================
// Code Object Mutation
// ============================================================================

void code_emit(code_object *code, unsigned instr)
{
    if (!code)
        lisp_panic("code_emit: null code object");
    code_unverify(code);
    if (code->code_len >= code->code_cap) {
        unsigned new_cap =
            checked_grow_capacity(code->code_cap, sizeof(unsigned),
                                  "code_emit: capacity overflow");
        unsigned *new_code =
            checked_realloc_array(code->code, new_cap, sizeof(unsigned));
        if (!new_code) {
            lisp_panic("code_emit: realloc failed");
        }
        code->code = new_code;
        code->code_cap = new_cap;
    }
    code->code[code->code_len++] = instr;
}

void code_release_const_index(code_object *code)
{
    free(code->const_slots);
    code->const_slots = NULL;
    code->const_slot_cap = 0;
    code->const_slots_stale = false;
}

// A zero slot is empty. Occupied slots store the pool offset plus one.
static unsigned *code_const_slot(code_object *code, unsigned val)
{
    unsigned mask = code->const_slot_cap - 1;
    uint32_t hash = (uint32_t)val;
    hash ^= hash >> 16;
    hash *= UINT32_C(0x7feb352d);
    hash ^= hash >> 15;
    unsigned pos = hash & mask;
    while (code->const_slots[pos] &&
           code->constants[code->const_slots[pos] - 1] != val)
        pos = (pos + 1) & mask;
    return &code->const_slots[pos];
}

static bool code_prepare_const_index(code_object *code)
{
    if (code->const_len < 32)
        return false;

    unsigned capacity = code->const_slot_cap;
    if (code->const_len >= capacity / 2) {
        capacity = 128;
        while (code->const_len >= capacity / 2) {
            if (capacity > UINT_MAX / 2) {
                code_release_const_index(code);
                return false;
            }
            capacity *= 2;
        }
        unsigned *slots = checked_calloc_array(capacity, sizeof(*slots));
        code_release_const_index(code);
        if (!slots)
            return false;
        code->const_slots = slots;
        code->const_slot_cap = capacity;
    } else if (code->const_slots_stale) {
        memset(code->const_slots, 0, capacity * sizeof(*code->const_slots));
    } else {
        return true;
    }

    for (unsigned i = 0; i < code->const_len; i++) {
        unsigned *slot = code_const_slot(code, code->constants[i]);
        if (!*slot)
            *slot = i + 1;
    }
    code->const_slots_stale = false;
    return true;
}

unsigned code_add_const(code_object *code, unsigned val)
{
    if (!code)
        lisp_panic("code_add_const: null code object");
    // Constant slots do not change instruction boundaries or jump targets.
    unsigned *slot = NULL;
    if (code_prepare_const_index(code)) {
        slot = code_const_slot(code, val);
        if (*slot)
            return *slot - 1;
    } else {
        for (unsigned i = 0; i < code->const_len; i++) {
            if (code->constants[i] == val)
                return i;
        }
    }
    if (code->const_len >= code->const_cap) {
        unsigned new_cap =
            checked_grow_capacity(code->const_cap, sizeof(unsigned),
                                  "code_add_const: capacity overflow");
        unsigned *new_consts =
            checked_realloc_array(code->constants, new_cap, sizeof(unsigned));
        if (!new_consts) {
            lisp_panic("code_add_const: realloc failed");
        }
        code->constants = new_consts;
        code->const_cap = new_cap;
    }
    code->constants[code->const_len] = val;
    if (slot)
        *slot = code->const_len + 1;
    return code->const_len++;
}

unsigned code_add_child(code_object *code, code_object *child)
{
    if (!code)
        lisp_panic("code_add_child: null code object");
    if (code->children_len >= code->children_cap) {
        unsigned new_cap =
            checked_grow_capacity(code->children_cap, sizeof(code_object *),
                                  "code_add_child: capacity overflow");
        code_object **new_children = checked_realloc_array(
            code->children, new_cap, sizeof(code_object *));
        if (!new_children) {
            lisp_panic("code_add_child: realloc failed");
        }
        code->children = new_children;
        code->children_cap = new_cap;
    }
    code->children[code->children_len] = child;
    return code->children_len++;
}

unsigned code_current_pos(code_object *code)
{
    return code->code_len;
}

void code_patch(code_object *code, unsigned pos, unsigned val)
{
    if (!code || pos >= code->code_len)
        lisp_panic("code_patch: position out of bounds");
    if (code->code[pos] == val)
        return;
    code_unverify(code);
    code->code[pos] = val;
}

// Count entries at or before ip, including every entry at a shared offset.
static unsigned code_line_entry_count_at(const code_source *src, unsigned ip)
{
    unsigned lo = 0, hi = src ? src->line_table_len / 2 : 0;
    while (lo < hi) {
        unsigned mid = lo + (hi - lo) / 2;
        if (src->line_table[2 * mid] <= ip)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}

void code_truncate(code_object *code, unsigned code_len, unsigned children_len)
{
    if (!code || code_len > code->code_len ||
        children_len > code->children_len)
        lisp_panic("code_truncate: length out of bounds");
    if (code_len != code->code_len)
        code_unverify(code);
    code->code_len = code_len;
    // Keep the line at the truncation point for replacement instructions.
    code_source *src = code->source;
    if (src && src->line_table_len >= 2 &&
        src->line_table[src->line_table_len - 2] > code_len)
        src->line_table_len = 2 * code_line_entry_count_at(src, code_len);
    // Dropped children are unreferenced from here on; the top-level code
    // sweep reclaims them like any other unreachable code object.
    code->children_len = children_len;
}

code_source *code_source_of(code_object *code)
{
    if (!code->source)
        code->source = calloc(1, sizeof(code_source));
    return code->source;
}

void code_note_line(code_object *code, unsigned line)
{
    if (!code || !line)
        return;
    code_source *src = code_source_of(code);
    if (!src)
        return; // debugging information only
    if (src->line_table_len >= 2) {
        unsigned last = src->line_table_len - 2;
        if (src->line_table[last + 1] == line)
            return;
        if (src->line_table[last] == code->code_len) {
            if (last >= 2 && src->line_table[last - 1] == line)
                src->line_table_len -= 2;
            else
                src->line_table[last + 1] = line;
            return;
        }
    }
    if (src->line_table_cap - src->line_table_len < 2) {
        if (src->line_table_cap > UINT_MAX / 2)
            return; // Source lines are best-effort debugging information.
        unsigned cap = src->line_table_cap ? src->line_table_cap * 2 : 16;
        unsigned *table =
            checked_realloc_array(src->line_table, cap, sizeof(unsigned));
        if (!table)
            return;
        src->line_table = table;
        src->line_table_cap = cap;
    }
    src->line_table[src->line_table_len++] = code->code_len;
    src->line_table[src->line_table_len++] = line;
}

unsigned code_line_at(const code_object *code, unsigned ip)
{
    if (!code)
        return 0;
    const code_source *src = code->source;
    unsigned count = code_line_entry_count_at(src, ip);
    return count ? src->line_table[2 * count - 1] : code->source_line;
}

// ============================================================================
// GC Integration
// ============================================================================

static void gc_move_code_constants(code_object *code, unsigned (*move)(unsigned))
{
    for (unsigned i = 0; i < code->const_len; i++) {
        unsigned before = code->constants[i];
        unsigned after = move(before);
        code->constants[i] = after;
        if (code->const_slots && before != after)
            code->const_slots_stale = true;
    }
}

static void gc_collect_code_inner(code_object *code)
{
    if (!code || !code_object_is_registered(code) ||
        !code_arrays_well_formed(code) || code->gc_updating)
        return;

    code->gc_updating = true;

    // Collect constants
    gc_move_code_constants(code, collect);

    // Recursively collect children
    for (unsigned i = 0; i < code->children_len; i++) {
        gc_collect_code_inner(code->children[i]);
    }
}

unsigned gc_collect_code(code_object *code)
{
    gc_collect_code_inner(code);

    // Clear the temporary traversal marks, including in the unlikely case
    // that an invalid child graph prevented a normal recursive unwind.
    for (code_object *it = code_object_registry; it; it = it->gc_next)
        it->gc_updating = false;
    return 0;
}

// Update all code object constants during GC
// Called from gc() in context.c BEFORE the scan phase
void gc_update_all_code_objects(void)
{
    for (code_object *code = code_object_registry; code; code = code->gc_next) {
        if (!code_arrays_well_formed(code))
            continue;
        // Collect constants - the scan phase will then process their CAR/CDR
        gc_move_code_constants(code, collect);
    }
}

void minor_gc_update_all_code_objects(void)
{
    for (code_object *code = code_object_registry; code; code = code->gc_next) {
        if (!code_arrays_well_formed(code))
            continue;
        gc_move_code_constants(code, collect_to_old);
    }
}

// Mark a code object and all its children as reachable
static void mark_code_object(code_object *code)
{
    if (!code || !code_object_is_registered(code) ||
        !code_arrays_well_formed(code) || code->gc_marked)
        return;
    code->gc_marked = true;
    // Mark children recursively
    for (unsigned i = 0; i < code->children_len; i++) {
        mark_code_object(code->children[i]);
    }
}

bool code_object_is_registered(const code_object *needle)
{
    // Deleted slots are not objects. A malformed closure pointer equal to
    // the marker must never compare as a successful membership-table hit.
    if (!needle || needle == CODE_SET_TOMBSTONE)
        return false;
    size_t recent = code_set_start(CODE_RECENT_SLOTS, needle);
    if (code_recent[recent] == needle)
        return true;
    // Only trust the table while it holds every registered object. A miss in
    // an incomplete table is not an answer: it would report a live object as
    // unregistered, and the GC would then sweep something still reachable.
    bool found = false;
    if (code_set_cap && !code_set_incomplete) {
        found = code_set[code_set_slot_find(code_set, code_set_cap, needle)] ==
                needle;
    } else {
        for (code_object *code = code_object_registry; code;
             code = code->gc_next) {
            if (code == needle) {
                found = true;
                break;
            }
        }
    }
    if (found)
        code_recent[recent] = needle;
    return found;
}

static void mark_registered_code_object(code_object *code)
{
    if (code_object_is_registered(code))
        mark_code_object(code);
}

static void mark_vm_continuation_code(vm_continuation *cont)
{
    if (!vm_continuation_is_registered(cont))
        return;
    mark_registered_code_object(cont->code);
    if (!cont->frames || cont->fp > VM_MAX_FRAMES_SIZE)
        return;
    for (unsigned i = 0; i < cont->fp; i++) {
        mark_registered_code_object(cont->frames[i].code);
    }
}

// Mark the code of every closure and VM continuation in cells [start, end).
static void mark_code_in_cells(unsigned start, unsigned end)
{
    for (unsigned i = start; i < end; i++) {
        if (CELL_TYPE(i) == BT_CLOSURE)
            mark_registered_code_object((code_object *)CELL_PTR(i));
        else if (is_vm_continuation_object(i))
            mark_vm_continuation_code((vm_continuation *)CELL_PTR(i));
    }
}

// Code reachable from a running VM: its current code object and the code
// every saved frame returns into. Neither needs a closure on the heap: a
// top-level form or an eval'd expression is executed without one.
static void mark_active_vm_code(void)
{
    for (vm_state *vm = get_active_vm(); vm; vm = vm->parent) {
        mark_registered_code_object(vm->code);
        if (!vm->frames || vm->fp > vm->frames_cap)
            continue;
        for (unsigned i = 0; i < vm->fp; i++)
            mark_registered_code_object(vm->frames[i].code);
    }
}

// Sweep unreachable code objects.
//
// Reachability is the pinned objects, the code of every closure and VM
// continuation cell in the allocated heap (live or not yet collected, so the
// scan is conservative), and the code of every active VM frame. That set is
// complete only where no C caller holds a code object outside those places,
// such as a freshly compiled unit not yet installed in a frame. The callers
// are main.c between top-level forms, and gc_sweep_code_objects_if_due at the
// start of an in-VM eval or load step, before compiling anything.
void gc_sweep_code_objects(void)
{
    // First, clear all marks (pinned objects stay marked forever)
    for (code_object *code = code_object_registry; code; code = code->gc_next) {
        code->gc_marked = code->gc_pinned;
    }
    mark_active_vm_code();

    // Walk the heap: the old generation, then the nursery if generational
    // GC is enabled.
    mark_code_in_cells(ctx.mmin, ctx.hptr);
    if (ctx.card_table)
        mark_code_in_cells(ctx.nursery_start, ctx.nursery_ptr);

    // Sweep: remove unreachable code objects from registry
    size_t live = 0;
    code_object **prev = &code_object_registry;
    while (*prev) {
        code_object *code = *prev;
        if (!code->gc_marked) {
            // Unlink from registry
            *prev = code->gc_next;
            // and from the membership set, or its address stays in there
            // after the free. malloc reuses addresses, so the next code
            // object allocated there would look already-registered, never be
            // added to the registry, and never be traced by the GC.
            code_set_remove(code);
            // Free the code object (but not children - they're in registry too)
            code_destroy_shallow(code);
        } else {
            prev = &code->gc_next;
            live++;
        }
    }
    code_objects_since_sweep = 0;
    code_objects_live_after_sweep = live;
    major_collections_at_last_sweep = ctx.major_gc_count;
}

// A long-running form that calls eval or load in a loop never returns to
// main.c's between-forms sweep, so its compiled units would accumulate, and
// keep their constants alive as GC roots, until the form finished. Sweep from
// inside the run once new code exists and either a full collection has run
// since the last sweep (the sweep's heap scan is no more work than that
// collection was; minor collections are too frequent to pay for it) or the
// registry has grown enough to amortise the scan on its own.
// Nonzero while Scheme code runs on behalf of the compiler - a procedural
// macro transformer, or a define-macro body, applied while a unit is being
// compiled. That unit's code objects are registered but held only by the
// compiler's C locals, so the reachability scan below would free them under
// it; a nested VM run reaching one of the safe points (eval, load) must not
// sweep until the compiler is done.
static int code_sweep_inhibit_depth = 0;

void code_sweep_inhibit(void)
{
    code_sweep_inhibit_depth++;
}

void code_sweep_allow(void)
{
    if (code_sweep_inhibit_depth > 0)
        code_sweep_inhibit_depth--;
}

// After a lisp_panic longjmp, which skips the matching code_sweep_allow.
void code_sweep_inhibit_reset(void)
{
    code_sweep_inhibit_depth = 0;
}

void gc_sweep_code_objects_if_due(void)
{
    if (code_sweep_inhibit_depth > 0)
        return;
    if (code_objects_since_sweep == 0)
        return;
    size_t threshold = code_objects_live_after_sweep;
    if (threshold < 4096)
        threshold = 4096;
    if (ctx.major_gc_count != major_collections_at_last_sweep ||
        code_objects_since_sweep >= threshold)
        gc_sweep_code_objects();
}
