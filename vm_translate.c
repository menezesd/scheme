/**
 * @file vm_translate.c
 * @brief Translation of bytecode for the fast dispatch loop
 *
 * Bytecode is what the compiler finds easy to emit: one operand pushed at a
 * time, and a guard before every primitive it inlines. This rewrites a code
 * object that has turned out to run often into the instructions vm_fast.c
 * executes (listed in vm_internal.h), in two passes:
 *
 *   1. find_depths follows every path through the code, working out how many
 *      values this activation has on the stack at each instruction. That
 *      proves what the loop then need not check: no instruction reaches
 *      below the activation's own values, no local slot is out of bounds,
 *      and max_stack slots are enough. Code for which it does not hold is
 *      left to vm_dispatch, which checks as it goes.
 *   2. emit_all emits the instructions some path reaches. A push of a local
 *      or a constant is not emitted at once but held back, for the
 *      instruction that uses the value to read it from where it is. A test
 *      goes straight to where its answer finally leads, past what `not`,
 *      `and` and `or` compile to.
 *
 * Everything the loop does not do itself becomes a SLOW instruction, and
 * vm_dispatch executes the bytecode instruction it stands for. An
 * instruction made from several stands for the first of them, and vm_dispatch
 * for that one: it carries on until it comes to a place where the loop can
 * be entered again.
 *
 * Guards of names that were never redefined (env_primitive_guard_stable) are
 * left out. When such a name is redefined after all, every translation is
 * dropped (vm_drop_translations).
 */

#include "bytecode.h"
#include "compile_internal.h"
#include "context.h"
#include "env.h"
#include "eval_internal.h"
#include "macros.h"
#include "prim_internal.h"
#include "primitives.h"
#include "vm_internal.h"
#include <stdlib.h>
#include <string.h>

unsigned vm_translation_threshold(void)
{
    static unsigned threshold;
    static bool known;
    if (!known) {
        threshold = parse_runtime_count(getenv("VESPER_TRANSLATE_AT"), 2);
        known = true;
    }
    return threshold;
}

// A push held back: of a local slot; of an immediate - a fixnum, or a
// permanent cell, which no collection moves - or of another constant, by its
// index, which only a few instructions can take from where it is.
enum pending_kind { PENDING_LOCAL, PENDING_IMMEDIATE, PENDING_CONSTANT };
struct pending {
    enum pending_kind kind;
    unsigned value;
    unsigned ip;
};
#define MAX_PENDING 8

// A word of the output that says how far to move pc, from the start of the
// instruction at `from` to where target is.
struct fixup {
    unsigned word;
    unsigned from;
    unsigned target;
};

struct translator {
    code_object *code;
    // For each instruction pointer: the values on the stack there and 1, or
    // 0 if no path reaches it; and whether it is jumped to.
    unsigned *depths;
    bool *is_target;
    unsigned max_depth;

    // The translation: the map of instruction pointers, then instructions.
    unsigned *out;
    unsigned len;
    unsigned cap;
    struct fixup *fixups;
    unsigned fixup_len;
    unsigned fixup_cap;
    struct pending pending[MAX_PENDING];
    unsigned pending_len;
    // Did the instruction just emitted leave no way on to the next?
    bool ended;
    // Is it a copy, made for a jump to it (see emit_jump)?
    bool copying;
    bool fixed_env; // see code_object
    bool failed; // out of memory, or not what was expected
};

// ============================================================================
// Stack depths
// ============================================================================

// How many values an instruction takes off the stack and puts on it. False
// for one whose effect is not that simple, or not known.
static bool stack_effect(const code_object *code, const unsigned *instruction,
                         unsigned *pops, unsigned *pushes)
{
    *pops = 0;
    *pushes = 0;
    switch (instruction[0]) {
    case OP_CONST:
    case OP_LOOKUP:
    case OP_CLOSURE:
    case OP_PUSHCONT:
    case OP_LOCAL_GET:
    case OP_LOCAL_GET0:
    case OP_LOCAL_GET1:
    case OP_LOCAL_GET2:
    case OP_LOCAL_GET3:
        *pushes = 1;
        return true;
    case OP_POP:
    case OP_DEFINE:
    case OP_INIT:
    case OP_DEFSYNTAX:
    case OP_SET_VOID:
    case OP_LOCAL_SET_VOID:
    case OP_JUMPIF:
    case OP_JUMPIFNOT:
    case OP_JUMPIFNULL:
    case OP_JUMPIFNOTNULL:
    case OP_JUMPIFZERO:
    case OP_JUMPIFNOTZERO:
    case OP_RETURN:
    case OP_RETURN_LOCALS:
    case OP_TRMC_APPEND:
    case OP_TRMC_SPLICE:
    case OP_TRMC_PUSH:
        *pops = 1;
        return true;
    case OP_LT_JUMPIFNOT:
    case OP_GT_JUMPIFNOT:
    case OP_LE_JUMPIFNOT:
    case OP_GE_JUMPIFNOT:
    case OP_NUMEQ_JUMPIFNOT:
        *pops = 2;
        return true;
    case OP_JUMP:
    case OP_DEFINE_ALIAS:
    case OP_DEFINE_ALIAS_REF:
    case OP_PUSHENV:
    case OP_POPENV:
    case OP_LETREC_MARK:
    case OP_LETREC_DONE:
    case OP_GUARD_PRIMITIVE:
    case OP_HALT:
        return true;
    case OP_BINDENV:
        *pops = instruction[2];
        return instruction[1] < code->const_len;
    case OP_DUP:
        *pops = 1;
        *pushes = 2;
        return true;
    case OP_SWAP:
        *pops = *pushes = 2;
        return true;
    case OP_SET:
    case OP_LOCAL_SET:
    case OP_CALLCC:
    case OP_CAR:
    case OP_CDR:
    case OP_CAAR:
    case OP_CADR:
    case OP_CDAR:
    case OP_CDDR:
    case OP_NULLP:
    case OP_PAIRP:
    case OP_NOT:
    case OP_ADD1:
    case OP_SUB1:
    case OP_ZEROP:
    case OP_ABS:
    case OP_LIST1:
    case OP_SYMBOLP:
    case OP_NUMBERP:
    case OP_STRINGP:
    case OP_VECTORP:
    case OP_BOOLEANP:
    case OP_LISTP:
    case OP_INTEGERP:
    case OP_LENGTH:
    case OP_REVERSE:
    case OP_VECTORLEN:
        *pops = *pushes = 1;
        return true;
    case OP_CONS:
    case OP_EQ:
    case OP_ADD:
    case OP_SUB:
    case OP_MUL:
    case OP_DIV:
    case OP_MOD:
    case OP_LT:
    case OP_GT:
    case OP_LE:
    case OP_GE:
    case OP_NUMEQ:
    case OP_SETCAR:
    case OP_SETCDR:
    case OP_LIST2:
    case OP_APPEND:
    case OP_VECTORREF:
    case OP_RECORDOF:
    case OP_CWV_FINISH:
        *pops = 2;
        *pushes = 1;
        return true;
    case OP_LIST3:
    case OP_VECTORSET:
        *pops = 3;
        *pushes = 1;
        return true;
    case OP_RECORDREF:
        *pops = 4;
        *pushes = 1;
        return true;
    case OP_LISTN:
        *pops = instruction[1];
        *pushes = 1;
        return true;
    case OP_PRIM:
        *pops = instruction[2] & ~PRIM_TAIL_FLAG;
        *pushes = 1;
        return true;
    case OP_CALL:
    case OP_TAILCALL:
    case OP_TAILCALL_TRMC:
        if (instruction[1] == UINT_MAX)
            return false;
        *pops = instruction[1] + 1;
        *pushes = 1;
        return true;
    case OP_RECURSE:
        if (instruction[2] == UINT_MAX)
            return false;
        *pops = instruction[2] + 1;
        *pushes = 1;
        return true;
    case OP_RESERVE_LOCALS:
        *pushes = instruction[1];
        return true;
    case OP_TRMC_INIT:
        *pushes = code->trmc_mode == TRMC_MODE_HOLE ? 2 : 1;
        return true;
    default:
        return false;
    }
}

// The local slot an instruction uses, or -1.
static int64_t local_slot(const unsigned *instruction)
{
    switch (instruction[0]) {
    case OP_LOCAL_GET:
    case OP_LOCAL_SET:
    case OP_LOCAL_SET_VOID:
        return instruction[1];
    case OP_LOCAL_GET0:
    case OP_LOCAL_GET1:
    case OP_LOCAL_GET2:
    case OP_LOCAL_GET3:
        return instruction[0] - OP_LOCAL_GET0;
    default:
        return -1;
    }
}

static unsigned trmc_slots(const code_object *code)
{
    return code->trmc_mode == TRMC_MODE_HOLE   ? 2
           : code->trmc_mode == TRMC_MODE_FOLD ? 1
                                               : 0;
}

// The values an activation starts with: its stack-local arguments, or what
// call-with-values leaves for its finisher.
static unsigned initial_depth(const code_object *code)
{
    if (code->code[0] == OP_CWV_FINISH)
        return 2;
    return code->use_locals ? code->arity + code->has_rest : 0;
}

// Where control goes from target: past any jumps that are all there is.
static unsigned jump_destination(const code_object *code, unsigned target)
{
    for (unsigned i = 0; i < 8 && target < code->code_len &&
                         code->code[target] == OP_JUMP;
         i++)
        target = code->code[target + 1];
    return target;
}

// Note that a path reaches ip with depth values on the stack. False if
// another reaches it with a different number, or there are too many.
static bool reach(struct translator *t, unsigned ip, unsigned depth,
                  unsigned *work, unsigned *work_len)
{
    if (depth > VM_MAX_STACK_SIZE / 2)
        return false;
    if (t->depths[ip])
        return t->depths[ip] == depth + 1;
    t->depths[ip] = depth + 1;
    if (depth > t->max_depth)
        t->max_depth = depth;
    work[(*work_len)++] = ip;
    return true;
}

static bool find_depths(struct translator *t)
{
    const code_object *code = t->code;
    if (code->use_locals && code->optional_max_plus_one)
        return false;
    // Each instruction is put here once, when first reached.
    unsigned *work = checked_malloc_array((size_t)code->code_len + 1,
                                          sizeof(*work));
    if (!work)
        return false;
    unsigned work_len = 0;
    t->fixed_env = code->use_locals;
    bool ok = reach(t, 0, initial_depth(code), work, &work_len);
    while (ok && work_len) {
        unsigned ip = work[--work_len];
        if (ip == code->code_len)
            continue; // vm_dispatch reports running off the end
        const unsigned *instruction = &code->code[ip];
        unsigned op = instruction[0];
        unsigned depth = t->depths[ip] - 1;
        unsigned pops, pushes;
        int64_t slot = local_slot(instruction);
        if (!stack_effect(code, instruction, &pops, &pushes) || pops > depth ||
            (slot >= 0 && (!code->use_locals ||
                           slot >= depth - (op != OP_LOCAL_GET &&
                                            op < OP_LOCAL_GET0)))) {
            ok = false;
            break;
        }
        t->fixed_env =
            t->fixed_env && op != OP_PUSHENV && op != OP_BINDENV;
        unsigned after = depth - pops + pushes;
        if (is_jump_opcode(op)) {
            unsigned target = instruction[1];
            bool taken = true;
            if (op == OP_RECURSE) {
                // Back to the start of the body, with new parameters.
                if (!code->use_locals)
                    ok = false;
                ok = ok && reach(t, target, initial_depth(code) +
                                                trmc_slots(code),
                                 work, &work_len);
            } else if (op == OP_GUARD_PRIMITIVE) {
                // On to the inlined primitive, or a call of what the name
                // holds and then over it.
                unsigned argc = instruction[4];
                taken = !env_primitive_guard_stable(instruction[2]);
                if (argc > depth)
                    ok = false;
                else if (taken)
                    ok = reach(t, target, depth - argc + 1, work, &work_len);
            } else {
                ok = reach(t, target, after, work, &work_len);
            }
            if (taken) {
                t->is_target[target] = true;
                t->is_target[jump_destination(code, target)] = true;
            }
        }
        if (op != OP_JUMP && op != OP_RETURN && op != OP_RETURN_LOCALS &&
            op != OP_HALT)
            ok = ok && reach(t, ip + instruction_size(op), after, work,
                             &work_len);
    }
    free(work);
    return ok;
}

// ============================================================================
// Emission
// ============================================================================

static void put(struct translator *t, unsigned word)
{
    if (t->len == t->cap) {
        unsigned cap = t->cap * 2;
        unsigned *grown =
            t->failed ? NULL
                      : checked_realloc_array(t->out, cap, sizeof(*grown));
        if (!grown) {
            t->failed = true;
            return;
        }
        t->out = grown;
        t->cap = cap;
    }
    t->out[t->len++] = word;
}

// Start an instruction standing for the bytecode from ip on, which is
// thereby a place where the loop can be entered. Returns where it starts.
static unsigned begin(struct translator *t, enum fast_op op, unsigned ip)
{
    unsigned start = t->len;
    if (!t->copying)
        t->out[ip] = start;
    put(t, op);
    put(t, ip);
    return start;
}

// The distance from the instruction at `from` to the one for target.
static void put_distance(struct translator *t, unsigned from, unsigned target)
{
    if (t->fixup_len == t->fixup_cap) {
        unsigned cap = t->fixup_cap ? t->fixup_cap * 2 : 32;
        struct fixup *grown =
            t->failed ? NULL
                      : checked_realloc_array(t->fixups, cap, sizeof(*grown));
        if (!grown) {
            t->failed = true;
            return;
        }
        t->fixups = grown;
        t->fixup_cap = cap;
    }
    t->fixups[t->fixup_len++] = (struct fixup){t->len, from, target};
    t->is_target[target] = true;
    put(t, 0);
}

static void emit0(struct translator *t, enum fast_op op, unsigned ip)
{
    begin(t, op, ip);
}

static void emit1(struct translator *t, enum fast_op op, unsigned ip,
                  unsigned a)
{
    begin(t, op, ip);
    put(t, a);
}

static void emit2(struct translator *t, enum fast_op op, unsigned ip,
                  unsigned a, unsigned b)
{
    begin(t, op, ip);
    put(t, a);
    put(t, b);
}

// Emit the pushes held back, all but the last `keep`.
static void flush_but(struct translator *t, unsigned keep)
{
    static const enum fast_op push[] = {
        [PENDING_LOCAL] = FAST_PUSH_L,
        [PENDING_IMMEDIATE] = FAST_PUSH_K,
        [PENDING_CONSTANT] = FAST_PUSH_CONST,
    };
    unsigned count = t->pending_len - keep;
    for (unsigned i = 0; i < count; i++) {
        const struct pending *p = &t->pending[i];
        emit1(t, push[p->kind], p->ip, p->value);
    }
    memmove(t->pending, t->pending + count, keep * sizeof(*t->pending));
    t->pending_len = keep;
}

static void hold_back(struct translator *t, struct pending p)
{
    if (t->pending_len == MAX_PENDING)
        flush_but(t, MAX_PENDING - 1);
    t->pending[t->pending_len++] = p;
}

enum operand_form { LOCAL_ONLY, LOCAL_OR_IMMEDIATE };

// Consume the last held push only if the instruction can encode it.
// A constant that still needs a pool lookup must stay on the stack.
static bool take_operand(struct translator *t, struct pending *p,
                         enum operand_form form)
{
    if (!t->pending_len)
        return false;
    struct pending last = t->pending[t->pending_len - 1];
    if (last.kind != PENDING_LOCAL &&
        !(form == LOCAL_OR_IMMEDIATE && last.kind == PENDING_IMMEDIATE))
        return false;
    t->pending_len--;
    *p = last;
    return true;
}

// What becomes of the answer a test or comparison gives.
struct branch {
    bool taken;       // a jump depends on it, rather than its being pushed
    unsigned if_true; // where to go
    unsigned if_false;
};

// Where a value on top of the stack, true or false as truth says, leads from
// `at`, if all that is done with it is to test it; else NOWHERE.
#define NOWHERE UINT_MAX
static unsigned truth_leads_to(const code_object *code, unsigned at, bool truth)
{
    for (unsigned steps = 0; steps < 16 && at < code->code_len; steps++) {
        const unsigned *instruction = &code->code[at];
        unsigned next = at + instruction_size(instruction[0]);
        switch (instruction[0]) {
        case OP_GUARD_PRIMITIVE:
            if (!env_primitive_guard_stable(instruction[2]))
                return NOWHERE;
            at = next; // it is left out
            break;
        case OP_NOT:
            truth = !truth;
            at = next;
            break;
        case OP_JUMP:
            at = instruction[1];
            break;
        case OP_JUMPIF:
        case OP_JUMPIFNOT:
            return (instruction[0] == OP_JUMPIF) == truth ? instruction[1]
                                                          : next;
        case OP_DUP:
            // An `or` jumps with a true value and drops a false one; an `and`
            // the other way round.
            if (next >= code->code_len ||
                (code->code[next] != OP_JUMPIF &&
                 code->code[next] != OP_JUMPIFNOT))
                return NOWHERE;
            if ((code->code[next] == OP_JUMPIF) == truth) {
                at = code->code[next + 1];
                break;
            }
            next += instruction_size(OP_JUMPIF);
            return next < code->code_len && code->code[next] == OP_POP
                       ? next + instruction_size(OP_POP)
                       : NOWHERE;
        default:
            return NOWHERE;
        }
    }
    return NOWHERE;
}

// What becomes of a value that is on top of the stack at ip.
static struct branch branch_on_value(const struct translator *t, unsigned ip)
{
    struct branch b = {.if_true = truth_leads_to(t->code, ip, true),
                       .if_false = truth_leads_to(t->code, ip, false)};
    b.taken = b.if_true != NOWHERE && b.if_false != NOWHERE;
    return b;
}

static void put_branch(struct translator *t, unsigned start, struct branch b)
{
    if (!b.taken)
        return;
    put_distance(t, start, jump_destination(t->code, b.if_true));
    put_distance(t, start, jump_destination(t->code, b.if_false));
    t->ended = true;
}

// An instruction with one operand. op is its S form, followed by the L form.
static void emit_unary(struct translator *t, unsigned op, unsigned ip,
                       struct branch b)
{
    struct pending operand = {PENDING_IMMEDIATE, 0, ip};
    if (take_operand(t, &operand, LOCAL_ONLY))
        op++;
    flush_but(t, 0);
    unsigned start = begin(t, op, operand.ip);
    put(t, operand.value);
    put_branch(t, start, b);
}

// Look through the same stable guard as emit_instruction. Rebinding the
// primitive invalidates the entire translation before it can run again.
static unsigned after_op(const struct translator *t, unsigned ip, unsigned op)
{
    const code_object *code = t->code;
    if (ip < code->code_len && !t->is_target[ip] &&
        code->code[ip] == OP_GUARD_PRIMITIVE &&
        env_primitive_guard_stable(code->code[ip + 2]))
        ip += instruction_size(OP_GUARD_PRIMITIVE);
    if (ip < code->code_len && !t->is_target[ip] && code->code[ip] == op)
        return ip + instruction_size(op);
    return NOWHERE;
}

// Match a local load inside a straight-line arithmetic expression.
static unsigned after_local(const struct translator *t, unsigned ip,
                            unsigned *slot)
{
    if (ip >= t->code->code_len || t->is_target[ip])
        return NOWHERE;
    const unsigned *ins = t->code->code + ip;
    if (*ins != OP_LOCAL_GET && (*ins < OP_LOCAL_GET0 || *ins > OP_LOCAL_GET3))
        return NOWHERE;
    *slot = (unsigned)local_slot(ins);
    return ip + instruction_size(*ins);
}

// An instruction with two. op is its SS form, followed by the others.
static void emit_binary(struct translator *t, unsigned op, unsigned ip,
                        struct branch b, unsigned *next)
{
    // Both operands have been evaluated. A fresh pair immediately
    // projected by car or cdr has no observable identity.
    if (op == FAST_CONS_SS && next) {
        unsigned end = after_op(t, *next, OP_CAR);
        bool first = end != NOWHERE;
        if (first || (end = after_op(t, *next, OP_CDR)) != NOWHERE) {
            if (t->pending_len >= 2) {
                // Neither input has reached the stack. Keep just the
                // chosen value and resume at the original first push.
                struct pending *pair = &t->pending[t->pending_len - 2];
                if (!first) {
                    pair[0].kind = pair[1].kind;
                    pair[0].value = pair[1].value;
                }
                t->pending_len--;
            } else {
                flush_but(t, 0);
                emit0(t, first ? FAST_POP : FAST_TAKE_SECOND, ip);
            }
            *next = end;
            return;
        }
    }
    enum { SS, SL, SK, LL, LK };
    unsigned form = SS;
    unsigned operands[2] = {0, 0};
    struct pending second, first;
    if (take_operand(t, &second, LOCAL_OR_IMMEDIATE)) {
        form = second.kind == PENDING_LOCAL ? SL : SK;
        ip = second.ip;
        operands[0] = second.value;
        if (take_operand(t, &first, LOCAL_ONLY)) {
            form = second.kind == PENDING_LOCAL ? LL : LK;
            ip = first.ip;
            operands[0] = first.value;
            operands[1] = second.value;
        }
    }
    flush_but(t, 0);
    // Arithmetic can write a loop update straight into its destination.
    // All earlier reads (including pending parallel updates) have run.
    if (next && (form == LL || form == LK) && op == FAST_ADD_SS &&
        *next < t->code->code_len && !t->is_target[*next] &&
        t->code->code[*next] == OP_LOCAL_SET_VOID) {
        emit2(t, form == LL ? FAST_ADD_STORE_PROBE : FAST_ADD_STORE_LK,
              ip, operands[0], operands[1]);
        put(t, t->code->code[*next + 1]);
        *next += instruction_size(OP_LOCAL_SET_VOID);
        return;
    }
    // The intermediate has a single use and cannot escape or be observed
    // by a continuation. Keep the original ip for numeric fallback.
    if (next && form == LL && (op == FAST_MUL_SS || op == FAST_SUB_SS)) {
        unsigned end, c, d;
        if (op == FAST_MUL_SS &&
            (end = after_op(t, *next, OP_ADD)) != NOWHERE) {
            emit2(t, FAST_ADD_PRODUCT, ip, operands[0], operands[1]);
            *next = end;
            return;
        }
        unsigned at = after_local(t, *next, &c);
        if (at != NOWHERE && (end = after_op(t, at, OP_ADD)) != NOWHERE) {
            emit2(t, op == FAST_MUL_SS ? FAST_PRODUCT_ADD : FAST_ADD_DIFFERENCE,
                  ip, operands[0], operands[1]);
            put(t, c);
            *next = end;
            return;
        }
        if (op == FAST_MUL_SS && at != NOWHERE &&
            (at = after_local(t, at, &d)) != NOWHERE &&
            (at = after_op(t, at, OP_MUL)) != NOWHERE &&
            (end = after_op(t, at, OP_ADD)) != NOWHERE) {
            emit2(t, FAST_PRODUCT_SUM, ip, operands[0], operands[1]);
            put(t, c);
            put(t, d);
            *next = end;
            return;
        }
    }
    unsigned start = begin(t, op + form, ip);
    put(t, operands[0]);
    put(t, operands[1]);
    put_branch(t, start, b);
}

static const struct branch NO_BRANCH;

// A test, whose S form is op, or the comparison whose SS form is. The
// instruction after it is at next.
static void emit_test(struct translator *t, unsigned op, unsigned ip,
                      unsigned next)
{
    struct branch b = branch_on_value(t, next);
    emit_unary(t, b.taken ? op + (FAST_NOT_BRANCH_S - FAST_NOT_S) : op, ip, b);
}

static void emit_compare(struct translator *t, unsigned op, unsigned ip,
                         unsigned next)
{
    struct branch b = branch_on_value(t, next);
    emit_binary(t, b.taken ? op + (FAST_LT_BRANCH_SS - FAST_LT_SS) : op, ip,
                b, NULL);
}

// A jump to target if the condition holds for the value on top, else on.
static void emit_jump_if(struct translator *t, unsigned op, unsigned ip,
                         unsigned if_true, unsigned if_false)
{
    emit_unary(t, op, ip, (struct branch){true, if_true, if_false});
}

// The words of a variable, whose instruction's first cache word is at `word`.
static bool variable_entry(struct translator *t, unsigned word,
                           unsigned *entry)
{
    struct vm_ic_entry *e = ic_entry_for(t->code, word);
    if (!e)
        return false;
    *entry = (unsigned)(e - t->code->ic_entries);
    return true;
}

static void put_variable(struct translator *t, unsigned symbol, unsigned entry)
{
    put(t, symbol);
    put(t, entry);
    put(t, env_bind_bucket(symbol));
}

static void emit_slow(struct translator *t, unsigned ip)
{
    flush_but(t, 0);
    emit0(t, FAST_SLOW, ip);
}

bool vm_is_plain_primitive(unsigned prim_id)
{
    switch (prim_id) {
    case PLIST:
    case PVALUES:
    case PVECTOR:
    case PVECAPPEND:
    case PINTERACTIONENV:
        return false;
    default:
        return prim_id < PRIM_COUNT &&
               !(primitive_table[prim_id].flags & PRIM_SPECIAL);
    }
}

// A call of a primitive the loop has instructions for. False if it has none.
static bool emit_primitive_op(struct translator *t, unsigned prim_id,
                              unsigned argc, unsigned ip, unsigned next)
{
    unsigned operands;
    switch (prim_id) {
#define UNARY(name) case P##name:
        FAST_PRIM_UNARY_OPS(UNARY)
        FAST_PRIM_TEST_OPS(UNARY)
        operands = 1;
        break;
        FAST_PRIM_BINARY_OPS(UNARY)
        FAST_PRIM_COMPARE_OPS(UNARY)
        operands = 2;
        break;
#undef UNARY
    default:
        return false;
    }
    if (argc != operands)
        return false;

    switch (prim_id) {
#define UNARY(name)                                                            \
    case P##name:                                                              \
        emit_unary(t, FAST_##name##_S, ip, NO_BRANCH);                         \
        break;
#define BINARY(name)                                                           \
    case P##name:                                                              \
        emit_binary(t, FAST_##name##_SS, ip, NO_BRANCH, NULL);                 \
        break;
#define TEST(name)                                                             \
    case P##name:                                                              \
        emit_test(t, FAST_##name##_S, ip, next);                               \
        break;
#define COMPARE(name)                                                          \
    case P##name:                                                              \
        emit_compare(t, FAST_##name##_SS, ip, next);                           \
        break;
        FAST_PRIM_UNARY_OPS(UNARY)
        FAST_PRIM_BINARY_OPS(BINARY)
        FAST_PRIM_TEST_OPS(TEST)
        FAST_PRIM_COMPARE_OPS(COMPARE)
#undef UNARY
#undef BINARY
#undef TEST
#undef COMPARE
    }
    return true;
}

static void emit_primitive(struct translator *t, unsigned ip, unsigned next)
{
    unsigned prim_id = t->code->code[ip + 1];
    unsigned argc = t->code->code[ip + 2] & ~PRIM_TAIL_FLAG;
    bool tail = t->code->code[ip + 2] & PRIM_TAIL_FLAG;
    // A call in tail position may have to freeze the accumulator first
    // (vm_prepare_tailcall).
    if (tail && t->code->trmc_mode != TRMC_MODE_NONE) {
        emit_slow(t, ip);
        return;
    }
    if (emit_primitive_op(t, prim_id, argc, ip, next))
        return;
    flush_but(t, 0);
    if (vm_is_plain_primitive(prim_id)) {
        emit2(t, FAST_PRIM, ip, argc, next);
        put(t, prim_id);
    } else if (prim_id == PVALUES && argc) {
        emit1(t, FAST_VALUES, ip, argc);
    } else if (prim_id == PAPPLY && argc >= 2) {
        emit2(t, tail ? FAST_TAILAPPLY : FAST_APPLY, ip, argc, next);
    } else if (prim_id == PCALLWITHVALUES && argc == 2) {
        emit1(t, tail ? FAST_TAILCALL_WITH_VALUES : FAST_CALL_WITH_VALUES, ip,
              next);
    } else {
        emit0(t, FAST_SLOW, ip);
    }
}

// A return, at ip, of the value on top.
static void emit_return_locals(struct translator *t, unsigned ip)
{
    struct pending value;
    if (t->code->trmc_mode != TRMC_MODE_NONE) {
        flush_but(t, 0);
        emit0(t, FAST_RETURN_TRMC, ip);
    } else if (take_operand(t, &value, LOCAL_OR_IMMEDIATE)) {
        flush_but(t, 0);
        emit1(t,
              value.kind == PENDING_LOCAL ? FAST_RETURN_LOCALS_L
                                          : FAST_RETURN_LOCALS_K,
              value.ip, value.value);
    } else {
        flush_but(t, 0);
        emit0(t, FAST_RETURN_LOCALS_S, ip);
    }
    t->ended = true;
}

static void emit_store(struct translator *t, unsigned ip, unsigned slot)
{
    struct pending value;
    bool held_back = take_operand(t, &value, LOCAL_OR_IMMEDIATE);
    // Any other push held back reads its slot before this changes it.
    flush_but(t, 0);
    if (!held_back) {
        emit1(t, FAST_STORE_S, ip, slot);
        return;
    }
    emit2(t, value.kind == PENDING_LOCAL ? FAST_STORE_L : FAST_STORE_K,
          value.ip, slot, value.value);
}

static unsigned emit_instruction(struct translator *t, unsigned ip);

// A jump, at ip. If all there is at the target is a test, as at the start of a
// loop, or a return, make a copy of that instead.
static void emit_jump(struct translator *t, unsigned ip, unsigned target)
{
    enum { COPY_WORDS = 8 };
    target = jump_destination(t->code, target);
    if (!t->copying) {
        const struct translator before = *t;
        unsigned at = target;
        t->copying = true;
        while (!t->ended && t->len - before.len <= COPY_WORDS &&
               at < t->code->code_len && !t->failed)
            at = emit_instruction(t, at);
        t->copying = false;
        if (t->ended && t->len - before.len <= COPY_WORDS)
            return;
        t->len = before.len;
        t->fixup_len = before.fixup_len;
        t->pending_len = before.pending_len;
        memcpy(t->pending, before.pending, sizeof(t->pending));
    }
    flush_but(t, 0);
    unsigned start = begin(t, FAST_JUMP, ip);
    put_distance(t, start, target);
    t->ended = true;
}

// Emit the instruction at ip, along with those after it that it can be
// combined with, and return where the next is.
static unsigned emit_instruction(struct translator *t, unsigned ip)
{
    code_object *code = t->code;
    const unsigned *instruction = &code->code[ip];
    unsigned op = instruction[0];
    unsigned next = ip + instruction_size(op);
    unsigned entry;

    switch (op) {
    case OP_CONST: {
        unsigned index = instruction[1];
        if (index >= code->const_len) {
            emit_slow(t, ip);
            break;
        }
        unsigned value = vm_unbox_fixnum_if_possible(code->constants[index]);
        if (IS_FIXNUM(value) || value < HEAP_RESERVED)
            hold_back(t, (struct pending){PENDING_IMMEDIATE, value, ip});
        else
            hold_back(t, (struct pending){PENDING_CONSTANT, index, ip});
        break;
    }
    case OP_LOCAL_GET:
    case OP_LOCAL_GET0:
    case OP_LOCAL_GET1:
    case OP_LOCAL_GET2:
    case OP_LOCAL_GET3:
        // Read the callee after evaluating the arguments, even if they
        // assigned the slot. A branch into the call needs its own entry.
        if (next < code->code_len && !t->is_target[next] &&
            (code->code[next] == OP_CALL || code->code[next] == OP_TAILCALL)) {
            unsigned user = code->code[next];
            unsigned argc = code->code[next + 1];
            next += instruction_size(user);
            flush_but(t, 0);
            emit2(t, user == OP_CALL ? FAST_CALL_LOCAL : FAST_TAILCALL_LOCAL,
                  ip, argc, next);
            put(t, (unsigned)local_slot(instruction));
            break;
        }
        hold_back(t, (struct pending){PENDING_LOCAL,
                                      (unsigned)local_slot(instruction), ip});
        break;
    case OP_POP:
        if (t->pending_len)
            t->pending_len--;
        else
            emit0(t, FAST_POP, ip);
        break;
    case OP_VECTORSET:
        // A discarded vector-set! can read all three operands in place.
        // A jump to the pop still needs the unspecified result on the stack.
        if (t->pending_len >= 3 && next < code->code_len &&
            !t->is_target[next] && code->code[next] == OP_POP) {
            const struct pending *p = &t->pending[t->pending_len - 3];
            if (p[0].kind == PENDING_LOCAL && p[1].kind == PENDING_LOCAL &&
                (p[2].kind == PENDING_LOCAL || p[2].kind == PENDING_IMMEDIATE)) {
                flush_but(t, 3);
                p = t->pending;
                emit2(t, p[2].kind == PENDING_LOCAL ? FAST_VECTORSET_LLL
                                                    : FAST_VECTORSET_LLK,
                      p[0].ip, p[0].value, p[1].value);
                put(t, p[2].value);
                t->pending_len = 0;
                next += instruction_size(OP_POP);
                break;
            }
        }
        flush_but(t, 0);
        emit0(t, FAST_VECTORSET, ip);
        break;
    case OP_DUP: {
        struct branch b = branch_on_value(t, ip);
        if (b.taken) {
            emit_jump_if(t, FAST_NOT_BRANCH_S, ip, b.if_false, b.if_true);
        } else if (t->pending_len) {
            struct pending copy = t->pending[t->pending_len - 1];
            copy.ip = ip;
            hold_back(t, copy);
        } else {
            emit0(t, FAST_DUP, ip);
        }
        break;
    }
    case OP_LOCAL_SET_VOID:
        emit_store(t, ip, instruction[1]);
        break;

    case OP_LOOKUP: {
        flush_but(t, 0);
        if (!variable_entry(t, ip + 2, &entry)) {
            emit_slow(t, ip);
            break;
        }
        // A final lookup must fall through to the slow end-of-code handler.
        if (next < code->code_len && !t->is_target[next] &&
            (code->code[next] == OP_CALL || code->code[next] == OP_TAILCALL)) {
            unsigned user = code->code[next];
            unsigned argc = code->code[next + 1];
            next += instruction_size(user);
            emit2(t,
                  user == OP_CALL ? FAST_CALL_VAR_STEADY
                                  : FAST_TAILCALL_VAR_STEADY,
                  ip, argc, next);
            put_variable(t, instruction[1], entry);
            // Nothing noted yet: no epoch is this.
            for (unsigned i = 7; i < CALL_VAR_SIZE; i++)
                put(t, UINT_MAX);
        } else {
            emit0(t, FAST_LOOKUP_STEADY, ip);
            put_variable(t, instruction[1], entry);
            put(t, 0);
            put(t, UINT_MAX);
        }
        break;
    }
    case OP_SET:
    case OP_SET_VOID:
        flush_but(t, 0);
        emit1(t, op == OP_SET ? FAST_SET : FAST_SET_VOID, ip, instruction[1]);
        break;
    case OP_INIT:
        flush_but(t, 0);
        emit1(t, FAST_INIT, ip, instruction[1]);
        break;
    case OP_DEFINE:
        flush_but(t, 0);
        emit1(t, FAST_DEFINE, ip, instruction[1]);
        break;
    case OP_CLOSURE:
        flush_but(t, 0);
        if (instruction[1] >= code->children_len) {
            emit_slow(t, ip);
        } else if (t->fixed_env) {
            // No local frame is captured. The enclosing procedure itself
            // can have different environments, checked on each use.
            emit1(t, FAST_CLOSURE_SHARED, ip, instruction[1]);
            put(t, 0);
            put(t, 0);
            put(t, 0);
        } else {
            emit1(t, FAST_CLOSURE, ip, instruction[1]);
        }
        break;

    case OP_CALL:
    case OP_TAILCALL:
    case OP_TAILCALL_TRMC:
        flush_but(t, 0);
        emit2(t,
              op == OP_CALL       ? FAST_CALL
              : op == OP_TAILCALL ? FAST_TAILCALL
                                  : FAST_TAILCALL_TRMC,
              ip, instruction[1], next);
        break;
    case OP_RECURSE: {
        flush_but(t, 0);
        unsigned start = begin(t, FAST_RECURSE, ip);
        put(t, instruction[2]);
        put(t, instruction[3]);
        put_distance(t, start, instruction[1]);
        break;
    }
    case OP_GUARD_PRIMITIVE:
        if (env_primitive_guard_stable(instruction[2]))
            break;
        flush_but(t, 0);
        // One in the tail position of a TRMC body may have to freeze the
        // accumulator (vm_prepare_tailcall).
        if (!variable_entry(t, ip + 6, &entry) ||
            (instruction[5] && code->trmc_mode != TRMC_MODE_NONE)) {
            emit_slow(t, ip);
            break;
        }
        emit2(t, instruction[5] ? FAST_TAILGUARD : FAST_GUARD, ip,
              instruction[4], instruction[1]);
        put_variable(t, instruction[2], entry);
        put(t, instruction[3]);
        break;
    case OP_PRIM:
        emit_primitive(t, ip, next);
        break;
    case OP_CWV_FINISH:
        emit0(t, FAST_CWV_FINISH, ip);
        break;

    case OP_RETURN:
        flush_but(t, 0);
        emit0(t, FAST_RETURN, ip);
        t->ended = true;
        break;
    case OP_RETURN_LOCALS:
        emit_return_locals(t, ip);
        break;
    case OP_JUMP:
        emit_jump(t, ip, instruction[1]);
        break;
    // A value is true if it is not #f.
    case OP_JUMPIF:
        emit_jump_if(t, FAST_NOT_BRANCH_S, ip, next, instruction[1]);
        break;
    case OP_JUMPIFNOT:
        emit_jump_if(t, FAST_NOT_BRANCH_S, ip, instruction[1], next);
        break;
    case OP_JUMPIFNULL:
        emit_jump_if(t, FAST_NULLP_BRANCH_S, ip, instruction[1], next);
        break;
    case OP_JUMPIFNOTNULL:
        emit_jump_if(t, FAST_NULLP_BRANCH_S, ip, next, instruction[1]);
        break;
    case OP_JUMPIFZERO:
        emit_jump_if(t, FAST_ZEROP_BRANCH_S, ip, instruction[1], next);
        break;
    case OP_JUMPIFNOTZERO:
        emit_jump_if(t, FAST_ZEROP_BRANCH_S, ip, next, instruction[1]);
        break;

#define JUMPIFNOT(name)                                                        \
    case OP_##name##_JUMPIFNOT:                                                \
        emit_binary(t, FAST_##name##_BRANCH_SS, ip,                            \
                    (struct branch){true, next, instruction[1]}, NULL);        \
        break;
    JUMPIFNOT(LT)
    JUMPIFNOT(GT)
    JUMPIFNOT(LE)
    JUMPIFNOT(GE)
    JUMPIFNOT(NUMEQ)
#undef JUMPIFNOT

#define UNARY(name)                                                            \
    case OP_##name:                                                            \
        emit_unary(t, FAST_##name##_S, ip, NO_BRANCH);                         \
        break;
#define BINARY(name)                                                           \
    case OP_##name:                                                            \
        emit_binary(t, FAST_##name##_SS, ip, NO_BRANCH, &next);                \
        break;
#define TEST(name)                                                             \
    case OP_##name:                                                            \
        emit_test(t, FAST_##name##_S, ip, next);                              \
        break;
#define COMPARE(name)                                                          \
    case OP_##name:                                                            \
        emit_compare(t, FAST_##name##_SS, ip, next);                          \
        break;
    FAST_UNARY_OPS(UNARY)
    FAST_BINARY_OPS(BINARY)
    FAST_TEST_OPS(TEST)
    FAST_COMPARE_OPS(COMPARE)
#undef UNARY
#undef BINARY
#undef TEST
#undef COMPARE

    case OP_ADD1:
    case OP_SUB1:
        // x + 1 and x - 1, with the 1 in the instruction. It stands for the
        // push of x if that was held back, else for this.
        hold_back(t, (struct pending){PENDING_IMMEDIATE, MAKE_FIXNUM(1), ip});
        emit_binary(t, op == OP_ADD1 ? FAST_ADD_SS : FAST_SUB_SS, ip,
                    NO_BRANCH, &next);
        break;

    case OP_LIST1:
    case OP_LIST2:
    case OP_LIST3:
        flush_but(t, 0);
        emit1(t, FAST_LIST, ip, op - OP_LIST1 + 1);
        break;
    case OP_LISTN:
        flush_but(t, 0);
        emit1(t, instruction[1] <= VM_FAST_ARGS ? FAST_LIST : FAST_SLOW, ip,
              instruction[1]);
        break;
#define PLAIN(name)                                                            \
    case OP_##name:                                                            \
        flush_but(t, 0);                                                       \
        emit0(t, FAST_##name, ip);                                             \
        break;
    PLAIN(PUSHENV)
    PLAIN(POPENV)
    PLAIN(LETREC_DONE)
    PLAIN(TRMC_INIT)
    PLAIN(TRMC_APPEND)
    PLAIN(SETCAR)
    PLAIN(SETCDR)
    PLAIN(RECORDREF)
#undef PLAIN
    case OP_BINDENV:
        flush_but(t, 0);
        emit2(t, FAST_BINDENV, ip, instruction[1], instruction[2]);
        break;
    case OP_LETREC_MARK:
        flush_but(t, 0);
        emit1(t, FAST_LETREC_MARK, ip, instruction[1]);
        break;
    case OP_RESERVE_LOCALS:
        flush_but(t, 0);
        emit1(t, FAST_RESERVE_LOCALS, ip, instruction[1]);
        break;
    default:
        emit_slow(t, ip);
        break;
    }
    return next;
}

// A back edge around exactly ADD_LK, ADD_STORE_LL, STORE_S and the
// comparison. The two updates must be independent, with invariant limit
// and step. The comparison must repeat on i < limit or i != limit.
static void note_sum_loop(unsigned *out, const struct fixup *f)
{
    unsigned start = out[f->target];
    if (f->from < start || f->from - start != 12)
        return;
    unsigned *inc = out + start, *add = inc + 4, *store = add + 5;
    unsigned *test = out + f->from;
    if (!((*test == FAST_LT_BRANCH_LL && f->word == f->from + 4) ||
          (*test == FAST_NUMEQ_BRANCH_LL && f->word == f->from + 5)) ||
        *inc != FAST_ADD_LK || inc[3] != MAKE_FIXNUM(1) ||
        *add != FAST_ADD_STORE_PROBE || *store != FAST_STORE_S)
        return;
    unsigned i = inc[2], sum = add[2], step = add[3], limit = test[3];
    if (i == store[2] && i == test[2] && sum == add[4] &&
        i != sum && i != step && i != limit && sum != step && sum != limit)
        *inc = FAST_SUM_LOOP;
}

static void emit_all(struct translator *t)
{
    const code_object *code = t->code;
    unsigned ip = 0;
    while (ip < code->code_len) {
        if (!t->depths[ip]) {
            ip += instruction_size(code->code[ip]);
            continue;
        }
        // Pushes held back at a jump's target belong to one of the paths there.
        if (t->is_target[ip])
            flush_but(t, 0);
        // With none held back, what is emitted next continues from here,
        // whether or not the instruction here contributes to it.
        if (!t->pending_len)
            t->out[ip] = t->len;
        t->ended = false;
        ip = emit_instruction(t, ip);
        // What is here now can only be reached by a jump.
        while (t->ended && ip < code->code_len && !t->is_target[ip])
            ip += instruction_size(code->code[ip]);
    }
    emit_slow(t, code->code_len);
    for (unsigned i = 0; i < t->fixup_len && !t->failed; i++) {
        const struct fixup *f = &t->fixups[i];
        LISP_ASSERT_MSG(t->out[f->target], "a jump to where nothing is");
        if (!t->out[f->target])
            t->failed = true;
        t->out[f->word] = t->out[f->target] - f->from;
        note_sum_loop(t->out, f);
    }
}

// ============================================================================
// Translating a code object
// ============================================================================

// env_prim_guard_epoch as it was when the translations there are were made.
static uint64_t translated_epoch;

// Are code's formals identifiers, as many as it has parameters, with one for
// the rest list? The binders are noted as bind_params would.
static bool rest_formals_are_plain(const code_object *code)
{
    if (code->params >= code->const_len)
        return false;
    unsigned formals = code->constants[code->params];
    if (!IS_ATOM(formals) && !lambda_params_valid(formals))
        return false;
    unsigned fixed = 0;
    for (; IS_PAIR(formals); formals = cdr(formals), fixed++)
        note_binder(car(formals));
    if (!IS_ATOM(formals))
        return false;
    note_binder(formals);
    return fixed == code->arity && fixed <= 16;
}

bool vm_translate(code_object *code)
{
    if (vm_translations_are_stale())
        vm_drop_translations();
    size_t points = (size_t)code->code_len + 1;
    struct translator t = {.code = code};
    t.depths = checked_calloc_array(points, sizeof(*t.depths));
    t.is_target = checked_calloc_array(points, sizeof(*t.is_target));
    if (!t.depths || !t.is_target || !find_depths(&t))
        goto done;

    t.cap = 2 * code->code_len + 64;
    t.out = checked_calloc_array(t.cap, sizeof(*t.out));
    if (!t.out)
        goto done;
    t.len = code->code_len + 1;
    emit_all(&t);
    if (t.failed)
        goto done;

    code->fast = t.out;
    code->fixed_env = t.fixed_env;
    t.out = NULL;
    // One more than the bytecode uses, which a rest list may take.
    code->max_stack = t.max_depth + 1;
    if (!code->has_rest && !code->optional_max_plus_one &&
        (code->use_locals || code->params < code->const_len))
        code->fast_argc = code->arity;
    code->fast_rest = code->has_rest && !code->optional_max_plus_one &&
                      (code->use_locals || rest_formals_are_plain(code));
done:
    free(t.depths);
    free(t.is_target);
    free(t.out);
    free(t.fixups);
    return code->fast != NULL;
}

bool vm_translations_are_stale(void)
{
    return translated_epoch != env_prim_guard_epoch;
}

void vm_drop_translations(void)
{
    code_drop_all_translations();
    translated_epoch = env_prim_guard_epoch;
}
