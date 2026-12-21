/**
 * @file optimize.c
 * @brief Bytecode optimization and disassembly
 *
 * This file contains:
 * - Peephole optimizer for compiled bytecode
 * - Bytecode disassembler for debugging
 */

#include "bytecode.h"
#include "compile_internal.h"
#include "context.h"
#include "writer.h"
#include <limits.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *calloc_array_plus_one(unsigned count, size_t elem_size)
{
    if (count == UINT_MAX)
        return NULL;
    unsigned count_plus_one = count + 1;
    return checked_calloc_array(count_plus_one, elem_size);
}

bool is_jump_opcode(unsigned op)
{
    switch (op) {
    case OP_GUARD_PRIMITIVE:
    case OP_RECURSE:
    case OP_JUMP:
    case OP_JUMPIF:
    case OP_JUMPIFNOT:
    case OP_JUMPIFNULL:
    case OP_JUMPIFNOTNULL:
    case OP_JUMPIFZERO:
    case OP_JUMPIFNOTZERO:
    case OP_NUMEQ_JUMPIFNOT:
    case OP_LT_JUMPIFNOT:
    case OP_GT_JUMPIFNOT:
    case OP_LE_JUMPIFNOT:
    case OP_GE_JUMPIFNOT:
    case OP_NUMEQ_INT_JUMPIFNOT:
    case OP_LT_INT_JUMPIFNOT:
        return true;
    default:
        return false;
    }
}

// ============================================================================
// Instruction Size
// ============================================================================

// Get the size of an instruction (opcode + operands)
unsigned instruction_size(unsigned op)
{
    if (op >= OP_COUNT)
        return 0;
    switch (op) {
    case OP_GUARD_PRIMITIVE:
        return 8;
    case OP_RECURSE:
    case OP_LOOKUP:
    case OP_SET:
    case OP_SET_VOID:
        return 4; // opcode + sym_id + two inline cache words (vm.c)
    case OP_NUMEQ_JUMPIFNOT:
    case OP_NUMEQ_INT_JUMPIFNOT:
    case OP_LT_JUMPIFNOT:
    case OP_LT_INT_JUMPIFNOT:
    case OP_GT_JUMPIFNOT:
    case OP_LE_JUMPIFNOT:
    case OP_GE_JUMPIFNOT:
    case OP_TRMC_PUSH:
    case OP_RETURN_LOCALS:
    case OP_LOCAL_GET:
    case OP_LOCAL_SET:
    case OP_LOCAL_SET_VOID:
    case OP_LISTN:
    case OP_RESERVE_LOCALS:
    case OP_CONST:
    case OP_DEFINE:
    case OP_CLOSURE:
    case OP_CALL:
    case OP_TAILCALL:
    case OP_TAILCALL_TRMC:
    case OP_JUMP:
    case OP_JUMPIF:
    case OP_JUMPIFNOT:
    case OP_JUMPIFNULL:
    case OP_JUMPIFNOTNULL:
    case OP_JUMPIFZERO:
    case OP_JUMPIFNOTZERO:
    case OP_DEFSYNTAX:
    case OP_LETREC_MARK:
        return 2; // opcode + 1 operand
    case OP_DEFINE_ALIAS:
    case OP_DEFINE_ALIAS_REF:
        return 3; // opcode + alias + target
    case OP_PRIM:
        return 3; // opcode + 2 operands
    default:
        return 1; // opcode only
    }
}

static bool instruction_fits(const unsigned *code, unsigned len, unsigned ip,
                             unsigned *size_out)
{
    if (!code || ip >= len)
        return false;
    unsigned size = instruction_size(code[ip]);
    if (size == 0 || size > len - ip)
        return false;
    if (size_out)
        *size_out = size;
    return true;
}

static bool mark_jump_targets(const unsigned *code, unsigned len,
                              bool *is_jump_target)
{
    unsigned remaining = 0;
    for (unsigned i = 0; i < len;) {
        unsigned size;
        if (!instruction_fits(code, len, i, &size))
            return false;
        if (is_jump_opcode(code[i])) {
            unsigned target = code[i + 1];
            if (target > len)
                return false;
            if (!is_jump_target[target]) {
                is_jump_target[target] = true;
                if (target != len)
                    remaining++;
            }
        }
        i += size;
    }
    // Every target except the end marker must be an instruction start.
    for (unsigned i = 0; i < len && remaining; i += instruction_size(code[i]))
        if (is_jump_target[i])
            remaining--;
    return remaining == 0;
}

// Mark instructions reachable from entry. Jump targets in unreachable
// blocks are not roots: otherwise mutually branching dead blocks survive.
static void mark_unreachable(const unsigned *code, unsigned len, bool *remove,
                             bool *is_jump_target, unsigned *work)
{
    memset(remove, 1, len * sizeof(*remove));
    memset(is_jump_target, 0, ((size_t)len + 1) * sizeof(*is_jump_target));
    unsigned count = 0;
    if (len) {
        remove[0] = false;
        work[count++] = 0;
    }
    while (count) {
        unsigned ip = work[--count];
        unsigned op = code[ip], size = instruction_size(op);
        if (is_jump_opcode(op)) {
            unsigned target = code[ip + 1];
            is_jump_target[target] = true;
            if (target < len && remove[target]) {
                remove[target] = false;
                work[count++] = target;
            }
        }
        if (op != OP_JUMP && op != OP_RETURN && op != OP_RETURN_LOCALS &&
            op != OP_HALT) {
            unsigned next = ip + size;
            if (next < len && remove[next]) {
                remove[next] = false;
                work[count++] = next;
            }
        }
    }
    // Compaction removes words, not instructions.
    for (unsigned i = 0; i < len;) {
        unsigned size = instruction_size(code[i]);
        for (unsigned j = 1; j < size; j++)
            remove[i + j] = remove[i];
        i += size;
    }
}

// ============================================================================
// Common Subexpression Elimination (CSE)
// ============================================================================

static void relocate_source_lines(code_source *source, const unsigned *offsets,
                                  unsigned old_len, unsigned new_len)
{
    if (!source)
        return;
    unsigned written = 0;
    for (unsigned i = 0; i + 1 < source->line_table_len; i += 2) {
        unsigned old_ip = source->line_table[i];
        unsigned ip = old_ip < old_len ? offsets[old_ip] : new_len;
        // Removed trailing instructions have no surviving successor.
        if (old_ip < old_len && ip == new_len)
            continue;
        unsigned line = source->line_table[i + 1];
        if (written && source->line_table[written - 2] == ip)
            written -= 2; // The last line at a shared offset wins.
        if (written && source->line_table[written - 1] == line)
            continue;
        source->line_table[written++] = ip;
        source->line_table[written++] = line;
    }
    source->line_table_len = written;
}

// CSE pass: detect consecutive identical CONST/LOOKUP and use DUP, and fuse
// comparisons with a following JUMPIFNOT. This pass compacts the code array
// to handle instruction size changes. (Constant arithmetic needs no pass
// here: compile_call folds calls whose arguments are all constants, and a
// mutable binding's GUARD_PRIMITIVE separates the operands from the opcode.)
static void cse_pass(code_object *code, bool *is_jump_target,
                     unsigned *offset_map)
{
    unsigned *c = code->code;
    unsigned len = code->code_len;
    if (len < 4)
        return;

    // Rewrites only shrink instructions, so output cannot overtake input.
    unsigned write = 0;
    unsigned i = 0;
    while (i < len) {
        offset_map[i] = write;
        unsigned op = c[i];
        unsigned size = instruction_size(op);

        // Pattern: CONST x, CONST x -> CONST x, DUP
        // Only if second CONST is not a jump target
        if (op == OP_CONST && i + 3 < len && c[i + 2] == OP_CONST &&
            c[i + 1] == c[i + 3] && !is_jump_target[i + 2]) {
            // Emit CONST x
            c[write++] = OP_CONST;
            c[write++] = c[i + 1];
            offset_map[i + 2] = write;
            // Emit DUP instead of second CONST
            c[write++] = OP_DUP;
            i += 4; // Skip both CONST instructions
            continue;
        }

        // Pattern: LOOKUP x d o, LOOKUP x d2 o2 -> LOOKUP x d o, DUP
        if (op == OP_LOOKUP && i + 7 < len && c[i + 4] == OP_LOOKUP &&
            c[i + 1] == c[i + 5] && !is_jump_target[i + 4]) {
            // Emit first LOOKUP x d o
            c[write++] = OP_LOOKUP;
            c[write++] = c[i + 1];
            c[write++] = c[i + 2];
            c[write++] = c[i + 3];
            offset_map[i + 4] = write;
            // Emit DUP instead of second LOOKUP
            c[write++] = OP_DUP;
            i += 8;
            continue;
        }

        // Fuse: CMP + JUMPIFNOT -> CMP_JUMPIFNOT (size-changing, in CSE pass)
        if (i + 1 < len && c[i + 1] == OP_JUMPIFNOT &&
            !is_jump_target[i + 1]) {
            unsigned fused_op = 0;
            switch (op) {
            case OP_NUMEQ: fused_op = OP_NUMEQ_JUMPIFNOT; break;
            case OP_LT:    fused_op = OP_LT_JUMPIFNOT; break;
            case OP_GT:    fused_op = OP_GT_JUMPIFNOT; break;
            case OP_LE:    fused_op = OP_LE_JUMPIFNOT; break;
            case OP_GE:    fused_op = OP_GE_JUMPIFNOT; break;
            default: break;
            }
            if (fused_op) {
                c[write++] = fused_op;
                c[write++] = c[i + 2]; // jump target
                // Preserve the comparison line for errors in the fused op.
                offset_map[i + 1] = write;
                i += 3;
                continue;
            }
        }

        // Instructions before the first rewrite are already in place.
        if (write != i) {
            for (unsigned j = 0; j < size; j++)
                c[write + j] = c[i + j];
        }
        write += size;
        i += size;
    }
    offset_map[len] = write; // End marker

    // Fix jump targets if any instructions were removed
    if (write < len) {
        memset(is_jump_target, 0, ((size_t)write + 1) * sizeof(*is_jump_target));
        for (unsigned j = 0; j < write;) {
            unsigned op = c[j];
            unsigned size = instruction_size(op);

            if (is_jump_opcode(op)) {
                unsigned old_target = c[j + 1];
                unsigned new_target = offset_map[old_target];
                c[j + 1] = new_target;
                is_jump_target[new_target] = true;
            }
            j += size;
        }

        relocate_source_lines(code->source, offset_map, len, write);
        code->code_len = write;
    }
}

// ============================================================================
// Peephole Optimizer
// ============================================================================

// Peephole optimization with proper jump target fixup
static void thread_jumps(unsigned *code, unsigned len, const bool *remove,
                         unsigned *resolved)
{
    const unsigned visiting = UINT_MAX, cyclic = UINT_MAX - 1;
    if (len >= cyclic)
        return;
    for (unsigned i = 0; i < len;) {
        unsigned op = code[i];
        if (!remove[i] && is_jump_opcode(op)) {
            unsigned start = code[i + 1];
            unsigned target = start;
            // Targets have already been validated as instruction boundaries.
            while (target < len && code[target] == OP_JUMP &&
                   !resolved[target]) {
                resolved[target] = visiting;
                target = code[target + 1];
            }

            unsigned result = target + 1;
            if (target < len && code[target] == OP_JUMP)
                result = resolved[target] == visiting ? cyclic : resolved[target];
            // Record the result for every jump on this path, including any
            // prefix leading into a cycle. Each jump is visited at most twice.
            for (unsigned p = start;
                 p < len && code[p] == OP_JUMP && resolved[p] == visiting;) {
                resolved[p] = result;
                p = code[p + 1];
            }
            if (result != cyclic)
                code[i + 1] = result - 1;
        }
        i += instruction_size(op);
    }
}

void peephole_optimize(code_object *code)
{
    if (!code || code->optimizing || code->code_len < 2 ||
        code->code_len > code->code_cap ||
        code->children_len > code->children_cap || !code->code ||
        (code->children_len != 0 && !code->children))
        return;

    code->optimizing = true;

    unsigned *c = code->code;
    unsigned len = code->code_len;

    // Collect all jump targets - needed to avoid unsafe fusions
    bool *is_jump_target = calloc_array_plus_one(len, sizeof(bool));
    if (!is_jump_target) {
        code->optimizing = false;
        return;
    }
    if (!mark_jump_targets(c, len, is_jump_target)) {
        code->verified = false;
        free(is_jump_target);
        code->optimizing = false;
        return;
    }

    // First pass: identify which bytes to remove and build offset map
    // offset_map[old] = new offset after compaction
    unsigned *offset_map = calloc_array_plus_one(len, sizeof(unsigned));
    if (!offset_map) {
        free(is_jump_target);
        code->optimizing = false;
        return;
    }

    bool *remove = checked_calloc_array(len, sizeof(bool));
    if (!remove) {
        free(offset_map);
        free(is_jump_target);
        code->optimizing = false;
        return;
    }

    cse_pass(code, is_jump_target, offset_map);
    if (len != code->code_len)
        code->verified = false;
    len = code->code_len;
    mark_unreachable(c, len, remove, is_jump_target, offset_map);

    bool has_jump_chain = false;
    // Mark patterns to remove
    for (unsigned i = 0; i < len;) {
        // Skip positions already marked for removal
        if (remove[i]) {
            i++;
            continue;
        }

        unsigned op = c[i];
        unsigned size = instruction_size(op);
        has_jump_chain |= op == OP_JUMP && is_jump_target[i];

        // ================================================================
        // Existing peephole patterns
        // ================================================================

        // Pattern: RESERVE_LOCALS 0 -> nothing. compile_lambda emits the
        // reservation before it knows whether any let binding will use a
        // slot. Removing it is safe even at a jump target (the loop entry):
        // the target is remapped to the instruction that follows.
        if (op == OP_RESERVE_LOCALS && i + 1 < len && c[i + 1] == 0) {
            remove[i] = remove[i + 1] = true;
            i += 2;
            continue;
        }

        // Pattern: CONST x, POP -> nothing (dead code)
        if (op == OP_CONST && i + 2 < len && c[i + 2] == OP_POP &&
            !is_jump_target[i] && !is_jump_target[i + 2]) {
            remove[i] = remove[i + 1] = remove[i + 2] = true;
            i += 3;
            continue;
        }

        // Pattern: DUP, POP -> nothing
        if (op == OP_DUP && i + 1 < len && c[i + 1] == OP_POP &&
            !is_jump_target[i] && !is_jump_target[i + 1]) {
            remove[i] = remove[i + 1] = true;
            i += 2;
            continue;
        }

        // Pattern: SWAP, SWAP -> nothing (identity)
        if (op == OP_SWAP && i + 1 < len && c[i + 1] == OP_SWAP &&
            !is_jump_target[i] && !is_jump_target[i + 1]) {
            remove[i] = remove[i + 1] = true;
            i += 2;
            continue;
        }

        // Pattern: NOT, JUMPIFNOT -> JUMPIF (remove NOT, change jump type)
        if (op == OP_NOT && i + 1 < len && c[i + 1] == OP_JUMPIFNOT &&
            !is_jump_target[i] && !is_jump_target[i + 1]) {
            remove[i] = true;
            c[i + 1] = OP_JUMPIF;
            i += 1; // Continue from JUMPIF
            continue;
        }

        // Pattern: NOT, JUMPIF -> JUMPIFNOT (remove NOT, change jump type)
        if (op == OP_NOT && i + 1 < len && c[i + 1] == OP_JUMPIF &&
            !is_jump_target[i] && !is_jump_target[i + 1]) {
            remove[i] = true;
            c[i + 1] = OP_JUMPIFNOT;
            i += 1;
            continue;
        }

        // Pattern: JUMP to immediately next instruction -> nothing
        if (op == OP_JUMP && i + 2 < len && c[i + 1] == i + 2) {
            remove[i] = remove[i + 1] = true;
            i += 2;
            continue;
        }

        // Pattern: NULLP, JUMPIFNOT target -> JUMPIFNOTNULL target
        // Only safe if no other code jumps to the JUMPIFNOT instruction
        if (op == OP_NULLP && i + 1 < len && c[i + 1] == OP_JUMPIFNOT &&
            !is_jump_target[i + 1]) {
            remove[i] = true;            // Remove NULLP
            c[i + 1] = OP_JUMPIFNOTNULL; // Replace with fused opcode
            i += 1;
            continue;
        }

        // Pattern: NULLP, JUMPIF target -> JUMPIFNULL target
        // Only safe if no other code jumps to the JUMPIF instruction
        if (op == OP_NULLP && i + 1 < len && c[i + 1] == OP_JUMPIF &&
            !is_jump_target[i + 1]) {
            remove[i] = true;
            c[i + 1] = OP_JUMPIFNULL;
            i += 1;
            continue;
        }

        // Pattern: ZEROP, JUMPIFNOT target -> JUMPIFNOTZERO target
        // Only safe if no other code jumps to the JUMPIFNOT instruction
        if (op == OP_ZEROP && i + 1 < len && c[i + 1] == OP_JUMPIFNOT &&
            !is_jump_target[i + 1]) {
            remove[i] = true;
            c[i + 1] = OP_JUMPIFNOTZERO;
            i += 1;
            continue;
        }

        // Pattern: ZEROP, JUMPIF target -> JUMPIFZERO target
        // Only safe if no other code jumps to the JUMPIF instruction
        if (op == OP_ZEROP && i + 1 < len && c[i + 1] == OP_JUMPIF &&
            !is_jump_target[i + 1]) {
            remove[i] = true;
            c[i + 1] = OP_JUMPIFZERO;
            i += 1;
            continue;
        }

        // Use the void assignment when the assigned value is discarded.
        if ((op == OP_SET || op == OP_LOCAL_SET) && i + size < len &&
            c[i + size] == OP_POP && !is_jump_target[i + size]) {
            c[i] = op == OP_SET ? OP_SET_VOID : OP_LOCAL_SET_VOID;
            remove[i + size] = true;
            i += size;
            continue;
        }

        // Fuse: NUMEQ, JUMPIFNOT target -> NUMEQ_JUMPIFNOT target
        // Handled in CSE pass (not peephole) since it changes instruction sizes


        // Pattern: PAIRP, NOT -> use directly in conditional
        if (op == OP_PAIRP && i + 1 < len && c[i + 1] == OP_NOT &&
            i + 2 < len && c[i + 2] == OP_JUMPIFNOT &&
            !is_jump_target[i] && !is_jump_target[i + 1] &&
            !is_jump_target[i + 2]) {
            // PAIRP, NOT, JUMPIFNOT -> PAIRP, JUMPIF
            remove[i + 1] = true;
            c[i + 2] = OP_JUMPIF;
            i += 2;
            continue;
        }

        // Pattern: CALL n, RETURN -> TAILCALL n (tail call optimization)
        // Only safe if no other code jumps to the RETURN
        if (op == OP_CALL && i + 2 < len && c[i + 2] == OP_RETURN &&
            !is_jump_target[i + 2]) {
            c[i] = OP_TAILCALL; // Convert CALL to TAILCALL
            remove[i + 2] = true; // Remove RETURN
            i += 2;
            continue;
        }

        // CAR/CDR pairs are deliberately not fused into CAAR/CADR/CDAR/CDDR.
        // The compiler emits those for caar/cadr/cdar/cddr themselves, and
        // they report failures under that name, where (car (cdr x)) must
        // report car or cdr - whichever step failed - as the interpreter
        // does.

        // NOTE: CONST x, CONST x -> CONST x, DUP is handled in cse_pass()
        // which properly rebuilds the code array to handle size changes.

        i += size;
    }

    // ========================================================================
    // Reuse the relocation table to cache jump destinations before compaction.
    if (has_jump_chain) {
        memset(offset_map, 0, (size_t)len * sizeof(*offset_map));
        thread_jumps(c, len, remove, offset_map);
    }

    unsigned first_removed = 0;
    while (first_removed < len && !remove[first_removed])
        first_removed++;

    if (first_removed < len) {
        // Before the first removal, offsets have not changed.
        for (unsigned i = 0; i < first_removed; i++)
            offset_map[i] = i;
        unsigned final_len = first_removed;
        for (unsigned i = first_removed; i < len; i++) {
            offset_map[i] = final_len;
            if (!remove[i])
                final_len++;
        }

        offset_map[len] = final_len;

        // Relocate branches in the unchanged prefix without copying it.
        for (unsigned i = 0; i < first_removed; i += instruction_size(c[i])) {
            if (is_jump_opcode(c[i])) {
                unsigned target = c[i + 1];
                c[i + 1] = offset_map[target];
            }
        }

        // Compact the remaining instructions and fix their jump targets.
        unsigned write = first_removed;
        for (unsigned read = first_removed; read < len;) {
            unsigned op = c[read];
            unsigned size = instruction_size(op);

            if (remove[read]) {
                read += size;
                continue;
            }

            c[write++] = op;
            unsigned operand = 1;
            // Only the first operand of a branch is relocated.
            if (size > 1 && is_jump_opcode(op)) {
                c[write++] = offset_map[c[read + operand]];
                operand++;
            }
            for (; operand < size; operand++)
                c[write++] = c[read + operand];
            read += size;
        }

        code->verified = false;
        code->code_len = write;
        relocate_source_lines(code->source, offset_map, len, final_len);
    }

    free(offset_map);
    free(remove);
    free(is_jump_target);

    // Recursively optimize children
    for (unsigned i = 0; i < code->children_len; i++) {
        peephole_optimize(code->children[i]);
    }
    code->optimizing = false;
}

// ============================================================================
// Bytecode Disassembler
// ============================================================================

static const char *opcode_names[] = {
    [OP_CONST] = "CONST",
    [OP_POP] = "POP",
    [OP_DUP] = "DUP",
    [OP_SWAP] = "SWAP",
    [OP_LOOKUP] = "LOOKUP",
    [OP_DEFINE] = "DEFINE",
    [OP_DEFINE_ALIAS] = "DEFINE_ALIAS",
    [OP_DEFINE_ALIAS_REF] = "DEFINE_ALIAS_REF",
    [OP_SET] = "SET",
    [OP_CLOSURE] = "CLOSURE",
    [OP_CALL] = "CALL",
    [OP_TAILCALL] = "TAILCALL",
    [OP_RECURSE] = "RECURSE",
    [OP_GUARD_PRIMITIVE] = "GUARD_PRIMITIVE",
    [OP_RETURN] = "RETURN",
    [OP_JUMP] = "JUMP",
    [OP_JUMPIF] = "JUMPIF",
    [OP_JUMPIFNOT] = "JUMPIFNOT",
    [OP_PRIM] = "PRIM",
    [OP_PUSHCONT] = "PUSHCONT",
    [OP_CALLCC] = "CALLCC",
    [OP_PUSHENV] = "PUSHENV",
    [OP_POPENV] = "POPENV",
    [OP_CALLWITHVALUES] = "CALLWITHVALUES",
    [OP_CWV_FINISH] = "CWV_FINISH",
    [OP_DEFSYNTAX] = "DEFSYNTAX",
    [OP_HALT] = "HALT",
    [OP_CAR] = "CAR",
    [OP_CDR] = "CDR",
    [OP_CONS] = "CONS",
    [OP_NULLP] = "NULLP",
    [OP_PAIRP] = "PAIRP",
    [OP_ADD1] = "ADD1",
    [OP_SUB1] = "SUB1",
    [OP_ZEROP] = "ZEROP",
    [OP_NOT] = "NOT",
    [OP_EQ] = "EQ",
    [OP_ADD] = "ADD",
    [OP_SUB] = "SUB",
    [OP_MUL] = "MUL",
    [OP_DIV] = "DIV",
    [OP_MOD] = "MOD",
    [OP_LT] = "LT",
    [OP_GT] = "GT",
    [OP_LE] = "LE",
    [OP_GE] = "GE",
    [OP_NUMEQ] = "NUMEQ",
    [OP_CADR] = "CADR",
    [OP_CDDR] = "CDDR",
    [OP_SETCAR] = "SETCAR",
    [OP_SETCDR] = "SETCDR",
    [OP_LIST1] = "LIST1",
    [OP_LIST2] = "LIST2",
    [OP_LIST3] = "LIST3",
    [OP_LISTN] = "LISTN",
    [OP_JUMPIFNULL] = "JUMPIFNULL",
    [OP_JUMPIFNOTNULL] = "JUMPIFNOTNULL",
    [OP_JUMPIFZERO] = "JUMPIFZERO",
    [OP_JUMPIFNOTZERO] = "JUMPIFNOTZERO",
    [OP_LETREC_MARK] = "LETREC_MARK",
    [OP_LETREC_DONE] = "LETREC_DONE",
    // Additional list accessors
    [OP_CAAR] = "CAAR",
    [OP_CDAR] = "CDAR",
    // Type predicates
    [OP_SYMBOLP] = "SYMBOLP",
    [OP_NUMBERP] = "NUMBERP",
    [OP_STRINGP] = "STRINGP",
    [OP_VECTORP] = "VECTORP",
    [OP_BOOLEANP] = "BOOLEANP",
    [OP_LISTP] = "LISTP",
    [OP_INTEGERP] = "INTEGERP",
    // List operations
    [OP_LENGTH] = "LENGTH",
    [OP_APPEND] = "APPEND",
    [OP_REVERSE] = "REVERSE",
    // Vector operations
    [OP_VECTORREF] = "VECTORREF",
    [OP_VECTORSET] = "VECTORSET",
    [OP_VECTORLEN] = "VECTORLEN",
    [OP_RECORDOF] = "RECORDOF",
    [OP_RECORDREF] = "RECORDREF",
    // Numeric operations
    [OP_ABS] = "ABS",
    [OP_SET_VOID] = "SET_VOID",
    [OP_NUMEQ_JUMPIFNOT] = "NUMEQ_JUMPIFNOT",
    [OP_LT_JUMPIFNOT] = "LT_JUMPIFNOT",
    [OP_GT_JUMPIFNOT] = "GT_JUMPIFNOT",
    [OP_LE_JUMPIFNOT] = "LE_JUMPIFNOT",
    [OP_GE_JUMPIFNOT] = "GE_JUMPIFNOT",
    [OP_RETURN_LOCALS] = "RETURN_LOCALS",
    [OP_LOCAL_GET] = "LOCAL_GET",
    [OP_LOCAL_SET] = "LOCAL_SET",
    [OP_LOCAL_SET_VOID] = "LOCAL_SET_VOID",
    [OP_LOCAL_GET0] = "LOCAL_GET0",
    [OP_LOCAL_GET1] = "LOCAL_GET1",
    [OP_LOCAL_GET2] = "LOCAL_GET2",
    [OP_LOCAL_GET3] = "LOCAL_GET3",
    [OP_RESERVE_LOCALS] = "RESERVE_LOCALS",
    [OP_ADD_INT] = "ADD_INT",
    [OP_SUB_INT] = "SUB_INT",
    [OP_MUL_INT] = "MUL_INT",
    [OP_LT_INT_JUMPIFNOT] = "LT_INT_JUMPIFNOT",
    [OP_NUMEQ_INT_JUMPIFNOT] = "NUMEQ_INT_JUMPIFNOT",
    [OP_TRMC_INIT] = "TRMC_INIT",
    [OP_TRMC_APPEND] = "TRMC_APPEND",
    [OP_TRMC_SPLICE] = "TRMC_SPLICE",
    [OP_TRMC_PUSH] = "TRMC_PUSH",
    [OP_TAILCALL_TRMC] = "TAILCALL_TRMC",
    [OP_ERROR_RETURN] = "ERROR_RETURN",
    [OP_LOAD_STEP] = "LOAD_STEP",
};

static const char *disassemble_atom_name(unsigned atom_id)
{
    if (atom_id < ctx.atom_table_cap && ctx.atom_table[atom_id])
        return ctx.atom_table[atom_id];
    return "<invalid-atom>";
}

void disassemble(code_object *code, const char *name)
{
    if (!code) {
        printf("=== %s: <null> ===\n", name ? name : "<anonymous>");
        return;
    }
    if (code->disassembling) {
        printf("=== %s: <cycle> ===\n", name ? name : "<anonymous>");
        return;
    }
    if (code->code_len > code->code_cap ||
        code->const_len > code->const_cap ||
        code->children_len > code->children_cap ||
        (code->code_len != 0 && !code->code) ||
        (code->const_len != 0 && !code->constants) ||
        (code->children_len != 0 && !code->children)) {
        printf("=== %s: <invalid> ===\n", name ? name : "<anonymous>");
        return;
    }

    code->disassembling = true;
    printf("=== %s ===\n", name ? name : "<anonymous>");
    printf("arity: %u%s\n", code->arity, code->has_rest ? "+" : "");

    // Print constants
    if (code->const_len > 0) {
        printf("constants:\n");
        for (unsigned i = 0; i < code->const_len; i++) {
            printf("  [%u] ", i);
            unsigned c = code->constants[i];
            if (c == 0) {
                printf("nil");
            } else {
                write_obj(c);
            }
            printf("\n");
        }
    }

    // Print code
    printf("code:\n");
    unsigned ip = 0;
    while (ip < code->code_len) {
        unsigned start = ip;
        unsigned size;
        printf("  %04u: ", ip);
        if (!instruction_fits(code->code, code->code_len, ip, &size)) {
            printf("<truncated> opcode=%u\n", code->code[ip]);
            break;
        }
        unsigned op = code->code[ip];
        ip += size;

        if (op < sizeof(opcode_names) / sizeof(opcode_names[0]) &&
            opcode_names[op]) {
            printf("%-12s", opcode_names[op]);
        } else {
            printf("UNKNOWN(%u)", op);
            printf("\n");
            continue;
        }

        switch (op) {
        case OP_GUARD_PRIMITIVE:
            printf(" %u %s prim=%u argc=%u tail=%u", code->code[start + 1],
                   disassemble_atom_name(code->code[start + 2]),
                   code->code[start + 3], code->code[start + 4], code->code[start + 5]);
            break;
        case OP_RECURSE:
            printf(" %u argc=%u depth=%u", code->code[start + 1],
                   code->code[start + 2], code->code[start + 3]);
            break;
        case OP_TRMC_PUSH:
        case OP_CONST:
        case OP_CLOSURE:
            printf(" %u", code->code[start + 1]);
            break;
        case OP_LOOKUP:
        case OP_SET:
        case OP_SET_VOID:
            printf(" %s", disassemble_atom_name(code->code[start + 1]));
            if (code->code[start + 2] != 0xFFFFFFFF)
                printf(" [ic=%u]", code->code[start + 2]);
            else
                printf(" [uncached]");
            break;
        case OP_DEFINE:
        case OP_DEFSYNTAX:
            printf(" %s", disassemble_atom_name(code->code[start + 1]));
            break;
        case OP_DEFINE_ALIAS:
            printf(" %s %s", disassemble_atom_name(code->code[start + 1]),
                   disassemble_atom_name(code->code[start + 2]));
            break;
        case OP_DEFINE_ALIAS_REF:
            printf(" %s const[%u]",
                   disassemble_atom_name(code->code[start + 1]),
                   code->code[start + 2]);
            break;
        case OP_CALL:
        case OP_TAILCALL:
        case OP_TAILCALL_TRMC:
        case OP_LETREC_MARK:
        case OP_RETURN_LOCALS:
        case OP_LOCAL_GET:
        case OP_LOCAL_SET:
        case OP_LOCAL_SET_VOID:
        case OP_RESERVE_LOCALS:
        case OP_LISTN:
            printf(" %u", code->code[start + 1]);
            break;
        case OP_JUMP:
        case OP_JUMPIF:
        case OP_JUMPIFNOT:
        case OP_JUMPIFNULL:
        case OP_JUMPIFNOTNULL:
        case OP_JUMPIFZERO:
        case OP_JUMPIFNOTZERO:
        case OP_NUMEQ_JUMPIFNOT:
        case OP_LT_JUMPIFNOT:
        case OP_GT_JUMPIFNOT:
        case OP_LE_JUMPIFNOT:
        case OP_GE_JUMPIFNOT:
        case OP_NUMEQ_INT_JUMPIFNOT:
        case OP_LT_INT_JUMPIFNOT:
            printf(" -> %u", code->code[start + 1]);
            break;
        case OP_PRIM:
            printf(" %u argc=%u%s", code->code[start + 1],
                   code->code[start + 2] & ~PRIM_TAIL_FLAG,
                   (code->code[start + 2] & PRIM_TAIL_FLAG) ? " tail" : "");
            break;
        default:
            // No operands
            break;
        }
        printf("\n");
    }

    // Recursively disassemble children
    for (unsigned i = 0; i < code->children_len; i++) {
        char child_name[64];
        snprintf(child_name, sizeof(child_name), "%s/lambda%u",
                 name ? name : "<anon>", i);
        if (code_object_is_registered(code->children[i]))
            disassemble(code->children[i], child_name);
        else
            printf("=== %s: <invalid child> ===\n", child_name);
    }
    code->disassembling = false;
}
