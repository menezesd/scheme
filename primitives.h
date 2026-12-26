#ifndef PRIMITIVES_H
#define PRIMITIVES_H

#include "types.h"

// eqv? extends eq? by comparing numbers of the same type by value (R7RS 6.1)
bool values_eqv(unsigned a, unsigned b);

// Apply a primitive function by ID
unsigned apply_primitive(unsigned prim_id, unsigned args);
unsigned apply_primitive_argv(unsigned prim_id, unsigned argc,
                              unsigned *argv);
// The same, for arguments that are rooted already, as those on the stack of
// the running VM are.
unsigned apply_primitive_rooted(unsigned prim_id, unsigned argc,
                                unsigned *argv);
// Report calling primitive prim with argc arguments, which its
// primitive_table.c entry does not accept, in MIT's words: "The procedure
// #[compiled-procedure 17 ("car") car] has been called with 2 arguments; it
// requires exactly 1 argument." Returns TOK_ERROR.
unsigned primitive_arity_error(unsigned prim_id, unsigned argc);
// Whether prim's primitive_table.c entry accepts argc arguments. The VM
// compiler checks this before constant-folding a call: folding a call with
// the wrong count would reach primitive_arity_error, whose message gives the
// builtin its object-hash number, so code that is only compiled would use up
// hash numbers that later printed procedures should get.
bool primitive_accepts_argc(unsigned prim_id, unsigned argc);

// Check argc against prim_id's primitive_table.c arity; on a mismatch set
// ctx.last_error with primitive_arity_error's message and return false.
// apply_primitive_argv does this itself; the engines call it for the control
// primitives (PRIM_SPECIAL) they apply without it.
bool primitive_check_argc(unsigned prim_id, unsigned argc);

// Build a Scheme error object (a record of the stdlib's condition type with
// kind 'error, or the kind note_error_kind recorded for msg; message = msg,
// irritants = '(), or the list note_error_irritants recorded for msg) -
// mirrors stdlib's make-error-object. Returns TOK_ERROR on failure, and when
// no condition type is registered. May trigger GC.
unsigned make_error_object_c(const char *msg);

// Give the error just reported with show_error these irritants (a list), as
// MIT's (error message irritant ...) would: its report writes them after the
// message, and error-object-irritants returns them. Does not allocate.
void note_error_irritants(unsigned irritants);

// GC support: queue a hash table whose keys moved, then rebuild the queued
// tables' buckets once the heap is consistent (called at the end of a GC)
void hash_table_gc_register_rehash(hash_table_data *ht);
void hash_table_gc_rehash_pending(void);

#endif // PRIMITIVES_H
