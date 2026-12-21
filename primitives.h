#ifndef PRIMITIVES_H
#define PRIMITIVES_H

#include "types.h"

// Apply a primitive function by ID
unsigned apply_primitive(unsigned prim_id, unsigned args);
unsigned apply_primitive_argv(unsigned prim_id, unsigned argc,
                              unsigned *argv);

// Check argc against prim_id's primitive_table.c arity; on a mismatch set
// ctx.last_error (naming the primitive) and return false. apply_primitive_argv
// does this itself; the engines call it for the control primitives
// (PRIM_SPECIAL) they apply without it.
bool primitive_check_argc(unsigned prim_id, unsigned argc);

// Build a Scheme error object (a record of the stdlib's condition type with
// kind 'error, or the kind note_error_kind recorded for msg; message = msg,
// irritants = '()) - mirrors stdlib's make-error-object. Returns TOK_ERROR on
// failure, and when no condition type is registered. May trigger GC.
unsigned make_error_object_c(const char *msg);

// GC support: queue a hash table whose keys moved, then rebuild the queued
// tables' buckets once the heap is consistent (called at the end of a GC)
void hash_table_gc_register_rehash(hash_table_data *ht);
void hash_table_gc_rehash_pending(void);

#endif // PRIMITIVES_H
