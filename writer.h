#ifndef WRITER_H
#define WRITER_H

#include "types.h"

// write and display use datum labels only for cycles (R7RS); write-shared
// labels all shared pairs and vectors; write-simple uses none and rejects
// cycles. The *_checked variants return false after reporting a failure
// (nesting too deep, out of memory); the output may then be partial. The
// void variants are the same writers with the result discarded.

// Write object with quotes (for write) - to stdout
void write_obj(unsigned s);

// Write object with quotes to specified port
void write_obj_port(unsigned s, FILE *port);
bool write_obj_port_checked(unsigned s, FILE *port);

// Write object with labels for shared/circular structure
void write_shared_obj_port(unsigned s, FILE *port);
bool write_shared_obj_port_checked(unsigned s, FILE *port);

// Write object without shared-structure labels, rejecting cycles
bool write_simple_obj_port_checked(unsigned s, FILE *port);

// Write object without outer quotes to specified port
void display_obj_port(unsigned s, FILE *port);
bool display_obj_port_checked(unsigned s, FILE *port);

// The written form of an object, truncated to fit buf, for error messages.
void format_object_repr(char *buf, size_t size, unsigned obj);

// MIT's wording for a bad argument, e.g.
//   The object (), passed as the first argument to car, is not the correct type.
// argpos is 1-based; 0 means "an argument".
void format_wrong_type_message(char *buf, size_t size, unsigned obj,
                               unsigned argpos, const char *who);
void format_bad_range_message(char *buf, size_t size, unsigned obj,
                              unsigned argpos, const char *who);

// Get type name for error messages
const char *type_name(unsigned cell);

// The name a procedure prints with (its define, letrec binding or named let;
// a builtin's primitive name), or NULL for an anonymous procedure.
const char *procedure_name(unsigned proc);
const char *primitive_name(int64_t prim);

// Format a double using the shortest representation that reads back exactly
void format_double_repr(char *buf, size_t size, double d);

#endif // WRITER_H
