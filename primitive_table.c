#include "primitive_table.h"

// One entry per primitive, indexed by its enum primitive_id:
//
//     [PID] = PRIM("name", min_args, max_args, flags),
//     [PID] = PRIM_AS("%name", min_args, max_args, flags, "error-name"),
//
// To add a primitive: append its id to enum primitive_id (types.h) just
// before PRIM_COUNT, append its entry at the end of this table, and add its
// case to dispatch_primitive (primitives.c). apply_primitive_argv checks the
// argument count against the entry before the case runs, reporting it in
// MIT's words (primitive_arity_error), so the case needs no REQUIRE_ARGC and
// may index argv below min_args freely. ANY as max_args means no upper
// bound. PRIM_AS gives the name errors use when it is not the bound name.
// Flags (see primitive_table.h), or 0 for none:
//   NO_ALLOC   never allocates; argv is not rooted
//   PURE       no side effects, never calls back into Scheme
//   FOLD       PURE and never returns a fresh mutable object: foldable
//   SPECIAL    applied by the engines themselves (apply, call/cc, eval, ...)
//   OWN_ARITY  reports a wrong argument count itself, with its own message
//   BOOTSTRAP  bound only while the stdlib loads, not in default_environment
//   FIXNUM_ARGS accepts tagged fixnum arguments (the engines may skip boxing)
//   UNSPEC     called for its effect; returns the unspecific object
// test_context checks that every id has a well-formed entry.

#define PRIM(name, min, max, flags) {name, min, max, flags, NULL}
#define PRIM_AS(name, min, max, flags, who) {name, min, max, flags, who}

#define ANY PRIM_ARGS_ANY
#define NO_ALLOC PRIM_NO_ALLOC
#define PURE PRIM_PURE
#define FOLD (PRIM_PURE | PRIM_FOLDABLE)
#define SPECIAL PRIM_SPECIAL
#define OWN_ARITY PRIM_OWN_ARITY
#define BOOTSTRAP PRIM_BOOTSTRAP
#define FIXNUM_ARGS PRIM_FIXNUM_ARGS
#define UNSPEC PRIM_UNSPECIFIC

const primitive_info primitive_table[PRIM_COUNT] = {
    // Arithmetic
    [PPLUS] = PRIM("+", 0, ANY, FOLD | FIXNUM_ARGS),
    [PMINUS] = PRIM("-", 1, ANY, FOLD | FIXNUM_ARGS),
    [PTIMES] = PRIM("*", 0, ANY, FOLD | FIXNUM_ARGS),
    [PDIV] = PRIM("/", 1, ANY, FOLD | FIXNUM_ARGS),
    [PMOD] = PRIM("modulo", 2, 2, FOLD | FIXNUM_ARGS),
    [PREMAINDER] = PRIM("remainder", 2, 2, FOLD | FIXNUM_ARGS),
    [PTRUNCATEDIVREM] = PRIM("truncate/", 2, 2, FIXNUM_ARGS),
    [PFLOORDIVREM] = PRIM("floor/", 2, 2, FIXNUM_ARGS),
    [PQUOTIENT] = PRIM("quotient", 2, 2, FOLD | FIXNUM_ARGS),
    [PABS] = PRIM("abs", 1, 1, FOLD | FIXNUM_ARGS),

    // Comparison
    [PEQUAL] = PRIM("=", 0, ANY, FOLD | FIXNUM_ARGS),
    [PLT] = PRIM("<", 0, ANY, FOLD | FIXNUM_ARGS),
    [PGT] = PRIM(">", 0, ANY, FOLD | FIXNUM_ARGS),
    [PLEQ] = PRIM("<=", 0, ANY, FOLD | FIXNUM_ARGS),
    [PGEQ] = PRIM(">=", 0, ANY, FOLD | FIXNUM_ARGS),

    // Logic
    [PNOT] = PRIM("not", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PEQ] = PRIM("eq?", 2, 2, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PEQV] = PRIM("eqv?", 2, 2, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PEQUALP] = PRIM("equal?", 2, 2, NO_ALLOC | FOLD | FIXNUM_ARGS),

    // List operations
    [PCONS] = PRIM("cons", 2, 2, PURE | FIXNUM_ARGS),
    [PCAR] = PRIM("car", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PCDR] = PRIM("cdr", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PCAAR] = PRIM("caar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCADR] = PRIM("cadr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDAR] = PRIM("cdar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDDR] = PRIM("cddr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCAAAR] = PRIM("caaar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCAADR] = PRIM("caadr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCADAR] = PRIM("cadar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCADDR] = PRIM("caddr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDAAR] = PRIM("cdaar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDADR] = PRIM("cdadr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDDAR] = PRIM("cddar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDDDR] = PRIM("cdddr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCAAAAR] = PRIM("caaaar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCAAADR] = PRIM("caaadr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCAADAR] = PRIM("caadar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCAADDR] = PRIM("caaddr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCADAAR] = PRIM("cadaar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCADADR] = PRIM("cadadr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCADDAR] = PRIM("caddar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCADDDR] = PRIM("cadddr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDAAAR] = PRIM("cdaaar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDAADR] = PRIM("cdaadr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDADAR] = PRIM("cdadar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDADDR] = PRIM("cdaddr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDDAAR] = PRIM("cddaar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDDADR] = PRIM("cddadr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDDDAR] = PRIM("cdddar", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCDDDDR] = PRIM("cddddr", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PSETCAR] = PRIM("set-car!", 2, 2, NO_ALLOC | FIXNUM_ARGS | UNSPEC),
    [PSETCDR] = PRIM("set-cdr!", 2, 2, NO_ALLOC | FIXNUM_ARGS | UNSPEC),
    [PLIST] = PRIM("list", 0, ANY, PURE | FIXNUM_ARGS),
    [PLENGTH] = PRIM("length", 1, 1, FOLD | FIXNUM_ARGS),
    [PAPPEND] = PRIM("append", 0, ANY, PURE | FIXNUM_ARGS),
    [PAPPENDREVERSE] = PRIM("%append-reverse", 2, 2, BOOTSTRAP | FIXNUM_ARGS),
    [PREVERSE] = PRIM("reverse", 1, 1, FIXNUM_ARGS),
    [PIOTAFIXNUMS] = PRIM("%iota-fixnums", 3, 3, FIXNUM_ARGS),
    [PSORTFIXNUMS] = PRIM("%sort-fixnums", 2, 2, FIXNUM_ARGS),
    [PLASTPAIR] = PRIM("last-pair", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PLISTTAIL] = PRIM("list-tail", 2, 2, NO_ALLOC | FIXNUM_ARGS),
    [PMEMQ] = PRIM("memq", 2, 2, NO_ALLOC | FIXNUM_ARGS),
    [PMEMV] = PRIM("memv", 2, 2, NO_ALLOC | FIXNUM_ARGS),
    [PASSQ] = PRIM("assq", 2, 2, NO_ALLOC | FIXNUM_ARGS),
    [PASSV] = PRIM("assv", 2, 2, NO_ALLOC | FIXNUM_ARGS),
    // The equal? searches: stdlib's member and assoc take an optional
    // comparison procedure, and call these when it is omitted.
    [PMEMBER] = PRIM_AS("%member", 2, 2, NO_ALLOC | FIXNUM_ARGS, "member"),
    [PASSOC] = PRIM_AS("%assoc", 2, 2, NO_ALLOC | FIXNUM_ARGS, "assoc"),

    // Type predicates
    [PSYMP] = PRIM("symbol?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PNUMP] = PRIM("number?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PPROCP] = PRIM("procedure?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PCONSP] = PRIM("pair?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PNULLP] = PRIM("null?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PSTRINGP] = PRIM("string?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PCHARP] = PRIM("char?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PVECTORP] = PRIM("vector?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PBOOLP] = PRIM("boolean?", 1, 1, NO_ALLOC | FOLD | FIXNUM_ARGS),
    [PLISTP] = PRIM("list?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PINTEGERP] = PRIM("integer?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PREALP] = PRIM("real?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PEXACTP] = PRIM("exact?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PINEXACTP] = PRIM("inexact?", 1, 1, NO_ALLOC | FIXNUM_ARGS),

    // I/O
    [PDISPLAY] = PRIM("display", 1, 2, UNSPEC),
    [PWRITE] = PRIM("write", 1, 2, UNSPEC),
    [PWRITESHARED] = PRIM("write-shared", 1, 2, UNSPEC),
    [PWRITESIMPLE] = PRIM("write-simple", 1, 2, UNSPEC),
    [PNEWLINE] = PRIM("newline", 0, 1, UNSPEC),
    [PREAD] = PRIM("read", 0, 1, 0),
    [PREADCHAR] = PRIM("read-char", 0, 1, 0),
    [PREADCHARNOHANG] = PRIM("read-char-no-hang", 0, 1, 0),
    [PUNREADCHAR] = PRIM("unread-char", 1, 2, 0),
    [PPEEKCHAR] = PRIM("peek-char", 0, 1, 0),
    [PWRITECHAR] = PRIM("write-char", 1, 2, UNSPEC),
    [PEOFOBJECT] = PRIM("eof-object", 0, 0, 0),
    [PEOF] = PRIM("eof-object?", 1, 1, 0),
    [PCHARREADY] = PRIM("char-ready?", 0, 1, 0),
    [PREADLINE] = PRIM("read-line", 0, 1, 0),
    [PLOAD] = PRIM("load", 1, 1, SPECIAL),

    // Ports
    [POPENINPUT] = PRIM("open-input-file", 1, 1, 0),
    [POPENOUTPUT] = PRIM("open-output-file", 1, 2, 0),
    [PCLOSEINPUT] = PRIM("close-input-port", 1, 1, 0),
    [PCLOSEOUTPUT] = PRIM("close-output-port", 1, 1, 0),
    [PINPUTPORTP] = PRIM("input-port?", 1, 1, 0),
    [POUTPUTPORTP] = PRIM("output-port?", 1, 1, 0),
    [PCURRENTINPUT] = PRIM("current-input-port", 0, 0, 0),
    [PCURRENTOUTPUT] = PRIM("current-output-port", 0, 0, 0),

    // String operations
    [PSTRLEN] = PRIM("string-length", 1, 1, FOLD | FIXNUM_ARGS),
    [PSTRREF] = PRIM("string-ref", 2, 2, FOLD | FIXNUM_ARGS),
    [PSTRSET] = PRIM("string-set!", 3, 3, FIXNUM_ARGS | UNSPEC),
    [PSTRAPP] = PRIM("string-append", 0, ANY, PURE | FIXNUM_ARGS),
    [PSUBSTR] = PRIM("substring", 1, 3, FIXNUM_ARGS),
    [PSTRSLICE] = PRIM("string-slice", 1, 3, FIXNUM_ARGS),
    [PSTR2SYM] = PRIM("string->symbol", 1, 1, FOLD | FIXNUM_ARGS),
    [PSTR2UNINTSYM] = PRIM("string->uninterned-symbol", 1, 1, 0),
    [PSYM2STR] = PRIM("symbol->string", 1, 1, FIXNUM_ARGS),
    [PSYMLT] = PRIM("symbol<?", 2, 2, FIXNUM_ARGS | NO_ALLOC),
    [PNUM2STR] = PRIM("number->string", 1, 2, FIXNUM_ARGS),
    [PSTR2NUM] = PRIM("string->number", 1, 2, FIXNUM_ARGS),
    [PMAKESTR] = PRIM("make-string", 1, 2, FIXNUM_ARGS),
    [PSTRCOPY] = PRIM("string-copy", 1, 3, FIXNUM_ARGS),
    [PSTR2LIST] = PRIM("string->list", 1, 3, FIXNUM_ARGS),
    [PLIST2STR] = PRIM("list->string", 1, 1, FIXNUM_ARGS),
    [PSTRFILL] = PRIM("string-fill!", 2, 4, FIXNUM_ARGS | UNSPEC),
    [PSTRNFD] = PRIM("string-normalize-nfd", 1, 1, FIXNUM_ARGS),
    [PSTRNFC] = PRIM("string-normalize-nfc", 1, 1, FIXNUM_ARGS),
    [PSTRNFKD] = PRIM("string-normalize-nfkd", 1, 1, FIXNUM_ARGS),
    [PSTRNFKC] = PRIM("string-normalize-nfkc", 1, 1, FIXNUM_ARGS),
    [PSTRFOLD] = PRIM("string-foldcase", 1, 1, FIXNUM_ARGS),
    [PSTRUP] = PRIM("string-upcase", 1, 1, FIXNUM_ARGS),
    [PSTRDOWN] = PRIM("string-downcase", 1, 1, FIXNUM_ARGS),
    [PSTRTITLE] = PRIM("string-titlecase", 1, 1, FIXNUM_ARGS),
    [PSTRINGTOUTF8] = PRIM("string->utf8", 1, 3, FIXNUM_ARGS),
    [PUTF8TOSTRING] = PRIM("utf8->string", 1, 3, FIXNUM_ARGS),

    // String comparisons
    [PSTREQ] = PRIM("string=?", 2, ANY, 0),
    [PSTRLT] = PRIM("string<?", 2, ANY, 0),
    [PSTRGT] = PRIM("string>?", 2, ANY, 0),
    [PSTRLE] = PRIM("string<=?", 2, ANY, 0),
    [PSTRGE] = PRIM("string>=?", 2, ANY, 0),
    [PSTREQI] = PRIM("string-ci=?", 2, ANY, 0),
    [PSTRLTI] = PRIM("string-ci<?", 2, ANY, 0),
    [PSTRGTI] = PRIM("string-ci>?", 2, ANY, 0),
    [PSTRLEI] = PRIM("string-ci<=?", 2, ANY, 0),
    [PSTRGEI] = PRIM("string-ci>=?", 2, ANY, 0),

    // Character operations
    [PCHARCODE] = PRIM("char->integer", 1, 1, FOLD | FIXNUM_ARGS),
    [PCODECHAR] = PRIM("integer->char", 1, 1, FOLD | FIXNUM_ARGS),
    [PCHARUP] = PRIM("char-upcase", 1, 1, FOLD | FIXNUM_ARGS),
    [PCHARDOWN] = PRIM("char-downcase", 1, 1, FOLD | FIXNUM_ARGS),
    [PCHARFOLD] = PRIM("char-foldcase", 1, 1, FIXNUM_ARGS),

    // Character comparisons
    [PCHAREQ] = PRIM("char=?", 2, ANY, FIXNUM_ARGS),
    [PCHARLT] = PRIM("char<?", 2, ANY, FIXNUM_ARGS),
    [PCHARGT] = PRIM("char>?", 2, ANY, FIXNUM_ARGS),
    [PCHARLE] = PRIM("char<=?", 2, ANY, FIXNUM_ARGS),
    [PCHARGE] = PRIM("char>=?", 2, ANY, FIXNUM_ARGS),
    [PCHAREQI] = PRIM("char-ci=?", 2, ANY, FIXNUM_ARGS),
    [PCHARLTI] = PRIM("char-ci<?", 2, ANY, FIXNUM_ARGS),
    [PCHARGTI] = PRIM("char-ci>?", 2, ANY, FIXNUM_ARGS),
    [PCHARLEI] = PRIM("char-ci<=?", 2, ANY, FIXNUM_ARGS),
    [PCHARGEI] = PRIM("char-ci>=?", 2, ANY, FIXNUM_ARGS),

    // Character predicates
    [PCHARALPHA] = PRIM("char-alphabetic?", 1, 1, FIXNUM_ARGS),
    [PCHARNUMERIC] = PRIM("char-numeric?", 1, 1, FIXNUM_ARGS),
    [PCHARWHITE] = PRIM("char-whitespace?", 1, 1, FIXNUM_ARGS),
    [PCHARUPPER] = PRIM("char-upper-case?", 1, 1, FIXNUM_ARGS),
    [PCHARLOWER] = PRIM("char-lower-case?", 1, 1, FIXNUM_ARGS),

    // Vector operations
    [PMAKEVEC] = PRIM("make-vector", 1, 2, FIXNUM_ARGS),
    [PVECTOR] = PRIM("vector", 0, ANY, FIXNUM_ARGS),
    [PVECREF] = PRIM("vector-ref", 2, 2, FIXNUM_ARGS),
    [PVECSET] = PRIM("vector-set!", 3, 3, FIXNUM_ARGS | UNSPEC),
    [PVECLEN] = PRIM("vector-length", 1, 1, FIXNUM_ARGS),
    [PVECFILL] = PRIM("vector-fill!", 2, 4, FIXNUM_ARGS | UNSPEC),
    [PLIST2VEC] = PRIM("list->vector", 1, 1, FIXNUM_ARGS),
    [PVEC2LIST] = PRIM("vector->list", 1, 3, FIXNUM_ARGS),

    // Math functions
    [PSQRT] = PRIM("sqrt", 1, 1, FOLD | FIXNUM_ARGS),
    [PEXPT] = PRIM("expt", 2, 2, FOLD | FIXNUM_ARGS),
    [PSIN] = PRIM("sin", 1, 1, FOLD | FIXNUM_ARGS),
    [PCOS] = PRIM("cos", 1, 1, FOLD | FIXNUM_ARGS),
    [PTAN] = PRIM("tan", 1, 1, FOLD | FIXNUM_ARGS),
    [PASIN] = PRIM("asin", 1, 1, FOLD | FIXNUM_ARGS),
    [PACOS] = PRIM("acos", 1, 1, FOLD | FIXNUM_ARGS),
    [PATAN] = PRIM("atan", 1, 2, FOLD | FIXNUM_ARGS),
    [PLOG] = PRIM("log", 1, 2, FOLD | FIXNUM_ARGS),
    [PEXP] = PRIM("exp", 1, 1, FOLD | FIXNUM_ARGS),
    [PLOG1P] = PRIM("log1p", 1, 1, FIXNUM_ARGS),
    [PEXPM1] = PRIM("expm1", 1, 1, FIXNUM_ARGS),
    [PSQRT1PM1] = PRIM("sqrt1pm1", 1, 1, FIXNUM_ARGS),
    [PLOG1PEXP] = PRIM("log1pexp", 1, 1, FIXNUM_ARGS),
    [PFLOOR] = PRIM("floor", 1, 1, FOLD | FIXNUM_ARGS),
    [PCEILING] = PRIM("ceiling", 1, 1, FOLD | FIXNUM_ARGS),
    [PTRUNCATE] = PRIM("truncate", 1, 1, FOLD | FIXNUM_ARGS),
    [PROUND] = PRIM("round", 1, 1, FOLD | FIXNUM_ARGS),

    // Random numbers (SRFI-27)
    [PRANDOMINTEGER] = PRIM("random-integer", 1, 1, 0),
    [PRANDOMREAL] = PRIM("random-real", 0, 0, 0),
    [PRANDOMSEED] = PRIM("random-seed!", 1, 1, UNSPEC),

    // Process control (exit is a Scheme wrapper in stdlib.scm that runs
    // dynamic-wind after-thunks first; this is the raw primitive behind it)
    [PEXIT] = PRIM_AS("primitive-exit", 0, 1, 0, "exit"),

    // Bitwise operations
    [PBITWISEAND] = PRIM("bitwise-and", 0, ANY, FIXNUM_ARGS),
    [PBITWISEIOR] = PRIM("bitwise-ior", 0, ANY, FIXNUM_ARGS),
    [PBITWISENOT] = PRIM("bitwise-not", 1, 1, FIXNUM_ARGS),
    [PBITWISEXOR] = PRIM("bitwise-xor", 0, ANY, FIXNUM_ARGS),
    [PARITHSHIFT] = PRIM("arithmetic-shift", 2, 2, FIXNUM_ARGS),

    // Bytevector operations
    [PMAKEBYTEVEC] = PRIM("make-bytevector", 1, 2, FIXNUM_ARGS),
    [PBYTEVECREF] = PRIM("bytevector-u8-ref", 2, 2, FIXNUM_ARGS),
    [PBYTEVECSET] = PRIM("bytevector-u8-set!", 3, 3, FIXNUM_ARGS | UNSPEC),
    [PBYTEVECLEN] = PRIM("bytevector-length", 1, 1, FIXNUM_ARGS),
    [PBYTEVECCOPY] = PRIM("bytevector-copy", 1, 3, FIXNUM_ARGS),
    [PBYTEVECCOPYTO] = PRIM("bytevector-copy!", 3, 5, FIXNUM_ARGS),
    [PBYTEVECAPPEND] = PRIM("bytevector-append", 0, ANY, FIXNUM_ARGS),
    [PBYTEVEC] = PRIM("bytevector", 0, ANY, FIXNUM_ARGS),
    [PBYTEVECUP] = PRIM("bytevector?", 1, 1, FIXNUM_ARGS),

    // Misc
    [PCOMMANDLINE] = PRIM("command-line", 0, 0, 0),
    [PWRITETOSTRING] = PRIM("write-to-string", 1, 1, 0),
    [PLISTREF] = PRIM("list-ref", 2, 2, NO_ALLOC),

    // Binary I/O
    [POPENBINARYINPUT] = PRIM("open-binary-input-file", 1, 1, 0),
    [POPENBINARYOUTPUT] = PRIM("open-binary-output-file", 1, 1, 0),
    [PREADBYTEVEC] = PRIM("read-bytevector", 2, 2, 0),
    [PREADBYTEVECINTO] = PRIM("read-bytevector!", 2, 4, 0),
    [PWRITEBYTEVEC] = PRIM("write-bytevector", 2, 4, UNSPEC),
    [PREADSTRING] = PRIM("read-string", 1, 2, 0),
    [PWRITESTRING] = PRIM("write-string", 1, 4, UNSPEC),
    [PU8READY] = PRIM("u8-ready?", 0, 1, 0),
    [PPEEKU8] = PRIM("peek-u8", 0, 1, 0),

    // File system
    [PFILEEXISTS] = PRIM("file-exists?", 1, 1, 0),
    [PFILEREGULARP] = PRIM("file-regular?", 1, 1, 0),
    [PFILEDIRECTORYP] = PRIM("file-directory?", 1, 1, 0),
    [PDELETEFILE] = PRIM("delete-file", 1, 1, 0),
    [PMAKEDIRECTORY] = PRIM("make-directory", 1, 1, 0),
    [PDELETEDIRECTORY] = PRIM("delete-directory", 1, 1, 0),
    [PRENAMEFILE] = PRIM("rename-file", 2, 2, 0),
    [PCURRENTDIRECTORY] = PRIM("current-directory", 0, 1, 0),
    [PDIRECTORYFILES] = PRIM("directory-files", 1, 1, 0),
    [PTEMPFILEPATH] = PRIM("temporary-file-path", 0, 0, 0),
    [PGETENV] = PRIM("get-environment-variable", 1, 1, 0),

    // Control
    [PAPPLY] = PRIM("apply", 1, ANY, SPECIAL),
    [PREGISTERWINDS] = PRIM("%register-winds!", 1, 1, BOOTSTRAP),
    [PCALLCC] = PRIM("call/cc", 1, 1, SPECIAL),

    // Misc
    [PERROR] = PRIM("error", 0, ANY, 0),
    [PRAISENOW] = PRIM("raise-now", 1, 1, SPECIAL),
    [PGENSYM] = PRIM("gensym", 0, 0, 0),
    [PSYNTAXTRANSFORMERP] = PRIM("%syntax-transformer?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PGCFLIP] = PRIM("gc-flip", 0, 0, 0),
    [PGCSTATS] = PRIM("gc-stats", 0, 0, 0),

    // R3RS numeric tower
    [PCOMPLEXP] = PRIM("complex?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PRATIONALP] = PRIM("rational?", 1, 1, NO_ALLOC | FIXNUM_ARGS),
    [PNUMERATOR] = PRIM("numerator", 1, 1, FIXNUM_ARGS),
    [PDENOMINATOR] = PRIM("denominator", 1, 1, FIXNUM_ARGS),
    [PMAKERECT] = PRIM("make-rectangular", 2, 2, FIXNUM_ARGS),
    [PMAKEPOLAR] = PRIM("make-polar", 2, 2, FIXNUM_ARGS),
    [PREALPART] = PRIM("real-part", 1, 1, FIXNUM_ARGS),
    [PIMAGPART] = PRIM("imag-part", 1, 1, FIXNUM_ARGS),
    [PMAGNITUDE] = PRIM("magnitude", 1, 1, FIXNUM_ARGS),
    [PANGLE] = PRIM("angle", 1, 1, FIXNUM_ARGS),
    [PEXACT2INEXACT] = PRIM("exact->inexact", 1, 1, FIXNUM_ARGS),
    [PINEXACT2EXACT] = PRIM("inexact->exact", 1, 1, FIXNUM_ARGS),
    [PRATIONALIZE] = PRIM("rationalize", 2, 2, FIXNUM_ARGS),
    [PFINITE] = PRIM("finite?", 1, 1, FIXNUM_ARGS),
    [PINFINITE] = PRIM("infinite?", 1, 1, FIXNUM_ARGS),
    [PNAN] = PRIM("nan?", 1, 1, FIXNUM_ARGS),

    // String constructor
    [PSTRING] = PRIM("string", 0, ANY, 0),

    // Transcript
    [PTRANSCRIPTON] = PRIM("transcript-on", 1, 1, 0),
    [PTRANSCRIPTOFF] = PRIM("transcript-off", 0, 0, 0),

    // R5RS multiple values
    [PVALUES] = PRIM("values", 0, ANY, FIXNUM_ARGS),
    [PCALLWITHVALUES] = PRIM("call-with-values", 2, 2, SPECIAL),

    // R5RS eval and environments
    [PEVAL] = PRIM("eval", 2, 2, SPECIAL),
    [PSCHEMEENV] = PRIM("scheme-report-environment", 1, 1, 0),
    [PNULLENV] = PRIM("null-environment", 1, 1, 0),
    [PR7RSENV] = PRIM("%r7rs-environment", 0, 1, 0),
    [PR7RSEXPORTS] = PRIM("%r7rs-library-binding-names", 1, 1, 0),
    [PIMPORTBINDINGREF] = PRIM("%import-binding-reference", 1, 2, 0),
    [PINTERACTIONENV] = PRIM("interaction-environment", 0, 0, SPECIAL),

    // String ports
    [POPENOUTPUTSTRING] = PRIM("open-output-string", 0, 0, 0),
    [PGETOUTPUTSTRING] = PRIM("get-output-string", 1, 1, 0),
    [POPENINPUTSTRING] = PRIM("open-input-string", 1, 3, 0),
    [PSTRINGPORTP] = PRIM("string-port?", 1, 1, 0),

    // Internal port setters
    [PSETCURRENTINPUT] = PRIM("set-current-input-port!", 1, 1, UNSPEC),
    [PSETCURRENTOUTPUT] = PRIM("set-current-output-port!", 1, 1, UNSPEC),
    [PSETCURRENTERROR] = PRIM("set-current-error-port!", 1, 1, UNSPEC),
    [PCURRENTERROR] = PRIM("current-error-port", 0, 0, 0),
    [PFLUSHOUTPUT] = PRIM("flush-output-port", 0, 1, UNSPEC),
    [PCURRENTSECOND] = PRIM("current-second", 0, 0, 0),
    [PCURRENTJIFFY] = PRIM("current-jiffy", 0, 0, 0),
    [PJIFFIESPERSECOND] = PRIM("jiffies-per-second", 0, 0, 0),
    [PGETENVS] = PRIM("get-environment-variables", 0, 0, 0),
    [PEMERGENCYEXIT] = PRIM("emergency-exit", 0, 1, 0),
    [PFEATURES] = PRIM("features", 0, 0, 0),

    // Hash tables
    [PMAKEHASHTABLE] = PRIM("make-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKESTRINGHASHTABLE] = PRIM("make-string-hash-table", 0, 1,
                                  FIXNUM_ARGS),
    [PMAKESTRINGCIHASHTABLE] = PRIM("make-string-ci-hash-table", 0, 1,
                                    FIXNUM_ARGS),
    [PMAKESTRONGEQHASHTABLE] = PRIM("make-strong-eq-hash-table", 0, 1,
                                    FIXNUM_ARGS),
    [PMAKEEQHASHTABLE] = PRIM("make-eq-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKESTRONGEQVHASHTABLE] = PRIM("make-strong-eqv-hash-table", 0, 1,
                                     FIXNUM_ARGS),
    [PMAKEEQVHASHTABLE] = PRIM("make-eqv-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKEEQUALHASHTABLE] = PRIM("make-equal-hash-table", 0, 1, FIXNUM_ARGS),
    [PHASHTABLEP] = PRIM("hash-table?", 1, 1, FIXNUM_ARGS),
    [PHASHTABLEREF] = PRIM("hash-table-ref", 2, 3, FIXNUM_ARGS),
    [PHASHTABLESET] = PRIM("hash-table-set!", 1, ANY, FIXNUM_ARGS | UNSPEC),
    [PHASHTABLEDELETE] = PRIM("hash-table-delete!", 1, ANY, FIXNUM_ARGS),
    [PHASHTABLEEXISTS] = PRIM("hash-table-exists?", 2, 2, FIXNUM_ARGS),
    [PHASHTABLESIZE] = PRIM("hash-table-size", 1, 1, FIXNUM_ARGS),
    [PHASHTABLECLEAR] = PRIM("hash-table-clear!", 1, 1, FIXNUM_ARGS | UNSPEC),
    [PHASHTABLEKEYS] = PRIM("hash-table-keys", 1, 1, FIXNUM_ARGS),
    [PHASHTABLEVALUES] = PRIM("hash-table-values", 1, 1, FIXNUM_ARGS),
    [PHASHTABLESNAPSHOT] = PRIM("%hash-table-snapshot", 1, 1, FIXNUM_ARGS),
    [PHASHTABLEENTRIES] = PRIM("hash-table-entries", 1, 1, FIXNUM_ARGS),
    [PHASHTABLEPOP] = PRIM("hash-table-pop!", 1, 1, FIXNUM_ARGS),
    [PHASHTABLEALIST] = PRIM("hash-table->alist", 1, 1, FIXNUM_ARGS),
    [PHASHTABLECOPY] = PRIM("hash-table-copy", 1, 2, FIXNUM_ARGS),
    [PHASHTABLEEQUIV] = PRIM("hash-table-equivalence-function", 1, 1,
                             FIXNUM_ARGS),
    [PHASHTABLEHASH] = PRIM("%hash-table-hash", 2, 3, FIXNUM_ARGS),
    [PHASH] = PRIM("hash", 1, 2, FIXNUM_ARGS),
    [PSTRINGHASH] = PRIM("%string-hash", 1, 1, FIXNUM_ARGS),
    [PHASHBYIDENTITY] = PRIM("hash-by-identity", 1, 2, FIXNUM_ARGS),

    // Records: internal, wrapped by define-record-type and the MIT record
    // procedures in stdlib.scm
    [PMAKERECORDTYPE] =
        PRIM_AS("%make-record-type", 2, 3, 0, "make-record-type"),
    [PRECORDTYPEP] = PRIM_AS("%record-type?", 1, 1, 0, "record-type?"),
    [PRECORDTYPENAME] =
        PRIM_AS("%record-type-name", 1, 1, 0, "record-type-name"),
    [PRECORDTYPEFIELDNAMES] = PRIM_AS("%record-type-field-names", 1, 1, 0,
                                      "record-type-field-names"),
    [PRECORDTYPEFIELDINDEX] = PRIM("%record-type-field-index", 3, 3, 0),
    [PRECORDTYPESEALEDP] = PRIM("%record-type-sealed?", 1, 1, 0),
    [PRECORDLAYOUT] = PRIM("%record-layout", 3, 3, 0),
    [PMAKERECORD] = PRIM("%make-record", 2, ANY, OWN_ARITY | FIXNUM_ARGS),
    [PRECORDP] = PRIM_AS("%record?", 1, 1, 0, "record?"),
    [PRECORDOFP] = PRIM("%record-of?", 2, 2, 0),
    [PRECORDTYPEDESCRIPTOR] = PRIM_AS("%record-type-descriptor", 1, 1, 0,
                                      "record-type-descriptor"),
    [PRECORDREF] = PRIM("%record-ref", 4, 4, FIXNUM_ARGS),
    [PRECORDSET] = PRIM("%record-set!", 5, 5, FIXNUM_ARGS | UNSPEC),
    [PREGISTERBUILTINRECORDTYPE] =
        PRIM("%register-builtin-record-type!", 2, 2, 0),

    // R7RS-ish port predicates
    [PPORTOPENP] = PRIM("port-open?", 1, 1, 0),
    [PINPUTPORTOPENP] = PRIM("input-port-open?", 1, 1, 0),
    [POUTPUTPORTOPENP] = PRIM("output-port-open?", 1, 1, 0),
    [PTEXTUALPORTP] = PRIM("textual-port?", 1, 1, 0),
    [PBINARYPORTP] = PRIM("binary-port?", 1, 1, 0),

    // Bound only while the standard library loads (main.c)
    [PUNICODEASSIGNED] = PRIM("%unicode-assigned?", 1, 1, BOOTSTRAP),
    [PCHARCOMBINING] = PRIM("%char-combining?", 1, 1, BOOTSTRAP),
    [PSTRGRAPHEMEBOUNDARIES] = PRIM("%string-grapheme-boundaries", 1, 1, BOOTSTRAP),
    [PCHARGRAPHEME] = PRIM("%char-grapheme-property", 1, 1, BOOTSTRAP),
    [PUNICODEPUNCTUATION] = PRIM("%unicode-punctuation?", 1, 1, BOOTSTRAP),
    [PUNICODESYMBOL] = PRIM("%unicode-symbol?", 1, 1, BOOTSTRAP),
    // MIT library support (stdlib.scm "MIT library procedures")
    [PRUNTIME] = PRIM("runtime", 0, 0, 0),
    [PCOMPOUNDPROCP] = PRIM("compound-procedure?", 1, 1, NO_ALLOC),
    [PCONTINUATIONP] = PRIM("continuation?", 1, 1, NO_ALLOC),
    [PSAMEPROCCODEP] = PRIM("%same-procedure-code?", 2, 2, NO_ALLOC),
    [PDISCARDBACKTRACE] = PRIM("%discard-backtrace", 0, 0, NO_ALLOC | UNSPEC),
    // Procedural macro transformers (macros.c)
    [PMACRORENAME] = PRIM_AS("%macro-rename", 1, 1, 0, "rename"),
    [PMACROCOMPARE] = PRIM_AS("%macro-compare", 2, 2, 0, "compare"),
    [PMACROERRORHANDLER] = PRIM_AS("%macro-transformer-error-handler", 1, 2, 0,
                                   "macro transformer error handler"),
    [PMACRORETURN] = PRIM_AS("%macro-transformer-return", 1, 1, 0,
                             "macro transformer return"),
    [PCLOSESYNTAX] = PRIM("close-syntax", 2, 2, 0),
    [PMAKESYNCLOSURE] = PRIM("make-syntactic-closure", 3, 3, 0),
    [PIDENTIFIERP] = PRIM("identifier?", 1, 1, 0),
    [PIDENTIFIEREQ] = PRIM("identifier=?", 4, 4, 0),
    [PSTRCOPYRANGE] = PRIM("%string-copy-range!", 5, 5, BOOTSTRAP),
    [PSTRRANGETOVEC] = PRIM("%string-range->vector", 3, 3, BOOTSTRAP),
    [PSTRSEARCHRANGE] = PRIM("%string-search-range", 5, 5, BOOTSTRAP),
    [PSTRAFFIX] = PRIM("%string-affix?", 3, 4, BOOTSTRAP),
    [PVECRANGETOSTR] = PRIM("%vector-range->string", 3, 3, BOOTSTRAP),
    [PVECAPPEND] = PRIM("%vector-append", 0, ANY, BOOTSTRAP),
    [PVECCOPYRANGE] = PRIM("%vector-copy-range!", 5, 5, BOOTSTRAP | NO_ALLOC | UNSPEC),
    [PVECSLICE] = PRIM("%vector-slice", 3, 3, BOOTSTRAP),
    [PBYTEVECCOLLECTCHUNKS] = PRIM("%bytevector-collect-chunks", 1, 1, BOOTSTRAP),
    [PBYTEVECPREPENDCHUNKS] = PRIM("%bytevector-prepend-chunks", 2, 2, BOOTSTRAP),
    [PWRITEU8FILE] = PRIM("%write-u8-file", 2, 2, BOOTSTRAP | NO_ALLOC),
    [PREADU8FILE] = PRIM("%read-u8-file", 1, 1, BOOTSTRAP | NO_ALLOC),
    [PGCD] = PRIM("%gcd2", 2, 2, BOOTSTRAP),
    [PINTEGERLENGTH] = PRIM("%integer-length", 1, 1, BOOTSTRAP),
    [PLISTCOPY] = PRIM("%list-copy", 1, 1, BOOTSTRAP),
    [PCONCATENATE] = PRIM("%concatenate", 1, 1, BOOTSTRAP),
    [PSTRINGCONCATENATE] = PRIM("%string-concatenate", 1, 1, BOOTSTRAP),
    [PVECSPLICE] = PRIM("%quasiquote-vector-splice", 1, 1, BOOTSTRAP),
    [PSORTSTRINGS] = PRIM("%sort-strings", 2, 2, BOOTSTRAP),
    [PMAXMIN] = PRIM("%max-min", 3, 3, BOOTSTRAP | FIXNUM_ARGS),

    // Introspection
    [PPROCARITY] = PRIM("procedure-arity", 1, 1, 0),

    [PFRESHLINE] = PRIM("fresh-line", 0, 1, UNSPEC),

    [PMAKEKEYWEAKEQHASHTABLE] =
        PRIM("make-key-weak-eq-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKEKEYWEAKEQVHASHTABLE] =
        PRIM("make-key-weak-eqv-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKEDATUMWEAKEQHASHTABLE] =
        PRIM("make-datum-weak-eq-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKEDATUMWEAKEQVHASHTABLE] =
        PRIM("make-datum-weak-eqv-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKEKEYEPHEMERALEQHASHTABLE] =
        PRIM("make-key-ephemeral-eq-hash-table", 0, 1, FIXNUM_ARGS),
    [PMAKEKEYEPHEMERALEQVHASHTABLE] =
        PRIM("make-key-ephemeral-eqv-hash-table", 0, 1, FIXNUM_ARGS),
    [PHASHTABLEEMPTYCOPY] = PRIM("hash-table-empty-copy", 1, 1, FIXNUM_ARGS),
    [PREVLIST2VEC] = PRIM("%reverse-list->vector", 1, 1, BOOTSTRAP),
    [PREVLIST2STR] = PRIM("%reverse-list->string", 1, 1, BOOTSTRAP),
    [PSTRMATCHLENGTH] = PRIM("%string-match-length", 3, 3, BOOTSTRAP),
    [PSTRFINDCHARSET] = PRIM("%string-find-char-in-set", 5, 6, BOOTSTRAP),
    [PSTRSPLITFIELDS] = PRIM("%string-split-fields", 4, 4, BOOTSTRAP),
    [PSTRFINDCHARCI] = PRIM("%string-find-char-ci", 5, 5, BOOTSTRAP),
};

const primitive_alias primitive_aliases[] = {
    {"logp1", PLOG1P},
    {"call-with-current-continuation", PCALLCC},
    {"flush-output", PFLUSHOUTPUT},
    {NULL, 0},
};
