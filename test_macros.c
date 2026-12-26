// Unit tests for macro module
#define _POSIX_C_SOURCE 200809L
#include "compiled_pattern.h"
#include "context.h"
#include "env.h"
#include "eval.h"
#include "eval_internal.h"
#include "macros.h"
#include "reader.h"
#include "test_framework.h"
#include "types.h"
#include <stdint.h>

// ============================================================================
// Helper: Create patterns and templates from atoms
// ============================================================================

static unsigned atom(const char *s)
{
    return atom_from_string(s);
}

// Read the first datum from a Scheme source string
static unsigned read_from_string(const char *str)
{
    FILE *f = fmemopen((void *)str, strlen(str), "r");
    if (!f)
        return TOK_ERROR;
    unsigned result = read_obj_port(f);
    reader_forget_port(f);
    fclose(f);
    return result;
}

// Build a transformer from a (syntax-rules ...) form and apply it to a
// call form - the production entry points, so these tests exercise the
// real matcher rather than an internal helper.
static unsigned expand_with(const char *rules, const char *call)
{
    unsigned tform = read_from_string(rules);
    if (tform == TOK_ERROR)
        return TOK_ERROR;
    unsigned transformer = make_syntax_transformer(tform, 0);
    if (transformer == TOK_ERROR)
        return TOK_ERROR;
    unsigned input = read_from_string(call);
    if (input == TOK_ERROR)
        return TOK_ERROR;
    return apply_syntax(transformer, input, 0, 0);
}

static int is_fixnum_value(unsigned x, int64_t val)
{
    return IS_NUM(x) && CELL_ID(x) == val;
}

// ============================================================================
// Pattern Matching Tests - Basic (via production apply_syntax)
// ============================================================================

TEST(strip_core_aliases_copies_nested_vectors_directly)
{
    GC_GUARD;
    unsigned alias = core_alias_cell(CF_IF);
    unsigned inner = make_vector(2, alias);
    gc_protect(&inner);
    unsigned source = make_vector(1, inner);
    gc_protect(&source);

    unsigned result = macros_strip_core_aliases(source);
    ASSERT(IS_VECTOR(result) && result != source);
    ASSERT_EQ(vector_len(result), 1);
    unsigned stripped_inner = vector_data_ptr(result)[0];
    ASSERT(IS_VECTOR(stripped_inner) && stripped_inner != inner);
    ASSERT_EQ(vector_len(stripped_inner), 2);
    for (unsigned i = 0; i < 2; i++) {
        unsigned element = vector_data_ptr(stripped_inner)[i];
        ASSERT(IS_SYMBOL(element));
        ASSERT_EQ(CELL_ID(element), ctx.kw_if);
        ASSERT_EQ(vector_data_ptr(inner)[i], alias);
    }
    ASSERT_EQ(macros_strip_core_aliases(result), result);
    PASS();
}

TEST(match_empty_pattern)
{
    // Zero-argument rule matches exactly-zero arguments
    ASSERT(is_fixnum_value(expand_with(
               "(syntax-rules () ((_) 7))", "(m)"),
           7));
    ASSERT(expand_with("(syntax-rules () ((_) 7))", "(m 1)") == TOK_ERROR);
    PASS();
}

TEST(match_atom_binds_value)
{
    // Atom pattern binds the input value
    ASSERT(is_fixnum_value(expand_with("(syntax-rules () ((_ x) x))",
                                       "(m 42)"),
                           42));
    PASS();
}

TEST(match_literal_exact)
{
    // Literal pattern requires exact match
    unsigned r = expand_with("(syntax-rules (foo) ((_ foo) foo))", "(m foo)");
    ASSERT(IS_ATOM(r));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(r)], "foo");
    PASS();
}

TEST(match_literal_fails)
{
    // Literal pattern fails on mismatch
    ASSERT(expand_with("(syntax-rules (foo) ((_ foo) (quote yes)))",
                       "(m bar)") == TOK_ERROR);
    PASS();
}

TEST(match_non_list_literal_spec_rejected)
{
    // Production validates that the literals position is a proper list
    ASSERT(expand_with("(syntax-rules 7 ((_ x) x))", "(m 6)") == TOK_ERROR);
    PASS();
}

TEST(match_direct_fixnum_literal)
{
    ASSERT(is_fixnum_value(expand_with("(syntax-rules () ((_ 42) 42))",
                                       "(m 42)"),
                           42));

    ASSERT(expand_with("(syntax-rules () ((_ 42) (quote yes)))",
                       "(m 41)") == TOK_ERROR);
    PASS();
}

TEST(match_underscore)
{
    // Underscore matches anything without binding
    unsigned r = expand_with("(syntax-rules () ((_ _) _))", "(m 99)");
    ASSERT(IS_ATOM(r));
    ASSERT_STR_EQ(ctx.atom_table[CELL_ID(r)], "_");
    PASS();
}

// ============================================================================
// Pattern Matching Tests - Lists
// ============================================================================

TEST(match_simple_list)
{
    // Pattern (x y) matches input (1 2); echoed in reversed order
    unsigned r = expand_with("(syntax-rules () ((_ x y) (y x)))", "(m 1 2)");
    ASSERT(IS_PAIR(r));
    ASSERT(is_fixnum_value(car(r), 2));
    ASSERT(is_fixnum_value(cadr(r), 1));
    PASS();
}

TEST(match_nested_list)
{
    // Pattern (x) destructures a one-element list; template rebuilds it
    unsigned r = expand_with("(syntax-rules () ((_ (x)) (x)))", "(m (42))");
    ASSERT(IS_PAIR(r));
    ASSERT(is_fixnum_value(car(r), 42));
    ASSERT(cdr(r) == 0);
    PASS();
}

TEST(match_dotted_pair_tail)
{
    // Dotted formals accept improper input tails
    ASSERT(is_fixnum_value(expand_with("(syntax-rules () ((_ x . y) x))",
                                       "(m 1 . 2)"),
                           1));
    PASS();
}

TEST(match_list_length_mismatch)
{
    // Pattern (x y) doesn't match input (1 2 3)
    ASSERT(expand_with("(syntax-rules () ((_ x y) (quote no)))",
                       "(m 1 2 3)") == TOK_ERROR);
    PASS();
}

// ============================================================================
// Pattern Matching Tests - Ellipsis
// ============================================================================

TEST(match_ellipsis_zero)
{
    // Pattern (x ...) matches empty input; bare x inserts the empty list
    unsigned r = expand_with("(syntax-rules () ((_ x ...) x))", "(m)");
    ASSERT(r == 0);
    PASS();
}

TEST(match_ellipsis_multiple)
{
    // Pattern (x ...) matches (1 2 3); bare x inserts the whole list
    unsigned r = expand_with("(syntax-rules () ((_ x ...) x))", "(m 1 2 3)");
    ASSERT(IS_PAIR(r));
    ASSERT(list_length(r) == 3);
    ASSERT(is_fixnum_value(car(r), 1));
    ASSERT(is_fixnum_value(cadr(r), 2));
    ASSERT(is_fixnum_value(cddr(r) ? car(cddr(r)) : 0, 3));
    PASS();
}

TEST(match_ellipsis_with_tail)
{
    // Pattern (x ... y) splits input (1 2 3) with y bound to 3
    unsigned r =
        expand_with("(syntax-rules () ((_ x ... y) (+ 40 y)))", "(m 1 2 3)");
    ASSERT(IS_PAIR(r));
    ASSERT(is_fixnum_value(cadr(r), 40));
    ASSERT(is_fixnum_value(car(cddr(r)), 3));
    PASS();
}

// ============================================================================
// Pattern Matching Tests - Vectors
// ============================================================================

TEST(match_vector_simple)
{
    // Vector pattern binds element-wise; vector template echoes values
    unsigned r = expand_with("(syntax-rules () ((_ #(x y)) #(y x)))",
                             "(m #(1 2))");
    ASSERT(IS_VECTOR(r));
    ASSERT(vector_len(r) == 2);
    ASSERT(is_fixnum_value(vector_data_ptr(r)[0], 2));
    ASSERT(is_fixnum_value(vector_data_ptr(r)[1], 1));
    PASS();
}

TEST(introduced_lambda_formals_survive_collection)
{
    GC_GUARD;
    unsigned env = default_environment();
    gc_protect(&env);
    unsigned rules = read_from_string(
        "(syntax-rules () ((_ e) (lambda (first . rest) (first rest e))))");
    unsigned transformer = make_syntax_transformer(rules, env);
    gc_protect(&transformer);
    unsigned input = read_from_string("(m rest)");
    gc_protect(&input);

    // Generating each fresh name can move the formal it replaces.
    const char *previous = getenv("VESPER_GC_STRESS_MAJOR");
    char *saved = previous ? strdup(previous) : NULL;
    ASSERT(!previous || saved);
    ASSERT_EQ(setenv("VESPER_GC_STRESS_MAJOR", "1", 1), 0);
    init_gc_stress();
    set_alloc_gc_root(&env);
    unsigned result = apply_syntax(transformer, input, env, NULL);
    set_alloc_gc_root(NULL);
    int restored = saved ? setenv("VESPER_GC_STRESS_MAJOR", saved, 1)
                         : unsetenv("VESPER_GC_STRESS_MAJOR");
    free(saved);
    init_gc_stress();
    ASSERT_EQ(restored, 0);

    ASSERT(IS_PAIR(result) && IS_PAIR(cadr(result)) && IS_PAIR(caddr(result)));
    unsigned params = cadr(result), body = caddr(result);
    ASSERT(IS_SYMBOL(car(params)) && IS_SYMBOL(cdr(params)));
    ASSERT(CELL_ID(car(params)) != intern("first"));
    ASSERT(CELL_ID(cdr(params)) != intern("rest"));
    ASSERT_EQ(CELL_ID(car(params)), CELL_ID(car(body)));
    ASSERT_EQ(CELL_ID(cdr(params)), CELL_ID(cadr(body)));
    ASSERT_EQ(CELL_ID(caddr(body)), intern("rest"));
    PASS();
}

TEST(hygienized_vector_template_preserves_neighbors_of_renamed_binder)
{
    unsigned result = expand_with(
        "(syntax-rules () ((_ v) #(v (lambda (scratch) scratch) v)))",
        "(m 17)");
    ASSERT(IS_VECTOR(result));
    ASSERT_EQ(vector_len(result), 3);
    ASSERT(is_fixnum_value(vector_data_ptr(result)[0], 17));
    ASSERT(is_fixnum_value(vector_data_ptr(result)[2], 17));
    unsigned lambda = vector_data_ptr(result)[1];
    ASSERT(IS_PAIR(lambda) && IS_PAIR(cadr(lambda)));
    unsigned formal = car(cadr(lambda));
    ASSERT(IS_SYMBOL(formal));
    ASSERT(CELL_ID(formal) != intern("scratch"));
    ASSERT(IS_SYMBOL(caddr(lambda)));
    ASSERT_EQ(CELL_ID(formal), CELL_ID(caddr(lambda)));
    PASS();
}

TEST(vector_template_expands_fixed_prefix_and_multiple_ellipsis_groups)
{
    unsigned result = expand_with(
        "(syntax-rules () ((_ (x ...) (y ...)) #(7 #(8) x ... 9 y ... 10)))",
        "(m () (1 2))");
    ASSERT(IS_VECTOR(result));
    ASSERT_EQ(vector_len(result), 6);
    unsigned *data = vector_data_ptr(result);
    ASSERT(is_fixnum_value(data[0], 7));
    ASSERT(IS_VECTOR(data[1]) && vector_len(data[1]) == 1);
    ASSERT(is_fixnum_value(vector_data_ptr(data[1])[0], 8));
    ASSERT(is_fixnum_value(data[2], 9));
    ASSERT(is_fixnum_value(data[3], 1));
    ASSERT(is_fixnum_value(data[4], 2));
    ASSERT(is_fixnum_value(data[5], 10));
    PASS();
}

TEST(ellipsis_groups_advance_parallel_match_lists)
{
    unsigned result = expand_with(
        "(syntax-rules () ((_ (x ...) (y ...)) #((x y) ... (x y) ...)))",
        "(m (1 2 3) (4 5 6))");
    ASSERT(IS_VECTOR(result));
    ASSERT_EQ(vector_len(result), 6);
    for (unsigned i = 0; i < 6; i++) {
        unsigned item = vector_data_ptr(result)[i];
        ASSERT(IS_PAIR(item) && IS_PAIR(cdr(item)));
        ASSERT(is_fixnum_value(car(item), i % 3 + 1));
        ASSERT(is_fixnum_value(cadr(item), i % 3 + 4));
        ASSERT_EQ(cddr(item), 0);
    }
    PASS();
}

TEST(match_vector_length_mismatch)
{
    // Pattern #(_ _) doesn't match input #(1)
    ASSERT(expand_with("(syntax-rules () ((_ #(_ _)) (quote no)))",
                       "(m #(1))") == TOK_ERROR);
    PASS();
}

// ============================================================================
// Template Expansion Tests
// ============================================================================

TEST(expand_atom_passthrough)
{
    // Unbound atom passes through unchanged
    unsigned tmpl = atom("foo");
    unsigned result = syntax_expand(tmpl, 0, 0, ctx.kw_ellipsis);
    ASSERT(result == tmpl);
    PASS();
}

TEST(expand_atom_substitute)
{
    // Bound atom substitutes its value
    unsigned tmpl = atom("x");
    unsigned val = store(42);
    unsigned binding = alloc_cons(tmpl, val);
    unsigned bindings = alloc_cons(binding, 0);
    unsigned result = syntax_expand(tmpl, bindings, 0, ctx.kw_ellipsis);
    ASSERT_EQ(CELL_ID(result), 42);
    PASS();
}

TEST(expand_list)
{
    // List template expands elements
    unsigned x = atom("x");
    unsigned y = atom("y");
    unsigned tmpl = alloc_cons(x, alloc_cons(y, 0));

    unsigned bx = alloc_cons(x, store(1));
    unsigned by = alloc_cons(y, store(2));
    unsigned bindings = alloc_cons(bx, alloc_cons(by, 0));

    unsigned result = syntax_expand(tmpl, bindings, 0, ctx.kw_ellipsis);
    ASSERT(IS_PAIR(result));
    ASSERT_EQ(CELL_ID(car(result)), 1);
    ASSERT_EQ(CELL_ID(cadr(result)), 2);
    PASS();
}

TEST(expand_nested_list)
{
    // Nested list template expands recursively
    unsigned x = atom("x");
    unsigned tmpl = alloc_cons(alloc_cons(x, 0), 0);

    unsigned binding = alloc_cons(x, store(42));
    unsigned bindings = alloc_cons(binding, 0);

    unsigned result = syntax_expand(tmpl, bindings, 0, ctx.kw_ellipsis);
    ASSERT(IS_PAIR(result));
    ASSERT(IS_PAIR(car(result)));
    ASSERT_EQ(CELL_ID(car(car(result))), 42);
    PASS();
}

TEST(expand_vector)
{
    // Vector template expands elements
    unsigned x = atom("x");
    unsigned tmpl = make_vector(1, 0);
    vector_data_ptr(tmpl)[0] = x;

    unsigned binding = alloc_cons(x, store(42));
    unsigned bindings = alloc_cons(binding, 0);

    unsigned result = syntax_expand(tmpl, bindings, 0, ctx.kw_ellipsis);
    ASSERT(IS_VECTOR(result));
    ASSERT_EQ(vector_len(result), 1);
    ASSERT_EQ(CELL_ID(vector_data_ptr(result)[0]), 42);
    PASS();
}

TEST(expand_rejects_malformed_ellipsis_match_lists)
{
    GC_GUARD;
    unsigned tmpl = read_from_string("(ellipsis-item ...)");
    gc_protect(&tmpl);
    unsigned key = alloc_cons(car(tmpl), store(1));
    gc_protect(&key);
    unsigned values = alloc_cons(store(42), store(17));
    gc_protect(&values);
    unsigned binding = alloc_cons(key, values);
    unsigned bindings = alloc_cons(binding, 0);
    gc_protect(&bindings);

    ASSERT_EQ(syntax_expand(tmpl, bindings, 0, ctx.kw_ellipsis), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "syntax-rules: invalid ellipsis bindings");
    cell_set_cdr(values, values);
    ASSERT_EQ(syntax_expand(tmpl, bindings, 0, ctx.kw_ellipsis), TOK_ERROR);
    ASSERT_STR_EQ(ctx.last_error, "syntax-rules: invalid ellipsis bindings");
    PASS();
}

TEST(expand_malformed_binding_list_ignores_bindings)
{
    unsigned x = atom("x");
    unsigned result = syntax_expand(x, store(1), 0, ctx.kw_ellipsis);

    ASSERT_EQ(result, x);
    PASS();
}

TEST(expand_malformed_binding_entry_ignores_entry)
{
    unsigned x = atom("x");
    unsigned bindings = alloc_cons(store(1), 0);
    unsigned result = syntax_expand(x, bindings, 0, ctx.kw_ellipsis);

    ASSERT_EQ(result, x);
    PASS();
}

TEST(apply_syntax_rejects_non_syntax_transformer)
{
    unsigned input = alloc_cons(atom("m"), 0);
    unsigned result = apply_syntax(store(1), input, 0, 0);

    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(apply_syntax_rejects_malformed_input)
{
    unsigned transformer = alloc_cons(store(1), 0);
    CELL_TYPE(transformer) = BT_SYNTAX;
    unsigned result = apply_syntax(transformer, store(2), 0, 0);

    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(apply_syntax_rejects_malformed_rules)
{
    unsigned ellipsis = atom("...");
    unsigned syn_data = alloc_cons(ellipsis, alloc_cons(0, store(1)));
    unsigned transformer = alloc_cons(syn_data, 0);
    CELL_TYPE(transformer) = BT_SYNTAX;
    unsigned input = alloc_cons(atom("m"), 0);

    unsigned result = apply_syntax(transformer, input, 0, 0);

    ASSERT_EQ(result, TOK_ERROR);
    PASS();
}

TEST(apply_syntax_rejects_unregistered_compiled_pattern)
{
    unsigned input = alloc_cons(atom("m"), 0);

    unsigned cpat_cell = alloc();
    CELL_TYPE(cpat_cell) = BT_COMPILED_PATTERN;
    CELL_PTR(cpat_cell) = (void *)(uintptr_t)1;

    unsigned rule = alloc_cons(cpat_cell, alloc_cons(store(1), 0));
    unsigned rules = alloc_cons(rule, 0);
    unsigned ellipsis = atom("...");
    unsigned syn_data = alloc_cons(ellipsis, alloc_cons(0, rules));
    unsigned transformer = alloc_cons(syn_data, 0);
    CELL_TYPE(transformer) = BT_SYNTAX;

    unsigned result = apply_syntax(transformer, input, 0, 0);

    ASSERT_EQ(result, TOK_ERROR);
    CELL_TYPE(cpat_cell) = BT_FREE;
    CELL_PTR(cpat_cell) = NULL;
    PASS();
}

// ============================================================================
// Main
// ============================================================================

// Evaluate the first datum of src in env with the CPS interpreter.
static unsigned eval_source(const char *src, unsigned env)
{
    GC_GUARD;
    gc_protect(&env);
    unsigned expr = read_from_string(src);
    if (expr == TOK_ERROR)
        return TOK_ERROR;
    return eval_obj(expr, env);
}

TEST(internal_define_body_expands_once)
{
    // The static expander left an internal (define (helper x) ...) for
    // handle_define, so every call of outer re-expanded helper's body and
    // its lambda binder minted a fresh gensym - an atom-table slot - per
    // call, until the table filled. Expanded once with the enclosing body,
    // repeated calls must not grow the table.
    unsigned env = default_environment();
    GC_GUARD;
    gc_protect(&env);
    ASSERT(eval_source("(define-syntax my-inc (syntax-rules () "
                       "((_ v) ((lambda (t) (+ t 1)) v))))",
                       env) != TOK_ERROR);
    ASSERT(eval_source("(define (outer n) (define (helper x) (my-inc x)) "
                       "(helper n))",
                       env) != TOK_ERROR);
    ASSERT(eval_source("(outer 1)", env) != TOK_ERROR);
    unsigned before = ctx.atom_count;
    for (int i = 0; i < 50; i++) {
        unsigned r = eval_source("(outer 41)", env);
        ASSERT(is_fixnum_value(r, 42));
    }
    ASSERT(ctx.atom_count - before < 5);
    PASS();
}

extern unsigned gensym_counter;

TEST(apply_syntax_renames_rebound_keyword_to_core_alias)
{
    // (m a b) => (if a a b), defined where if is core. Used where if is a
    // variable, the template's if becomes if's core alias: no gensym, and no
    // binding for the use site to install. Used where if is core too, it is
    // left alone.
    unsigned def_env = default_environment();
    GC_GUARD;
    gc_protect(&def_env);
    unsigned tform =
        read_from_string("(syntax-rules () ((_ a b) (if a a b)))");
    gc_protect(&tform);
    unsigned transformer = make_syntax_transformer(tform, def_env);
    gc_protect(&transformer);
    unsigned input = read_from_string("(m #f 3)");
    gc_protect(&input);

    unsigned use_env = extend_env_empty(def_env);
    gc_protect(&use_env);
    defvar(atom("if"), store(0), use_env);
    unsigned before = gensym_counter;
    unsigned bindings = store(7); // must be overwritten
    gc_protect(&bindings);
    unsigned result = apply_syntax(transformer, input, use_env, &bindings);
    ASSERT(result != TOK_ERROR && IS_PAIR(result));
    ASSERT_EQ(car(result), core_alias_cell(CF_IF));
    ASSERT_EQ(bindings, 0);
    ASSERT_EQ(gensym_counter, before);

    result = apply_syntax(transformer, input, def_env, &bindings);
    ASSERT(result != TOK_ERROR && IS_PAIR(result));
    ASSERT(IS_ATOM(car(result)) && CELL_ID(car(result)) == ctx.kw_if);
    ASSERT_EQ(bindings, 0);
    PASS();
}

TEST(freeze_core_literals_and_collect_variables_in_nested_vector_patterns)
{
    GC_GUARD;
    unsigned env = default_environment();
    gc_protect(&env);
    unsigned form = read_from_string(
        "(syntax-rules (else) ((_ #(if #(else x) y)) (list if x y)))");
    gc_protect(&form);
    macros_freezing_core_keywords = true;
    unsigned transformer = make_syntax_transformer(form, env);
    macros_freezing_core_keywords = false;
    ASSERT(transformer != TOK_ERROR);
    gc_protect(&transformer);
    unsigned input = read_from_string("(m #(7 #(else 8) 9))");
    unsigned result = apply_syntax(transformer, input, env, NULL);
    ASSERT(IS_PAIR(result));
    ASSERT(is_fixnum_value(cadr(result), 7));
    ASSERT(is_fixnum_value(caddr(result), 8));
    ASSERT(is_fixnum_value(cadr(cddr(result)), 9));
    PASS();
}

TEST(freeze_core_keywords_in_stdlib_transformers)
{
    // While the stdlib loads, a transformer's core keywords become their
    // core aliases: in the template, and as literals (in the literal list
    // and the patterns alike), which still match a plain else.
    unsigned env = default_environment();
    GC_GUARD;
    gc_protect(&env);
    unsigned tform = read_from_string(
        "(syntax-rules (else) ((_ else x) (if x 'yes 'no)) ((_ y) y))");
    gc_protect(&tform);
    macros_freezing_core_keywords = true;
    unsigned transformer = make_syntax_transformer(tform, env);
    macros_freezing_core_keywords = false;
    gc_protect(&transformer);
    unsigned literals = car(cdr(car(transformer)));
    ASSERT(IS_PAIR(literals) && car(literals) == core_alias_cell(CF_ELSE));

    unsigned input = read_from_string("(m else #t)");
    gc_protect(&input);
    unsigned result = apply_syntax(transformer, input, env, 0);
    ASSERT(result != TOK_ERROR && IS_PAIR(result));
    ASSERT_EQ(car(result), core_alias_cell(CF_IF));

    // A frozen template keeps its if even where if is now a variable.
    unsigned use_env = extend_env_empty(env);
    gc_protect(&use_env);
    defvar(atom("if"), store(0), use_env);
    result = apply_syntax(transformer, input, use_env, 0);
    ASSERT(result != TOK_ERROR && IS_PAIR(result));
    ASSERT_EQ(car(result), core_alias_cell(CF_IF));
    PASS();
}

int main(void)
{
    // Initialize interpreter infrastructure
    init_heap();
    init_keywords();

    printf("=== Macro Unit Tests ===\n");

    // Pattern matching through the production path
    RUN_TEST(strip_core_aliases_copies_nested_vectors_directly);
    RUN_TEST(match_empty_pattern);
    RUN_TEST(match_atom_binds_value);
    RUN_TEST(match_literal_exact);
    RUN_TEST(match_literal_fails);
    RUN_TEST(match_non_list_literal_spec_rejected);
    RUN_TEST(match_direct_fixnum_literal);
    RUN_TEST(match_underscore);

    // List pattern matching
    RUN_TEST(match_simple_list);
    RUN_TEST(match_nested_list);
    RUN_TEST(match_dotted_pair_tail);
    RUN_TEST(match_list_length_mismatch);

    // Ellipsis pattern matching
    RUN_TEST(match_ellipsis_zero);
    RUN_TEST(match_ellipsis_multiple);
    RUN_TEST(match_ellipsis_with_tail);

    RUN_TEST(introduced_lambda_formals_survive_collection);

    // Vector pattern matching
    RUN_TEST(match_vector_simple);
    RUN_TEST(hygienized_vector_template_preserves_neighbors_of_renamed_binder);
    RUN_TEST(vector_template_expands_fixed_prefix_and_multiple_ellipsis_groups);
    RUN_TEST(ellipsis_groups_advance_parallel_match_lists);
    RUN_TEST(match_vector_length_mismatch);

    // Template expansion
    RUN_TEST(expand_atom_passthrough);
    RUN_TEST(expand_atom_substitute);
    RUN_TEST(expand_list);
    RUN_TEST(expand_nested_list);
    RUN_TEST(expand_vector);
    RUN_TEST(expand_rejects_malformed_ellipsis_match_lists);
    RUN_TEST(expand_malformed_binding_list_ignores_bindings);
    RUN_TEST(expand_malformed_binding_entry_ignores_entry);
    RUN_TEST(apply_syntax_rejects_non_syntax_transformer);
    RUN_TEST(apply_syntax_rejects_malformed_input);
    RUN_TEST(apply_syntax_rejects_malformed_rules);
    RUN_TEST(apply_syntax_rejects_unregistered_compiled_pattern);
    RUN_TEST(internal_define_body_expands_once);
    RUN_TEST(apply_syntax_renames_rebound_keyword_to_core_alias);
    RUN_TEST(freeze_core_literals_and_collect_variables_in_nested_vector_patterns);
    RUN_TEST(freeze_core_keywords_in_stdlib_transformers);

    TEST_SUMMARY("macros");
}
