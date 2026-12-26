"""Checks that the differential runner cannot hide semantic differences."""

import contextlib
import io
import subprocess
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import fuzz_differential as fuzzer
import run_mit_differential as runner


class DifferentialComparisonTests(unittest.TestCase):
    def agrees(self, left, right):
        return runner.equivalent(runner.normalize(left), runner.normalize(right))

    def test_literal_case_is_significant(self):
        for left, right in [('"A"', '"a"'), (r'#\A', r'#\a'),
                            ('|A|', '|a|'), ('fooA', 'fooa')]:
            with self.subTest(left=left, right=right):
                self.assertFalse(self.agrees(left, right))

    def test_numeric_looking_literals_are_exact(self):
        for left, right in [('"1."', '"1.0"'), ('foo1.', 'foo1.0'),
                            ('"1.0"', '"1.0000000000001"'),
                            ('|1.0|', '|1.0000000000001|')]:
            with self.subTest(left=left, right=right):
                self.assertFalse(self.agrees(left, right))

    def test_number_spelling_and_roundoff_are_tolerated(self):
        self.assertTrue(self.agrees('(.5 1. 1.E+07 +2i)', '(0.5 1.0 1.0e7 0+2i)'))
        self.assertTrue(self.agrees('(1.0 "A")', '(1.0000000000001 "A")'))
        self.assertFalse(self.agrees('(1.0 "A")', '(1.0000000000001 "a")'))
        self.assertFalse(self.agrees('1.0e400', '1.0e308'))

    def test_escaped_literals_and_quote_characters_remain_data(self):
        value = r'(#\" "a\"1." |x\|1.| #\) 1.)'
        self.assertEqual(runner.normalize(value),
                         r'(#\" "a\"1." |x\|1.| #\) 1.0)')

    def test_signed_zero_is_significant(self):
        self.assertFalse(self.agrees('0.0', '-0.0'))
        self.assertFalse(self.agrees('1.0+0.0i', '1.-0.i'))
        self.assertTrue(self.agrees('1.0-0.0i', '1.-0.i'))

    def test_failed_process_cannot_pass_after_printing_expected_output(self):
        child = subprocess.CompletedProcess([], 1, stdout='7\n', stderr='failed')
        output = io.StringIO()
        with patch.object(runner, 'PROBES', ['7']), \
             patch.object(runner.shutil, 'which', return_value='mit-scheme'), \
             patch.object(runner.os.path, 'exists', return_value=True), \
             patch.object(runner.subprocess, 'run', return_value=child), \
             contextlib.redirect_stdout(output):
            self.assertEqual(runner.main(), 1)
        self.assertIn('FAIL: vm: exited with status 1', output.getvalue())

    def test_timeout_is_a_failure(self):
        with patch.object(runner.subprocess, 'run',
                          side_effect=subprocess.TimeoutExpired('scheme', 1)):
            with self.assertRaisesRegex(RuntimeError, 'timed out'):
                runner.run_scheme(lambda path: ['scheme', path], '7', timeout=1)

    def test_fuzzer_rejects_invalid_workloads(self):
        for option, value in [("--batch", "-1"), ("--count", "0"),
                              ("--jobs", "0"), ("--start", "-1"),
                              ("--timeout", "nan"), ("--timeout", "inf"),
                              ("--depth", "-1"), ("--max-failures", "0")]:
            with self.subTest(option=option, value=value):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as error:
                        fuzzer.main([option, value])
                self.assertEqual(error.exception.code, 2)

    def test_fuzzer_keeps_incomplete_batch_when_replay_succeeds(self):
        args = SimpleNamespace(mit=False, stderr=False, timeout=1,
                               depth=1, avoid=frozenset())
        partial = fuzzer.Result("@@7\n42\n", "", 0, False, 0.1)
        with patch.object(fuzzer, "run_all", return_value={"vm": partial, "cps": partial}), \
             patch.object(fuzzer, "check_program", return_value=(None, {})):
            failures = fuzzer.run_batch("1", [7], args, ".")
        self.assertEqual(len(failures), 1)
        index, forms, why = failures[0]
        self.assertEqual(index, 7)
        self.assertEqual(forms[-1], ["%begin", "8"])
        self.assertEqual(why[0], "abort")

    def test_fuzzer_preserves_exactness_and_signed_zero(self):
        for left, right in [('1', '1.'), ('0.0', '-0.'),
                            ('1e-305', '0.'), ('+2i', '0.+2i'),
                            ('-0.+2i', '0.+2i')]:
            with self.subTest(left=left, right=right):
                self.assertFalse(self.agrees(left, right))
                self.assertFalse(fuzzer.mit_equivalent(left, right))
        self.assertTrue(fuzzer.mit_equivalent('1e-8', '.00000001'))
        self.assertTrue(fuzzer.mit_equivalent('1.0+0.5i', '1.+.5i'))

    def test_fuzzer_normalizes_only_printed_objects(self):
        self.assertTrue(fuzzer.mit_equivalent('(#[eof])', '(#!eof)'))
        self.assertFalse(fuzzer.mit_equivalent('"#[eof]"', '"#!eof"'))
        self.assertFalse(fuzzer.mit_equivalent('|#[eof]|', '|#!eof|'))
        a = '#[compiled-procedure 1 ("car") car]'
        b = '#[compiled-procedure 1 ("list" #x10) #xbc]'
        self.assertTrue(fuzzer.mit_equivalent(a, b))
        self.assertFalse(fuzzer.mit_equivalent(f'|{a}|', f'|{b}|'))

    def test_parallel_let_avoids_reused_binders(self):
        # A nested initializer in seed 420130, program 475, aged the first
        # k out of the recent names before the second binder was chosen.
        rng = SimpleNamespace(randint=lambda *_: 2, choice=lambda _: fuzzer.INT)
        gen = fuzzer.Gen(rng, "p475-", mit=True)
        with patch.object(gen, "fresh", side_effect=["k", "k", "v"]), \
             patch.object(gen, "gen", return_value="0"):
            form = gen.let_form({}, 0, fuzzer.INT)
        self.assertEqual(form[1], [["k", "0"], ["v", "0"]])

    def test_fuzzer_checks_mit_status_even_with_identical_output(self):
        good = fuzzer.Result("42", "", 0, False, 0.1)
        bad = fuzzer.Result("42", "", 1, False, 0.1)
        why = fuzzer.compare({"vm": good, "cps": good, "mit": bad}, True, False)
        self.assertEqual(why[0], "mit")

    def test_fuzzer_reducer_tracks_mit_disagreement(self):
        result = lambda out: SimpleNamespace(out=out)
        engines = {'vm': result('1.0\n<error>\n'),
                   'cps': result('1.0\n<error>\n'),
                   'mit': result('1.\n"caught"\n')}
        self.assertEqual(fuzzer.signature(engines, mit=True), ('error', 'value'))
        engines['mit'] = result('1.\n<error>\n')
        self.assertIsNone(fuzzer.signature(engines, mit=True))

    def test_fuzzer_sequences_error_before_callcc_escape(self):
        # Seed 420040, program 192 reduced to (+ (expt 0 -4) (k 9)).
        gen = fuzzer.Gen(None, "p192-", mit=True)
        with patch.object(gen, "fresh", return_value="k"), \
             patch.object(gen, "chance", return_value=False), \
             patch.object(gen, "g_int", side_effect=[["expt", "0", "-4"], "9", "1"]), \
             patch.object(gen, "g_bool", return_value="#t"):
            expr = gen.callcc_escape({}, 0)
        forms = [["%p", ["lambda", [], expr]]]
        with tempfile.TemporaryDirectory() as workdir:
            results = fuzzer.run_all(fuzzer.MIT_PRELUDE + fuzzer.program_source(forms),
                                     bool(fuzzer.MIT), 10, workdir)
        for engine, result in results.items():
            with self.subTest(engine=engine):
                self.assertEqual(result.status(), "ok", result.err)
                self.assertEqual(result.out.strip(), "<error>")

    def test_fuzzer_failed_initializers_keep_global_types(self):
        predicates = {fuzzer.INT: 'exact-integer?', fuzzer.RAT: 'rational?',
                      fuzzer.REAL: 'inexact?', fuzzer.BOOL: 'boolean?',
                      fuzzer.CHAR: 'char?', fuzzer.STR: 'string?',
                      fuzzer.ILIST: 'list?', fuzzer.VEC: 'vector?'}
        expressions = [
            f"(write ({predicate} (%v (lambda () (error \"bad initializer\")) {fuzzer.GLOBAL_FALLBACK[kind]}))) (newline)"
            for kind, predicate in predicates.items()
        ]
        with tempfile.NamedTemporaryFile(mode='w', suffix='.scm') as source:
            source.write(fuzzer.PRELUDE + '\n'.join(expressions))
            source.flush()
            for engine in ([], ['--interpreter']):
                with self.subTest(engine=engine):
                    result = subprocess.run([fuzzer.VESPER, *engine, source.name],
                                            text=True, capture_output=True, check=True)
                    self.assertEqual(result.stdout.count('define: <error '), len(predicates))
                    self.assertEqual(result.stdout.count('\n#t\n'), len(predicates))


if __name__ == '__main__':
    unittest.main()
