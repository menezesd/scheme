"""Run from the repository root with python3 -m unittest bench.test_run."""
import contextlib
import io
import sys
import unittest
from unittest import mock

if __package__:
    from . import run
else:
    import run


class RunnerTests(unittest.TestCase):
    def invoke(self, results, *args):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["run.py", *args, "fib"]), \
                mock.patch.object(run.shutil, "which", return_value="mit"), \
                mock.patch.object(run, "run_once", side_effect=results) as once, \
                contextlib.redirect_stdout(output):
            self.assertEqual(run.main(), 0)
        return output.getvalue(), once.call_args_list

    def test_stats_use_stderr_and_preserve_output(self):
        stats = []
        script = ("import os, sys; print(os.environ['VESPER_BENCH_STATS']); "
                  "print('vesper-stats 42 8 3 1 0', file=sys.stderr)")
        _, output = run.run_once([sys.executable, "-c", script], 5, "stats", stats)
        self.assertEqual(output, "1\n")
        self.assertEqual(stats, [(42, 8, 3, 1, 0)])

    def test_missing_stats(self):
        with self.assertRaisesRegex(SystemExit, "missing statistics"):
            self.invoke([(1, "")], "-n", "1", "--stats")

    def test_slower_trial_must_match(self):
        with self.assertRaisesRegex(SystemExit, "fib: vesper trial 2: output differs"):
            self.invoke([(1, "")] * 2 + [(1, "42"), (2, "43")], "-n", "2")

    def test_against_checks_every_trial_including_whitespace(self):
        results = [(1, "")] * 4 + [(1, "42")] * 3 + [(2, "42 ")]
        with self.assertRaisesRegex(SystemExit, "fib: against trial 2: output differs"):
            self.invoke(results, "-n", "2", "--against", "old")

    def test_startup_is_checked(self):
        with self.assertRaisesRegex(SystemExit, "startup: vesper trial 2"):
            self.invoke([(1, ""), (2, "noise")])

    def test_mit_once_and_whitespace(self):
        results = [(1, "")] * 3 + [(1, "1 2")] * 2 + [(2, " 1\n2 ")]
        _, calls = self.invoke(results, "-n", "2", "--mit", "--timeout", "4")
        self.assertEqual(len(calls), 6)
        self.assertTrue(all(call.args[1] == 4 for call in calls))
        with self.assertRaisesRegex(SystemExit, "fib: MIT trial 1: output differs"):
            self.invoke(results[:-1] + [(2, "3")], "-n", "2", "--mit")

    def test_minimum_and_median_with_interleaving(self):
        results = [(1, ""), (9, "")] * 2 + [
            (.001, "x"), (.004, "x"), (.005, "x"), (.008, "x")]
        args = ("--vesper", "new", "--against", "old", "--interpreter", "-n", "2")
        default, calls = self.invoke(results, *args)
        self.assertEqual([call.args[0][:2] for call in calls],
                         [["new", "--interpreter"], ["old", "--interpreter"]] * 4)
        self.assertIn("fib 1.0 4.0 4.00x", " ".join(default.split()))
        median, _ = self.invoke(results, *args, "--median", "--spread")
        self.assertIn("fib 3.0 [ 1.0, 5.0] 6.0 [ 4.0, 8.0] 2.00x",
                      " ".join(median.split()))
        self.assertIn("total 3.0 geometric mean speedup 2.00x",
                      " ".join(median.split()))

    def test_zero_cpu_time(self):
        output, _ = self.invoke([(0, ""), (1, ""), (1, ""), (0, "")],
                                "-n", "1", "--against", "old")
        self.assertEqual(output.count("n/a"), 2)
        self.assertNotIn("geometric mean", output)

    def test_invalid_arguments(self):
        for flag, value in [("-n", "0"), ("--runs", "-1"), ("--timeout", "0"),
                            ("--timeout", "nan"), ("--timeout", "inf")]:
            with self.subTest(value=value), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as error:
                    self.invoke([], flag, value)
                self.assertEqual(error.exception.code, 2)

    def test_process_errors(self):
        python = [sys.executable, "-c"]
        cases = [
            ([run.HERE / "nonexistent-binary"], 2, "No such file"),
            (python + ["import time; time.sleep(10)"], .05, "timed out"),
            (python + ["import sys; sys.stderr.buffer.write(b'bad\\xff'); sys.exit(7)"],
             5, "exited with 7:\nbad"),
            (python + ["import sys; sys.stdout.buffer.write(b'\\xff')"],
             5, "invalid UTF-8"),
        ]
        for command, timeout, message in cases:
            with self.subTest(message=message), self.assertRaises(SystemExit) as error:
                run.run_once(command, timeout, "fib: vesper trial 2")
            self.assertIn("fib: vesper trial 2", str(error.exception))
            self.assertIn(message, str(error.exception))


if __name__ == "__main__":
    unittest.main()
