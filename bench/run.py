#!/usr/bin/env python3
"""Time the programs in bench/ and check that they print what MIT Scheme does.

    bench/run.py [--vesper PATH] [--against PATH] [--mit] [-n RUNS] [NAME ...]

Each program runs RUNS times and the run that took the least processor time
counts (what else the machine is doing affects that less than elapsed time);
what a script that does nothing takes is listed as "startup" and is not
subtracted.
--against names another vesper binary (a build of an earlier commit, say) and
adds a column with the speedup over it; the two take turns, so that a change
in the machine's speed affects both alike. --mit also times one run of each under
mit-scheme's interpreter and reports any program whose output differs.
"""
import argparse
import math
import pathlib
import resource
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent


def run_once(command):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    done = subprocess.run(command, stdin=subprocess.DEVNULL,
                          capture_output=True)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    seconds = (after.ru_utime - before.ru_utime
               + after.ru_stime - before.ru_stime)
    if done.returncode != 0:
        sys.exit(f"{' '.join(map(str, command))} exited with "
                 f"{done.returncode}:\n{done.stdout.decode()}"
                 f"{done.stderr.decode()}")
    return seconds, done.stdout.decode()


def best_of(runs, *commands):
    """The fastest time and the output of each command, run by turns."""
    results = [[run_once(command) for command in commands]
               for _ in range(runs)]
    return [min(column) for column in zip(*results)]


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--vesper", default=HERE.parent / "vesper")
    parser.add_argument("--interpreter", action="store_true",
                        help="use vesper's CPS interpreter")
    parser.add_argument("--mit", action="store_true")
    parser.add_argument("-n", "--runs", type=int, default=3)
    parser.add_argument("--against", metavar="PATH")
    args = parser.parse_args()

    programs = sorted(HERE.glob("*.scm"))
    if args.names:
        known = {p.stem: p for p in programs}
        unknown = [n for n in args.names if n not in known]
        if unknown:
            sys.exit(f"no such benchmark: {', '.join(unknown)}")
        programs = [known[n] for n in args.names]
    mit = shutil.which("mit-scheme") if args.mit else None
    if args.mit and not mit:
        sys.exit("mit-scheme not found")
    flags = ["--interpreter"] if args.interpreter else []
    before = args.against
    total, ratios, wrong = 0, [], []
    print(f"{'':10} {'ms':>8}" + (f" {'before':>8} {'speedup':>8}" if before else "")
          + (f" {'MIT':>8}" if mit else ""))
    for program in [None] + programs:
        name = program.stem if program else "startup"
        binaries = [args.vesper] + ([before] if before else [])
        (seconds, output), *other = best_of(
            args.runs,
            *([binary, *flags, program or "/dev/null"] for binary in binaries))
        line = f"{name:10} {seconds * 1000:8.1f}"
        if before:
            (old_seconds, old_output), = other
            line += f" {old_seconds * 1000:8.1f} {old_seconds / seconds:7.2f}x"
            if program:
                ratios.append(old_seconds / seconds)
                if old_output != output:
                    line += "  output changed"
                    wrong.append(name)
        if mit:
            command = [mit, "--quiet", "--no-init-file"]
            command += (["--load", program] if program else []) + ["--eval", "(exit)"]
            mit_seconds, mit_output = run_once(command)
            line += f" {mit_seconds * 1000:8.1f}"
            if program and mit_output.split() != output.split():
                line += "  output differs"
                wrong.append(name)
        print(line, flush=True)
        total += seconds if program else 0
    print(f"{'total':10} {total * 1000:8.1f}")
    if ratios:
        mean = math.exp(sum(map(math.log, ratios)) / len(ratios))
        print(f"geometric mean speedup {mean:.2f}x")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
