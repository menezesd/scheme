#!/usr/bin/env python3
"""Time Scheme benchmarks and check stdout on every trial.

Times are child CPU milliseconds. Startup is measured separately and
excluded from totals. Comparisons alternate the two Vesper builds.
"""
import argparse
import math
import os
import pathlib
import resource
import shutil
import statistics
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent


STATS = ("cells", "promoted", "external", "minor", "major")


def run_once(command, timeout, label, stats=None):
    context = f"{label} ({' '.join(map(str, command))})"
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        done = subprocess.run(command, stdin=subprocess.DEVNULL,
                              capture_output=True, timeout=timeout,
                              env=None if stats is None else
                              dict(os.environ, VESPER_BENCH_STATS="1"))
    except subprocess.TimeoutExpired as exc:
        detail = (exc.stderr or b"").decode(errors="replace")
        sys.exit(f"{context} timed out after {timeout:g}s\n{detail}".rstrip())
    except OSError as exc:
        sys.exit(f"{context}: {exc}")
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    seconds = (after.ru_utime - before.ru_utime
               + after.ru_stime - before.ru_stime)
    if done.returncode != 0:
        sys.exit(f"{context} exited with {done.returncode}:\n"
                 f"{done.stdout.decode(errors='replace')}"
                 f"{done.stderr.decode(errors='replace')}")
    if stats is not None:
        # An older comparison binary may not implement this report.
        for line in reversed(done.stderr.splitlines()):
            if line.startswith(b"vesper-stats "):
                values = line.split()[1:]
                if len(values) != len(STATS) or not all(v.isdigit() for v in values):
                    sys.exit(f"{context}: invalid benchmark statistics")
                stats.append(tuple(map(int, values)))
                break
    try:
        return seconds, done.stdout.decode()
    except UnicodeDecodeError as exc:
        sys.exit(f"{context}: invalid UTF-8 on stdout: {exc}")


def measure(name, commands, runs, timeout, stats=None):
    """Alternate builds and validate each result before selecting any time."""
    samples = [[] for command in commands]
    expected = None
    for trial in range(1, runs + 1):
        for index, command in enumerate(commands):
            build = "against" if index else "vesper"
            label = f"{name}: {build} trial {trial}"
            seconds, output = run_once(command, timeout, label,
                                       None if stats is None else stats[index])
            if expected is None:
                expected = output
            elif output != expected:
                sys.exit(f"{label}: output differs from vesper trial 1")
            samples[index].append(seconds)
    return samples, expected


def spread(samples):
    return f" [{min(samples) * 1000:7.1f}, {max(samples) * 1000:7.1f}]"


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--vesper", default=HERE.parent / "vesper")
    parser.add_argument("--interpreter", action="store_true",
                        help="use vesper's CPS interpreter")
    parser.add_argument("--mit", action="store_true",
                        help="time and check one MIT Scheme run per benchmark")
    parser.add_argument("--timeout", type=float, default=120, metavar="SECONDS",
                        help="wall time limit per invocation (default 120)")
    parser.add_argument("--median", action="store_true",
                        help="use median CPU time instead of minimum")
    parser.add_argument("--stats", action="store_true",
                        help="show median nursery allocation and GC counters")
    parser.add_argument("--spread", action="store_true",
                        help="show [min, max] CPU milliseconds per build")
    parser.add_argument("-n", "--runs", type=int, default=3)
    parser.add_argument("--against", metavar="PATH")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be finite and positive")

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
    total, ratios = 0, []
    select = statistics.median if args.median else min
    heading = "median ms" if args.median else "ms"
    width = max(8, len(heading))
    interval = " [    min,     max]" if args.spread else ""
    header = f"{'':10} {heading:>{width}}{interval}"
    if before:
        header += f" {'before':>8}{interval} {'speedup':>8}"
    if mit:
        header += f" {'MIT':>8}"
    if args.stats:
        counter_width = 18 if before else 10
        header += " " + " ".join(f"{key:>{counter_width}}" for key in STATS)
        if before:
            header += "  (current/before)"
    print(header)
    binaries = [args.vesper] + ([before] if before else [])
    for program in [None] + programs:
        name = program.stem if program else "startup"
        commands = [[binary, *flags, program or "/dev/null"] for binary in binaries]
        stats = [[] for _ in commands] if args.stats else None
        samples, output = measure(name, commands, args.runs, args.timeout, stats)
        seconds = select(samples[0])
        line = f"{name:10} {seconds * 1000:{width}.1f}"
        if args.spread:
            line += spread(samples[0])
        if before:
            old_seconds = select(samples[1])
            line += f" {old_seconds * 1000:8.1f}"
            if args.spread:
                line += spread(samples[1])
            if seconds > 0 and old_seconds > 0:
                ratio = old_seconds / seconds
                line += f" {ratio:7.2f}x"
                if program:
                    ratios.append(ratio)
            else:
                line += f" {'n/a':>8}"
        if mit:
            command = [mit, "--quiet", "--no-init-file"]
            command += (["--load", program] if program else []) + ["--eval", "(exit)"]
            mit_seconds, mit_output = run_once(command, args.timeout,
                                               f"{name}: MIT trial 1")
            if mit_output.split() != output.split():
                sys.exit(f"{name}: MIT trial 1: output differs from vesper trial 1")
            line += f" {mit_seconds * 1000:8.1f}"
        if stats is not None:
            if len(stats[0]) != args.runs:
                sys.exit(f"{name}: missing statistics from --vesper")
            if before and stats[1] and len(stats[1]) != args.runs:
                sys.exit(f"{name}: incomplete statistics from --against")
            for i in range(len(STATS)):
                values = [str(statistics.median_low(row[i] for row in build))
                          if build else "n/a" for build in stats]
                line += f" {'/'.join(values):>{counter_width}}"
        print(line, flush=True)
        total += seconds if program else 0
    print(f"{'total':10} {total * 1000:{width}.1f}")
    if ratios:
        mean = math.exp(sum(map(math.log, ratios)) / len(ratios))
        print(f"geometric mean speedup {mean:.2f}x")
    return 0


if __name__ == "__main__":
    sys.exit(main())
