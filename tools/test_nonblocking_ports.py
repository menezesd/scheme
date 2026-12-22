#!/usr/bin/env python3
"""Check UTF-8 readiness using a blocking pipe in both execution engines."""

import os
import select
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROGRAM = """\
(write (read-char-no-hang)) (newline)
(write (char-ready?)) (newline)
(write (read-char-no-hang)) (newline)
(write (unread-char #\\A)) (newline)
(write (read-char-no-hang)) (newline)
(write (char-ready?)) (newline)
(write (= (char->integer (read-char)) #x1f600)) (newline)
"""
INVALID_PROGRAM = """\
(write (char-ready?)) (newline)
(write (guard (e (else (error-object-message e))) (read-char-no-hang))) (newline)
(write (guard (e (else (error-object-message e))) (read-char))) (newline)
"""


def start(mode, program, available):
    """Run program with these bytes in the pipe that is its input, and the pipe
    left open. They are there from the start: the program does not wait."""
    read_end, write_end = os.pipe()
    os.write(write_end, available)
    proc = subprocess.Popen([str(ROOT / "vesper"), *mode, str(program)],
                            cwd=ROOT, stdin=read_end,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    os.close(read_end)
    proc.stdin = os.fdopen(write_end, "wb")
    return proc


def read_lines(proc, name, count):
    output = b""
    deadline = time.monotonic() + 10
    while output.count(b"\n") < count:
        remaining = max(0, deadline - time.monotonic())
        ready, _, _ = select.select([proc.stdout], [], [], remaining)
        if not ready:
            raise RuntimeError(f"{name} blocked on partial UTF-8: {output!r}")
        chunk = os.read(proc.stdout.fileno(), 4096)
        if not chunk:
            raise RuntimeError(f"{name} exited early: {output!r}")
        output += chunk
    return output


def run(mode, program):
    name = "interpreter" if mode else "vm"
    # ASCII A and only half of a scalar.
    proc = start(mode, program, b"A\xf0\x9f")
    try:
        output = read_lines(proc, name, 6)
        if output != b"#\\A\n#f\n#f\n#\\A\n#\\A\n#f\n":
            raise RuntimeError(f"{name} reported partial UTF-8 ready: {output!r}")

        proc.stdin.write(b"\x98\x80")
        proc.stdin.close()
        proc.stdin = None
        output, error = proc.communicate(timeout=10)
        if proc.returncode or output != b"#t\n":
            raise RuntimeError(f"{name} failed to read the completed scalar: "
                               f"{output!r} {error!r} (exit {proc.returncode})")
        print(f"PASS: {name} handles partial UTF-8 on a blocking pipe")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.communicate()


def run_invalid(mode, program):
    name = "interpreter" if mode else "vm"
    # The second byte already proves this sequence invalid: the reader is not
    # to wait for further bytes.
    proc = start(mode, program, b"\xf0(")
    try:
        output = read_lines(proc, name, 3)
        expected = (b'#t\n"read-char-no-hang: invalid UTF-8 continuation byte"\n'
                    b'"read-char: invalid UTF-8 continuation byte"\n')
        if output != expected:
            raise RuntimeError(f"{name} mishandled invalid UTF-8: {output!r}")
        proc.stdin.close()
        proc.stdin = None
        rest, error = proc.communicate(timeout=10)
        if proc.returncode or rest:
            raise RuntimeError(f"{name} failed after invalid UTF-8: "
                               f"{rest!r} {error!r} (exit {proc.returncode})")
        print(f"PASS: {name} reports an invalid UTF-8 prefix without waiting")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.communicate()


def main():
    try:
        with tempfile.TemporaryDirectory(prefix="vesper-port-ready-") as tmp:
            program = Path(tmp) / "readiness.scm"
            program.write_text(PROGRAM, encoding="utf-8")
            invalid = Path(tmp) / "invalid.scm"
            invalid.write_text(INVALID_PROGRAM, encoding="utf-8")
            for mode in ([], ["--interpreter"]):
                run(mode, program)
                run_invalid(mode, invalid)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
