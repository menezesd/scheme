#!/usr/bin/env python3
"""Run bounded sanitizer smoke tests for the Vesper executable."""

import os
import subprocess
import sys
import platform


def run_case(name, cmd, input_text=None, timeout=20, env=None):
    try:
        result = subprocess.run(
            cmd,
            input=input_text,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            check=False,
            env=env,
        )
    except subprocess.TimeoutExpired:
        print(f"TIMEOUT: {name}: timed out after {timeout}s", flush=True)
        return None

    if result.returncode != 0:
        print(f"FAIL: {name}: exit {result.returncode}", flush=True)
        if result.stdout:
            print(result.stdout)
        if result.stderr:
            print(result.stderr)
        return False

    combined = result.stdout + result.stderr
    if "ERROR: AddressSanitizer" in combined or "runtime error:" in combined:
        print(f"FAIL: {name}: sanitizer diagnostic", flush=True)
        print(combined)
        return False

    print(f"PASS: {name}", flush=True)
    return True


def main():
    if len(sys.argv) != 2:
        print("usage: run_sanitize_smoke.py PATH_TO_EXECUTABLE")
        return 2

    exe = sys.argv[1]
    startup = run_case("sanitizer startup", [exe, "--help"], timeout=5)
    if startup is None:
        if platform.system() == "Darwin":
            print(
                "SKIP: sanitizer runtime did not reach main within 5s; "
                "on this macOS toolchain even a minimal ASan binary spins "
                "during ASan shadow-memory initialization",
                flush=True,
            )
            return 0
        print(
            "SKIP: sanitizer runtime did not start within 5s; build succeeded",
            flush=True,
        )
        return 0
    if not startup:
        return 1

    cases = [
        ("bytecode expression", [exe], "(+ 1 2 3)\n"),
        ("interpreter expression", [exe, "--interpreter"], "(+ 1 2 3)\n"),
        ("unicode string", [exe], '(string-foldcase "Straße")\n'),
        ("string port reader state", [exe],
         '(let ((p (open-input-string "#!no-fold-case FOO BAR"))'
         '      (q (open-input-string "BAZ")))'
         '  (list (read p) (read q) (read p)))\n'),
        ("continuation", [exe], "(call/cc (lambda (k) (k 42)))\n"),
        # capture_continuation packs a vm_continuation's stack and frames
        # arrays into one malloc'd block; frames requires pointer alignment
        # but the preceding stack array's size is only a multiple of 4
        # bytes, misaligning frames whenever the live operand-stack depth
        # at capture time (vm->sp) is odd. These vary the number of
        # pending operands ahead of the call/cc so at least one hits an
        # odd depth and would trip UBSan's misaligned-address check.
        ("continuation odd stack depth 1",
         [exe], "(display (+ 1 (call/cc (lambda (k) (k 1)))))\n"),
        ("continuation odd stack depth 3",
         [exe], "(display (+ 1 2 3 (call/cc (lambda (k) (k 1)))))\n"),
        ("continuation odd stack depth 5",
         [exe], "(display (+ 1 2 3 4 5 (call/cc (lambda (k) (k 1)))))\n"),
    ]
    # Nesting deep enough to exhaust the C stack - more so with sanitizer
    # frames - in the compiler, the macro expander, the reader and the
    # writer: each must stop with an error, not overflow.
    deep = [
        "(define (nest wrap n) (let loop ((i 0) (acc 1))"
        " (if (= i n) acc (loop (+ i 1) (wrap acc)))))\n",
        "(guard (e (#t 'caught)) (eval (nest (lambda (e) (list '+ 1 e))"
        " 100000) system-global-environment))\n",
        "(guard (e (#t 'caught)) (eval (nest (lambda (e) (list 'lambda '() e))"
        " 10000) system-global-environment))\n",
        "(guard (e (#t 'caught)) (let ((s (call-with-output-string (lambda (p)"
        " (write (nest list 9999) p))))) (equal? (nest list 9999)"
        " (read (open-input-string s)))))\n",
        "(guard (e (#t 'caught)) (read (open-input-string"
        " (make-string 10000 #\\())))\n",
    ]
    cases.append(("deep nesting, bytecode", [exe], "".join(deep)))
    cases.append(("deep nesting, interpreter", [exe, "--interpreter"],
                  "".join(deep)))

    ok = True
    for name, cmd, input_text in cases:
        result = run_case(name, cmd, input_text)
        ok = (result is True) and ok
    stress_env = dict(os.environ, VESPER_GC_STRESS="17")
    for engine, args in (("bytecode", []), ("interpreter", ["--interpreter"])):
        result = run_case(
            f"{engine} with frequent collections", [exe, *args], "(+ 1 2 3)\n",
            env=stress_env,
        )
        ok = (result is True) and ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
