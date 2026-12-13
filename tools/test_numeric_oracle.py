#!/usr/bin/env python3
"""Check numeric results and finite character-set sizes against Python.

The seed is fixed so failures are reproducible. Both execution engines run
the same program, and Python supplies the expected values independently.
"""

import fractions
import math
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VESPER = ROOT / "vesper"


def trunc_div(a, b):
    quotient = abs(a) // abs(b)
    return -quotient if (a < 0) != (b < 0) else quotient


def float_bits(value):
    return struct.pack(">d", value)


def ratio_float(value):
    try:
        return float(value)
    except OverflowError:
        return -math.inf if value < 0 else math.inf


def integer_cases(rng):
    cases = []
    for _ in range(256):
        a = rng.getrandbits(rng.randrange(1, 550)) * rng.choice((-1, 1))
        b = (rng.getrandbits(rng.randrange(1, 550)) + 1) * rng.choice((-1, 1))
        shift = rng.randrange(-600, 601)
        q = trunc_div(a, b)
        for op, x, y, expected in (
            ("quotient", a, b, q),
            ("remainder", a, b, a - q * b),
            ("modulo", a, b, a % b),
            ("bitwise-and", a, b, a & b),
            ("bitwise-ior", a, b, a | b),
            ("bitwise-xor", a, b, a ^ b),
            ("arithmetic-shift", a, shift,
             a << shift if shift >= 0 else a >> -shift),
        ):
            cases.append((f"({op} {x} {y})", expected))
        cases.append((f"(integer-length {a})",
                      (a if a >= 0 else ~a).bit_length()))

        ratio = fractions.Fraction(a, abs(b))
        for op, expected in (("floor", math.floor(ratio)),
                             ("ceiling", math.ceil(ratio)),
                             ("truncate", math.trunc(ratio)),
                             ("round", round(ratio))):
            cases.append((f"({op} {ratio})", expected))
    maximum = (1 << 63) - 1
    for numerator, denominator in (
        (-(1 << 63), 3), (-(1 << 63), maximum),
        ((1 << 62) - 1, maximum), (1 << 62, maximum),
        (-(1 << 62) + 1, maximum), (-(1 << 62), maximum),
        (1, 2), (3, 2), (-3, 2), (-5, 2),
    ):
        ratio = fractions.Fraction(numerator, denominator)
        for op, expected in (("floor", math.floor(ratio)),
                             ("ceiling", math.ceil(ratio)),
                             ("truncate", math.trunc(ratio)),
                             ("round", round(ratio))):
            cases.append((f"({op} {ratio})", expected))
    return cases


def iota_cases():
    """Compare exact sequences, including bignum starts and steps, with Python."""
    rng = random.Random(389247)
    cases = []
    for _ in range(300):
        count = rng.randrange(65)
        start = rng.getrandbits(rng.randrange(1, 600)) * rng.choice((-1, 1))
        step = rng.getrandbits(rng.randrange(1, 600)) * rng.choice((-1, 0, 1))
        expected = sum(start + i * step for i in range(count))
        cases.append((f"(apply + (iota {count} {start} {step}))", expected))
    return cases


def character_set_cases():
    """Model scalar-range set operations using Python's integer sets."""
    rng = random.Random(812603)
    cases = []
    for _ in range(128):
        base = rng.choice((0, 256, 0xD7E0, 0xE000, 0x10FFE0))

        def make_set():
            ranges = []
            values = set()
            for _ in range(rng.randrange(7)):
                first, last = sorted((rng.randrange(33), rng.randrange(33)))
                first += base
                last += base
                ranges.append(f"(cons {first} {last})")
                values.update(range(first, last))
            return "(char-set " + " ".join(ranges) + ")", values

        left, a = make_set()
        right, b = make_set()
        for name, result in (("char-set-union", a | b),
                             ("char-set-intersection", a & b),
                             ("char-set-difference", a - b),
                             ("char-set-xor", a ^ b)):
            cases.append((f"(char-set-size ({name} {left} {right}))", len(result)))
        cases.append((f"(if (char-set<= {left} {right}) 1 0)", int(a <= b)))
        cases.append((f"(if (char-set=? {left} {right}) 1 0)", int(a == b)))
    return cases


def gcd_cases(rng):
    """Reduced rationals exercise the bignum gcd (Lehmer steps)."""
    pairs = []
    for _ in range(300):
        common = rng.getrandbits(rng.randrange(1, 900)) + 1
        a = (rng.getrandbits(rng.randrange(1, 900)) + 1) * common
        b = (rng.getrandbits(rng.randrange(1, 900)) + 1) * common
        pairs.append((a, b))
    fib = [1, 1]
    while len(fib) < 1500:
        fib.append(fib[-1] + fib[-2])
    pairs.extend((fib[i + 1], fib[i]) for i in range(60, 1400, 37))
    pairs.extend((fib[i] * fib[j], fib[i] * fib[j + 1])
                 for i, j in ((300, 500), (700, 701), (1000, 1200)))
    big = (1 << 2000) - 1
    pairs.extend((((1 << 1500), (1 << 900) * 3), (big, big), (big, big // 3),
                 (big * 7, big), (3 * (1 << 64), 5 * (1 << 64)),
                 ((1 << 64) + 1, (1 << 64) - 1), ((1 << 96), (1 << 32) * 6)))
    cases = []
    for a, b in pairs:
        g = math.gcd(a, b)
        cases.append((f"(gcd {a} {-b})", g))
        cases.append((f"(lcm {a} {-b})", a * b // g))
        cases.append((f"(numerator (/ {a} {-b}))", -(a // g)))
        cases.append((f"(denominator (/ {a} {b}))", b // g))
    return cases


def float_cases(rng):
    ratios = []
    for _ in range(256):
        num_bits = rng.randrange(1, 1500)
        den_bits = rng.randrange(1, 1500)
        numerator = rng.getrandbits(num_bits) | (1 << (num_bits - 1))
        denominator = rng.getrandbits(den_bits) | (1 << (den_bits - 1))
        ratios.append(fractions.Fraction(numerator * rng.choice((-1, 1)),
                                         denominator))
    # Exercise ties and the transition between zero, subnormals, normals,
    # and infinity, as well as the ordinary rounding boundary near one.
    for exponent in (-1075, -1074, -1023, -1022, -1, 0, 1, 1023, 1024):
        scale = (fractions.Fraction(1 << exponent) if exponent >= 0
                 else fractions.Fraction(1, 1 << -exponent))
        for delta in (-3, -2, -1, 0, 1, 2, 3):
            magnitude = fractions.Fraction((1 << 53) + delta, 1 << 53) * scale
            ratios.extend((magnitude, -magnitude))
    ratios.extend(exact_rounding_cases())
    return [(f"(exact->inexact {ratio})", ratio_float(ratio))
            for ratio in ratios]


def float_text_cases(rng):
    """Check reader and writer against independently generated binary64 values."""
    values = [0.0, -0.0, 5e-324, -5e-324,
              sys.float_info.min, -sys.float_info.min,
              sys.float_info.max, -sys.float_info.max,
              1e15, -1e15, math.nextafter(1e15, math.inf)]
    while len(values) < 2059:
        value = struct.unpack(">d", rng.getrandbits(64).to_bytes(8, "big"))[0]
        if math.isfinite(value):
            values.append(value)
    return [(repr(value), value) for value in values]


def exact_rounding_cases():
    """Exact ties and neighbours at the boundaries where rounding changes.

    The overflow midpoint DBL_MAX + ulp/2 = 2**1024 - 2**970 is the tie that
    rounds to even, i.e. to infinity; just below it must stay DBL_MAX. Ties
    between adjacent doubles elsewhere (normal, subnormal, and the
    smallest-normal seam) are included, each with tiny offsets either side.
    """
    cases = []
    dbl_max = (1 << 1024) - (1 << 971)
    midpoint = (1 << 1024) - (1 << 970)
    # Offsets are proper fractions so non-integer ratios hit the same edge.
    offsets = [fractions.Fraction(n, d) for n, d in
               ((0, 1), (1, 1), (1, 2), (1, 3), (1, 1 << 100), (1, 7 << 60))]
    ties = [midpoint, dbl_max]
    for exponent in (-1074, -1073, -1023, -1022, -1021, -53, 0, 52, 53, 1022):
        # Spacing of doubles near 2**exponent (or the subnormal spacing).
        ulp = fractions.Fraction(2) ** max(exponent - 52, -1074)
        base = fractions.Fraction(2) ** exponent
        ties.extend((base + ulp / 2, base + ulp * fractions.Fraction(3, 2),
                     base - ulp / 4))
    ties.append(fractions.Fraction(2) ** -1022 - fractions.Fraction(2) ** -1075)
    for tie in ties:
        for offset in offsets:
            for sign in (1, -1):
                cases.append(sign * (tie + offset))
                cases.append(sign * (tie - offset))
    return cases


def radix_integer(value, radix):
    digits = "0123456789abcdefghijklmnopqrstuvwxyz"
    if value < 0:
        return "-" + radix_integer(-value, radix)
    if value == 0:
        return "0"
    result = ""
    while value:
        value, digit = divmod(value, radix)
        result = digits[digit] + result
    return result


def radix_fraction(value, radix):
    numerator = radix_integer(value.numerator, radix)
    if value.denominator == 1:
        return numerator
    return numerator + "/" + radix_integer(value.denominator, radix)


def complex_radix_cases(rng):
    cases = []
    for radix in range(2, 37):
        for i in range(12):
            real = fractions.Fraction(
                rng.getrandbits(rng.randrange(1, 300)) * rng.choice((-1, 1)),
                rng.getrandbits(rng.randrange(1, 120)) + 1)
            imag = fractions.Fraction(
                rng.getrandbits(rng.randrange(1, 300)) * rng.choice((-1, 1)),
                rng.getrandbits(rng.randrange(1, 120)) + 1)
            if i % 4 == 0:
                real = fractions.Fraction(0)
            if i % 3 == 0:
                imag = fractions.Fraction(rng.choice((-18, -1, 1, 18)))
            if not imag:
                imag = fractions.Fraction(1)
            # In bases where i is a digit, an explicit real component makes
            # the imaginary suffix distinguishable from an integer digit.
            real_text = radix_fraction(real, radix) if real or radix >= 19 else ""
            imag_text = radix_fraction(imag, radix)
            if not imag_text.startswith("-"):
                imag_text = "+" + imag_text
            text = real_text + imag_text + "i"
            value = f"(make-rectangular {real} {imag})"
            expression = (
                f'(let* ((z {value}) (parsed (string->number "{text}" {radix})) '
                f'(roundtrip (string->number (number->string z {radix}) {radix}))) '
                f'(if (and parsed roundtrip (= parsed z) (= roundtrip z)) 1 0))')
            cases.append((expression, 1))
    return cases


def inexact_complex_cases(rng):
    edges = ("0.0", "-0.0", "1.0", "-1.0", "5e-324", "-5e-324",
             "1.7976931348623157e308", "-1.7976931348623157e308",
             "+inf.0", "-inf.0")

    def finite_value():
        while True:
            value = struct.unpack(">d", rng.getrandbits(64).to_bytes(8, "big"))[0]
            if math.isfinite(value):
                return repr(value)

    cases = []
    for i in range(192):
        real = rng.choice(edges) if i % 3 == 0 else finite_value()
        imag = rng.choice(edges) if i % 4 == 0 else finite_value()
        expression = (
            f"(let* ((z (make-rectangular {real} {imag})) "
            f"(parsed (string->number (number->string z)))) "
            f"(if (and parsed (eqv? parsed z)) 1 0))")
        cases.append((expression, 1))
    return cases


def rational_sqrt_cases():
    """Finite nonsquare ratios follow sqrt of their rounded binary64 value."""
    rng = random.Random(2194)
    ratios = [fractions.Fraction(
        1068917717299572421583860639523295140348214065968831176988175932017, 4)]
    while len(ratios) < 257:
        numerator = rng.getrandbits(rng.randrange(1, 300)) or 1
        denominator = rng.getrandbits(rng.randrange(1, 300)) or 1
        value = fractions.Fraction(numerator, denominator)
        # Exact square roots use the exact tower before conversion, which
        # intentionally differs from first rounding the input to a float.
        if (math.isqrt(value.numerator) ** 2 == value.numerator and
                math.isqrt(value.denominator) ** 2 == value.denominator):
            continue
        ratios.append(value)
    return [(f"(inexact (sqrt {value.numerator}/{value.denominator}))",
             math.sqrt(float(value))) for value in ratios]


def read_float(text):
    if text == "+inf.0":
        return math.inf
    if text == "-inf.0":
        return -math.inf
    return float(text)


def run(mode, cases, path):
    result = subprocess.run([str(VESPER), *mode, str(path)], cwd=ROOT,
                            text=True, capture_output=True, timeout=120)
    name = "interpreter" if mode else "vm"
    if result.returncode:
        raise RuntimeError(f"{name} exited {result.returncode}: {result.stderr}")
    lines = result.stdout.splitlines()
    if len(lines) != len(cases):
        raise RuntimeError(f"{name} returned {len(lines)} results for "
                           f"{len(cases)} cases")
    for (expression, expected), actual in zip(cases, lines):
        try:
            matches = (float_bits(read_float(actual)) == float_bits(expected)
                       if isinstance(expected, float) else int(actual) == expected)
        except (ValueError, OverflowError):
            matches = False
        if not matches:
            raise RuntimeError(f"{name}: {expression}\n"
                               f"expected {expected!r}, got {actual!r}")
    print(f"PASS: {name} matched {len(cases)} numeric oracle cases")


def main():
    rng = random.Random(492105)
    cases = (integer_cases(rng) + iota_cases() + character_set_cases()
             + gcd_cases(rng) + float_cases(rng)
             + float_text_cases(rng)
             + complex_radix_cases(rng)
             + inexact_complex_cases(rng) + rational_sqrt_cases())
    source = "".join(f"(write {expression}) (newline)\n"
                     for expression, _ in cases)
    try:
        with tempfile.TemporaryDirectory(prefix="vesper-numeric-oracle-") as tmp:
            path = Path(tmp) / "cases.scm"
            path.write_text(source, encoding="utf-8")
            run([], cases, path)
            run(["--interpreter"], cases, path)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
