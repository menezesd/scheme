#!/usr/bin/env python3
"""Convert Unicode GraphemeBreakTest.txt into Scheme test data."""
import argparse


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input")
    parser.add_argument("output")
    args = parser.parse_args()
    cases = []
    with open(args.input, encoding="utf-8") as source:
        for line in source:
            record = line.split("#", 1)[0].strip()
            if not record:
                continue
            codepoints, boundaries = [], []
            for token in record.split():
                if token == "÷":
                    boundaries.append(len(codepoints))
                elif token != "×":
                    codepoints.append(int(token, 16))
            cases.append((codepoints, boundaries))
    if not cases:
        raise ValueError("no grapheme break cases found")
    with open(args.output, "w", encoding="utf-8") as out:
        out.write(";; Generated from Unicode 15.1.0 GraphemeBreakTest.txt.\n")
        out.write("(define unicode-grapheme-test-cases\n  '(\n")
        for codepoints, boundaries in cases:
            codes = " ".join(str(value) for value in codepoints)
            breaks = " ".join(str(value) for value in boundaries)
            out.write(f"    (({codes}) ({breaks}))\n")
        out.write("    ))\n")


if __name__ == "__main__":
    main()
