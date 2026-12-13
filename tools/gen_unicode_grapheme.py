#!/usr/bin/env python3
"""Generate compact grapheme-break ranges from Unicode 15.1 UCD data."""
import argparse


def add_range(ranges, text):
    bounds = text.split("..")
    ranges.append((int(bounds[0], 16), int(bounds[-1], 16)))


def records(path):
    with open(path, encoding="utf-8") as source:
        for line in source:
            record = line.split("#", 1)[0].strip()
            if record:
                yield [part.strip() for part in record.split(";")]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("grapheme", help="GraphemeBreakProperty.txt")
    parser.add_argument("emoji", help="emoji-data.txt")
    parser.add_argument("derived", help="DerivedCoreProperties.txt")
    parser.add_argument("output", help="generated header")
    args = parser.parse_args()
    properties = {name: [] for name in (
        "Control", "Extend", "SpacingMark", "Prepend", "ExtendedPictographic",
        "InCBConsonant", "InCBLinker", "InCBExtend")}
    for fields in records(args.grapheme):
        if len(fields) >= 2 and fields[1] in properties:
            add_range(properties[fields[1]], fields[0])
    for fields in records(args.emoji):
        if len(fields) >= 2 and fields[1] == "Extended_Pictographic":
            add_range(properties["ExtendedPictographic"], fields[0])
    for fields in records(args.derived):
        if len(fields) >= 3 and fields[1] == "InCB":
            key = "InCB" + fields[2]
            if key in properties:
                add_range(properties[key], fields[0])
    # Merge each property first; then sweep their endpoints to combine the
    # independent flags into disjoint ranges for one runtime binary search.
    events = {}
    for index, (name, ranges) in enumerate(properties.items()):
        if not ranges:
            raise ValueError(f"missing Unicode property: {name}")
        merged = []
        for start, end in sorted(ranges):
            if merged and start <= merged[-1][1] + 1:
                merged[-1] = (merged[-1][0], max(end, merged[-1][1]))
            else:
                merged.append((start, end))
        for start, end in merged:
            bit = 1 << index
            events[start] = events.get(start, 0) ^ bit
            events[end + 1] = events.get(end + 1, 0) ^ bit

    combined = []
    active = 0
    previous = 0
    for point, toggle in sorted(events.items()):
        if active and previous < point:
            base = active & 15
            if base and (base & (base - 1)):
                raise ValueError("overlapping grapheme break classes")
            base_value = {0: 0, 1: 1, 2: 2, 4: 3, 8: 4}[base]
            value = base_value | ((active >> 4) << 3)
            if combined and combined[-1][1] + 1 == previous and combined[-1][2] == value:
                combined[-1] = (combined[-1][0], point - 1, value)
            else:
                combined.append((previous, point - 1, value))
        active ^= toggle
        previous = point
    if active:
        raise ValueError("unterminated Unicode property range")

    with open(args.output, "w", encoding="utf-8") as out:
        out.write("/* Generated from Unicode 15.1.0 grapheme and emoji data. */\n")
        out.write("#ifndef UNICODE_GRAPHEME_TABLES_H\n#define UNICODE_GRAPHEME_TABLES_H\n\n")
        out.write("#include <stdint.h>\n\n")
        out.write("typedef struct { uint32_t start, end; uint8_t property; } unicode_grapheme_range;\n")
        out.write(f"#define UNICODE_GRAPHEME_RANGE_COUNT {len(combined)}\n")
        out.write("static const unicode_grapheme_range unicode_grapheme_ranges[] = {\n")
        for start, end, value in combined:
            out.write(f"    {{0x{start:04X}, 0x{end:04X}, {value}}},\n")
        out.write("};\n\n#endif /* UNICODE_GRAPHEME_TABLES_H */\n")


if __name__ == "__main__":
    main()
