"""Test every independent affine reindexing of the five published sign quadruples."""

import json
from collections import defaultdict
from itertools import product
from pathlib import Path


def rotate(word, shift, size):
    return ((word << shift) & ((1 << size) - 1)) | (word >> (size - shift))


def distances(word, p):
    return tuple((word ^ rotate(word, k, p)).bit_count() for k in range(1, p // 2 + 1))


def dilations(word, p):
    variants = set()
    for a in range(1, p):
        bits = sum(((word >> (a * i % p)) & 1) << i for i in range(p))
        variants.add(bits)
    return [(bits, distances(bits, p)) for bits in sorted(variants)]


def translated_matches(words, p):
    first, second, third, fourth = words
    full = (1 << p) - 1
    left = {first ^ rotate(second, t, p) for t in range(p)}
    left.update(full ^ pair for pair in tuple(left))
    total = 0
    for relative in range(p):
        pair = third ^ rotate(fourth, relative, p)
        total += sum(rotate(pair, common, p) in left for common in range(p))
    return total


def search(words, p):
    first, *other = words
    first_distance = distances(first, p)
    second, third, fourth = (dilations(word, p) for word in other)
    right = defaultdict(list)
    for (c, dc), (d, dd) in product(third, fourth):
        right[tuple(x + y for x, y in zip(dc, dd))].append((c, d))
    survivors = matches = 0
    for b, db in second:
        required = tuple(2 * p - x - y for x, y in zip(first_distance, db))
        for c, d in right.get(required, ()):
            survivors += 1
            matches += translated_matches((first, b, c, d), p)
    return survivors, matches


def main():
    # Transform three disjoint positive unit vectors at distinct positions by H4.
    if search([0, 2, 4, 6], 3)[1] == 0:
        raise ValueError("lost the length-three T-sequence")
    if search([0, 0, 0, 0], 3) != (0, 0):
        raise ValueError("constant inputs cannot be complementary")
    inputs = json.loads(Path(__file__).with_name("table-a1.json").read_text())
    if set(map(int, inputs)) != {223, 283, 311, 487, 491}:
        raise ValueError("missing Table A1 data")
    for length, packed in inputs.items():
        p = int(length)
        words = [int(entry, 16) for entry in packed]
        if len(words) != 4 or any(word < 0 or word >= 1 << p for word in words):
            raise ValueError("invalid sign word")
        if any(sum(column) != 2 * p for column in zip(*(distances(w, p) for w in words))):
            raise ValueError("source quadruple fails the complementary sequence identity")
        survivors, matches = search(words, p)
        if (survivors, matches) != (8, 0):
            raise ValueError(f"unexpected affine search result at {p}: {survivors}, {matches}")
        print(f"{p}: {survivors} multiplier triples, {survivors * p * p} pair lookups, zero lifts")


if __name__ == "__main__":
    main()
