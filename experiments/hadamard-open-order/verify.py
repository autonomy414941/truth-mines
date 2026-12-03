"""Exact arithmetic tests for prime normalizers and an optional full Hadamard Gram check."""

import argparse
import gzip
from itertools import combinations_with_replacement, permutations, product
from math import isqrt
from pathlib import Path


def prime_divisors(n):
    divisors = []
    for k in range(2, isqrt(n) + 1):
        if n % k == 0:
            divisors.append(k)
            while n % k == 0:
                n //= k
    if n > 1:
        divisors.append(n)
    return divisors


def row_witness(p, ell):
    """Return absolute values of a quotient row, or None after exact exhaustion."""
    candidates = [a for a in range(1, isqrt(4 * p) + 1, 2)
                  if a % (2 * ell) in (1, 2 * ell - 1)]
    pairs = {}
    for a, b in combinations_with_replacement(candidates, 2):
        pairs[a * a + b * b] = (a, b)
    for norm, pair in pairs.items():
        if 4 * p - norm in pairs:
            return pair + pairs[4 * p - norm]
    return None


def normalizers():
    if row_witness(599, 13) or row_witness(599, 23) or row_witness(719, 359):
        raise ValueError("unexpected multiplier witness")
    # A feasible odd multiplier protects against an implementation rejecting every case.
    witness = row_witness(971, 5)
    if not witness or sum(a * a for a in witness) != 4 * 971:
        raise ValueError("lost the order-five positive control")
    orders = list(map(int, Path(__file__).with_name("orders.txt").read_text().split()))
    if len(orders) != 78 or orders != sorted(set(orders)):
        raise ValueError("invalid catalogue snapshot")
    # Divisibility obstruction at the composite odd part 669 = 3 * 223.
    order, p, ell = 2676, 223, 37
    t = order // p
    if (order != t * p or not t < ell < p
            or prime_divisors(p) != [p] or prime_divisors(ell) != [ell]
            or (p - 1) % ell or (2 * ell - 1) ** 2 <= order):
        raise ValueError("order-2676 normalizer obstruction failed")
    print("2676: the normalizer criterion holds for t=12, p=223, ell=37")
    restricted = []
    eligible = 0
    for order in orders:
        p, rem = divmod(order, 4)
        if rem or p % 12 != 11 or prime_divisors(p) != [p]:
            continue
        eligible += 1
        survivors = [ell for ell in prime_divisors(p - 1)
                     if ell != 2 and row_witness(p, ell) is not None]
        if not survivors:
            restricted.append(order)
    expected_restricted = [
        2876, 3452, 3788, 4076, 4748, 5036, 5132, 5276, 5468, 5708, 5756,
        5948, 6236, 6476, 7628, 7916, 8108, 8156, 8252, 8396, 8828, 9836,
    ]
    if eligible != 38 or restricted != expected_restricted:
        raise ValueError("prime-family count or obstructed-order set differs from the checked catalogue")
    print(f"{eligible} orders in the prime family, {len(restricted)} with image at most two")
    print(*restricted)


def gram(lines, n):
    rows = []
    for line in lines:
        signs = line.rstrip(b"\r\n")
        if len(signs) != n or set(signs) - {43, 45}:
            raise ValueError("invalid row width or sign alphabet")
        rows.append(int(signs.replace(b"+", b"0").replace(b"-", b"1"), 2))
    if len(rows) != n:
        raise ValueError("invalid number of rows")
    for i, row in enumerate(rows):
        for j in range(i):
            if 2 * (row ^ rows[j]).bit_count() != n:
                raise ValueError(f"rows {i} and {j} are not orthogonal")
    return n * (n - 1) // 2


def sharp_williamson_example():
    """Find sixteen different normalizer cosets on an explicit matrix of order 44."""
    words = ["+-+++--+++-", "+-+--++--+-", "++++----+++", "+--+----+--"]
    array = [(1, 2, 3, 4), (-2, 1, -4, 3), (-3, 4, 1, -2), (-4, -3, 2, 1)]
    rows = []
    for blocks in array:
        for i in range(11):
            row = []
            for block in blocks:
                word = words[abs(block) - 1]
                for j in range(11):
                    minus = (word[(j - i) % 11] == "-") != (block < 0)
                    row.append(45 if minus else 43)
            rows.append(bytes(row))
    gram(rows, 44)
    columns = set(zip(*rows))
    signed_columns = columns | {tuple(88 - c for c in col) for col in columns}
    counts = []
    for m in (1, -1):
        count = 0
        for perm in permutations(range(4)):
            positions = [11 * block + (m * i) % 11 for block in perm for i in range(11)]
            for signs in product((1, -1), repeat=4):
                # Rows are pulled back. Negation interchanges ASCII 43 and 45.
                transformed = [rows[j] if signs[k // 11] == 1 else rows[j].translate(FLIP)
                               for k, j in enumerate(positions)]
                if all(col in signed_columns for col in zip(*transformed)):
                    count += 1
        counts.append(count)
    if counts != [8, 8]:
        raise ValueError("failed to attain the sharp normalizer bound at order 44")
    print("44: eight orbit actions for each of the multipliers +1 and -1")


FLIP = bytes.maketrans(b"+-", b"-+")


def gram_controls():
    good = [b"++++", b"+-+-", b"++--", b"+--+"]
    if gram(good, 4) != 6:
        raise ValueError("failed order-four control")
    for replacement in (b"+++-", b"++0+", b"+++"):
        try:
            gram([replacement, *good[1:]], 4)
        except ValueError:
            continue
        raise ValueError("accepted altered matrix")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hanson", type=Path, help="published H_2396.txt.gz")
    args = parser.parse_args()
    normalizers()
    gram_controls()
    sharp_williamson_example()
    if args.hanson:
        with gzip.open(args.hanson, "rb") as stream:
            print(f"2396 by 2396: {gram(stream, 2396)} orthogonal unordered row pairs")
