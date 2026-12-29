"""Exact finite checks for the quintic threefold and cylinder arguments.

The matrix types are generated in two different ways. The program reads
the manuscript's table and checks it against independently computed
stabilizer counts. These checks do not certify any geometric theorem.
"""
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path
import re


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def sections(degree):
    return 0 if degree < 0 else comb(degree + 4, 4)


def hom(source, target):
    return sum(sections(i - j) for i in source for j in target)


def bound(a, b):
    matrix = sum(sections(j - i) for i in a for j in b if j > i)
    stabilizer = 1 + hom(a, b)
    group = hom(a, a) + hom(b, b)
    return matrix - group + stabilizer


def ordered(size):
    # Deliberately use the weaker 0..5 bounds on shifts.
    for a in combinations_with_replacement(range(6), size):
        if a[0]:
            continue
        for b in combinations_with_replacement(range(1, 6), size):
            if sum(b) - sum(a) != 5:
                continue
            if all(i < j for i, j in zip(a[1:] + (a[-1],), b)):
                yield a, b


def gaps(size):
    # Enumerate the excess on diagonal gaps first. Any successive row
    # increment is strictly smaller than the corresponding diagonal gap.
    for d in product(range(1, 6), repeat=size):
        if sum(d) != 5:
            continue
        for increments in product(*(range(i) for i in d[:-1])):
            a = tuple(sum(increments[:j]) for j in range(size))
            b = tuple(x + y for x, y in zip(a, d))
            if b == tuple(sorted(b)):
                yield a, b


def parse_table():
    content = Path(__file__).with_name("main.tex").read_text(encoding="utf-8")
    table = content.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    triples = re.findall(r"(\d{3,})&(\d{3,})&(\d+)", table)
    result = {(tuple(map(int, a)), tuple(map(int, b))): int(v)
              for a, b, v in triples}
    require(len(result) == len(triples), triples)
    return result


def hilbert_check():
    candidates = []
    for b, e in product(range(4, 11), range(4, 21)):
        if 9 + 2*b + e > 25:
            continue
        if b == 4 or (e == 4 and b >= 5):
            continue
        candidates.append((4, b, e))
    require(candidates == [(4, 5, 5), (4, 5, 6)], candidates)
    print("four-variable candidates before the base-curve test", candidates)
    # A binary pair of quartics. Compute the Hilbert vector by convolution.
    values = [sum(i+j == k for i in range(4) for j in range(4))
              for k in range(7)]
    require(values == [1, 2, 3, 4, 3, 2, 1], values)
    require(sum(values[:6]) == 15, values)
    require(1+2*3+2*5+6 == 23, "ternary lower bound")
    print("binary dimensions", values)


if __name__ == "__main__":
    computed = {}
    for size in range(3, 6):
        left = set(ordered(size))
        right = set(gaps(size))
        require(left == right, left ^ right)
        for a, b in left:
            require(a[-1] <= 5-size and b[-1] <= 6-size, (a, b))
            computed[a, b] = bound(a, b)
    require(computed == parse_table(), computed)
    require(len(computed) == 13 and max(computed.values()) == 96, computed)
    print(len(computed), "matrix types, maximum dimension bound", max(computed.values()))
    require(sections(5) - 96 == 5*(11-5), "four-space threshold")
    require(sections(5)-2*sections(3)+sections(1) == 61, "two quadrics")
    require(comb(7, 2)-8+2*(comb(6, 2)-2)-6 == 33, "binary restriction")
    require(comb(7, 2)-3+comb(6, 2)-2-6 == 25, "one-variable restriction")
    hilbert_check()
