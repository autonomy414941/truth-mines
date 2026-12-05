"""Exhaust the dimension-five systematic forms and solve the dual over F_3."""
from collections import Counter
from itertools import combinations, permutations


def check(condition, explanation):
    if not condition:
        raise ValueError(explanation)


# z^2 = 1+z in F_9; encode u+vz by u+3v.
def times(x, y):
    v, u = divmod(x, 3)
    t, s = divmod(y, 3)
    return (u*s+v*t) % 3 + 3*((u*t+v*s+v*t) % 3)


def plus(x, y):
    return (x % 3 + y % 3) % 3 + 3*((x//3+y//3) % 3)


def minus(x):
    return (-x) % 3 + 3*((-(x//3)) % 3)


NONZERO = range(1, 9)
POINTS = range(8)
ROWS = tuple(combinations(POINTS, 4))
MINORS = tuple(combinations(POINTS, 5))
TRIPLES = tuple(combinations(range(5), 3))


def perm_sign(order):
    return sum(x > y for x, y in combinations(order, 2)) % 2


def det(entries):
    value = 0
    for order in permutations(range(len(entries))):
        term = 1
        for i, j in enumerate(order):
            term = times(term, entries[i][j])
        value = plus(value, minus(term) if perm_sign(order) else term)
    return value


def systematic_arcs():
    # The columns are [I | 1,a,b]. Choose the sorted scalar-orbit leader for a.
    for a in combinations(NONZERO, 5):
        if any(tuple(sorted(times(x, scale) for x in a)) < a for scale in NONZERO):
            continue
        for suffix in permutations(range(2, 9), 4):
            b = (1,) + suffix
            if any(times(a[i], b[j]) == times(a[j], b[i])
                   for i, j in combinations(range(5), 2)):
                continue
            tail = tuple(zip((1,)*5, a, b))
            if all(det([tail[i] for i in triple]) for triple in TRIPLES):
                yield tail


def sorted_minors(tail):
    out = {}
    for nodes in MINORS:
        unit_rows = tuple(i for i in nodes if i < 5)
        remainder = tuple(i for i in range(5) if i not in unit_rows)
        minor = [[tail[i][j-5] for j in nodes if j >= 5] for i in remainder]
        value = det(minor)
        out[nodes] = minus(value) if perm_sign(unit_rows + remainder) else value
    check(all(out.values()), "systematic arc has a zero minor")
    return out


# Each ternary row is a pair of disjoint bit sets marking +1 and -1.
def add_trits(left, right):
    p, n = left
    q, m = right
    return ((p & ~(q | m)) | (q & ~(p | n)) | (n & m),
            (n & ~(q | m)) | (m & ~(p | n)) | (p & q))


def reduce_trits(row, basis):
    while row[0] | row[1]:
        occupied = row[0] | row[1]
        pivot = occupied & -occupied
        if pivot not in basis:
            return pivot, row
        base = basis[pivot]
        row = add_trits(row, base[::-1] if row[0] & pivot else base)
    return 0, row


def dual_profile(tail):
    minors = sorted_minors(tail)
    basis = {}
    # For each raw column, impose its dot product with x = 0 as two F_3 equations.
    for u in POINTS:
        for s in combinations([i for i in POINTS if i != u], 3):
            block = [[0, 0], [0, 0]]
            for index, c in enumerate(ROWS):
                if u in c or not all(i in c for i in s):
                    continue
                value = minors[tuple(sorted(c+(u,)))]
                if sum(i < u for i in c) % 2:
                    value = minus(value)
                v, a = divmod(value, 3)
                for equation, coeffs in zip(block, ((a, v), (v, (a+v) % 3))):
                    for offset, coeff in enumerate(coeffs):
                        if coeff:
                            equation[coeff-1] |= 1 << (2*index+offset)
            for equation in block:
                pivot, reduced = reduce_trits(tuple(equation), basis)
                if pivot:
                    basis[pivot] = reduced if reduced[0] & pivot else reduced[::-1]
    check(len(basis) % 2 == 0, "odd dimension after restriction of scalars")
    units = 0
    for i in range(len(ROWS)):
        first, _ = reduce_trits((1 << (2*i), 0), basis)
        second, _ = reduce_trits((1 << (2*i+1), 0), basis)
        check(bool(first) == bool(second), "coordinate projection is not F_9-linear")
        units += first == 0
    return len(basis)//2, units


def main():
    for a in range(3):
        for b in range(3):
            trits = [(0, 0), (1, 0), (0, 1)]
            check(add_trits(trits[a], trits[b]) == trits[(a+b) % 3], "ternary sum")
    histogram = Counter()
    a = (1, 2, 3, 4, 5)
    examples = {tuple(zip((1,)*5, a, (1, 4, 6, 7, 3))): (69, 10),
                tuple(zip((1,)*5, a, (1, 3, 4, 6, 7))): (70, 70)}
    for tail in systematic_arcs():
        profile = dual_profile(tail)
        histogram[profile] += 1
        if tail in examples:
            check(profile == examples.pop(tail), "incorrect explicit example")
    check(not examples, "an explicit tail was missing")
    print("Systematic representatives (overlap allowed):", sorted(histogram.items()))
    check(histogram == {(69, 10): 21, (70, 70): 42}, "unexpected systematic census")


if __name__ == "__main__":
    main()
