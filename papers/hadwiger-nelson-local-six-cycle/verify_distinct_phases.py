"""Exact finite-state exclusion of six different tangent phases."""

from collections import namedtuple
from functools import lru_cache
from itertools import product


N = 6
FULL = (1 << N) - 1
RANGE = range(N)
EDGES = tuple((1 << l) | (1 << ((l - 1) % N)) for l in RANGE)
Cell = namedtuple("Cell", "sign words reach")


def bits(allowed):
    return tuple(1 << l for l in RANGE if allowed & (1 << l))


def build_cell(c):
    sign = tuple(tuple((j - c[l]) % N < 3 for l in RANGE) for j in RANGE)
    inner, outer, options = [], [], []
    for row in sign:
        ii = sum(1 << l for l in RANGE if row[l] and row[l - 1])
        oo = sum(1 << l for l in RANGE if not row[l] and not row[l - 1])
        if not ii or not oo:
            return None
        inner.append(ii)
        outer.append(oo)
        options.append(tuple(product(bits(ii), bits(oo))))

    words = []

    def append(prefix):
        j = len(prefix)
        if j == N:
            if not (sum(prefix[-1]) & sum(prefix[0])):
                words.append(tuple(prefix))
            return
        for choice in options[j]:
            if j == 0 or not (sum(prefix[-1]) & sum(choice)):
                append(prefix + [choice])

    append([])
    if not words:
        return None
    reach = []
    for w in words:
        row = 0
        for k, v in enumerate(words):
            if all(
                inner[j] & ~(w[j - 1][0] | v[(j + 1) % N][0])
                and outer[j] & ~(v[j - 1][1] | w[(j + 1) % N][1])
                for j in RANGE
            ):
                row |= 1 << k
        reach.append(row)
    for j in range(len(words)):
        reach[j] |= 1 << j
    for k in range(len(words)):
        for j in range(len(words)):
            if reach[j] & (1 << k):
                reach[j] |= reach[k]
    return Cell(sign, words, reach)


def crossing(u, v):
    """Outer/inner palette-transport test for the boundary of two cells."""
    neg, pos = [], []
    for j in RANGE:
        neg.append(0)
        pos.append(0)
        for l, edge in enumerate(EDGES):
            if not (u.sign[j][l] or v.sign[j][l]):
                neg[j] |= edge
            if u.sign[j][l] and v.sign[j][l]:
                pos[j] |= edge
    rows = []
    for w in u.words:
        mask = 0
        for k, z in enumerate(v.words):
            valid = True
            for j in RANGE:
                opp = (j + 3) % N
                trace = w[opp][0] | z[opp][0]
                excluded = neg[j]
                for edge in EDGES:
                    if edge & trace:
                        excluded |= edge
                left, right = j - 1, (j + 1) % N
                if (
                    excluded | sum(w[left]) | sum(z[right]) == FULL
                    or pos[j] | sum(z[left]) | sum(w[right]) == FULL
                ):
                    valid = False
                    break
            if valid:
                mask |= 1 << k
        rows.append(mask)
    return rows


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def main():
    cells = {}
    for c in product(RANGE, repeat=N):
        cell = build_cell(c)
        if cell is not None:
            cells[c] = cell
    steps = {}
    tested = 0
    for c, u in cells.items():
        exits = []
        for l in RANGE:
            d = tuple((a - (j == l)) % N for j, a in enumerate(c))
            v = cells.get(d)
            if v is None:
                continue
            tested += 1
            t = crossing(u, v)
            if any(t):
                exits.append((l, d, t))
        steps[c] = exits

    survivors = []
    for start, u in cells.items():
        end = tuple((j - 1) % N for j in start)
        targets = {word: k for k, word in enumerate(cells[end].words)}

        @lru_cache(maxsize=None)
        def search(c, used, j, target):
            if used == FULL:
                return bool(cells[c].reach[j] & (1 << target))
            for l, d, matrix in steps[c]:
                if used & (1 << l):
                    continue
                for k in indices(cells[c].reach[j]):
                    for h in indices(matrix[k]):
                        if search(d, used | (1 << l), h, target):
                            return True
            return False

        for j, w in enumerate(u.words):
            if search(start, 0, j, targets[w[1:] + w[:1]]):
                survivors.append((start, j))
                break
    got = (len(cells), tested, sum(map(len, steps.values())), len(survivors))
    expected = (1062, 2592, 504, 0)
    if got != expected:
        raise ValueError(f"Unexpected counts: {got}, expected {expected}")
    print("Viable cells, tested crossings, retained crossings, survivors:", got)


if __name__ == "__main__":
    main()
