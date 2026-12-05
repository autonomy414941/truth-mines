"""Exact projective-frame enumeration and raw Chowdhury ranks over F_9."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


# a + b*i is encoded by a + 3*b, with i^2 = -1.
F = range(9)
ADD = [[(a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3) for b in F] for a in F]
MUL = [[(a % 3 * (b % 3) - a // 3 * (b // 3)) % 3
        + 3 * ((a % 3 * (b // 3) + a // 3 * (b % 3)) % 3) for b in F] for a in F]
NEG = [ADD[a].index(0) for a in F]
INV = [0] + [MUL[a].index(1) for a in range(1, 9)]
SUB = [[ADD[a][NEG[b]] for b in F] for a in F]


def normal(point):
    scale = INV[next(x for x in point if x)]
    return tuple(MUL[scale][x] for x in point)


def det(a, b, c):
    x = SUB[MUL[b[1]][c[2]]][MUL[b[2]][c[1]]]
    y = SUB[MUL[b[2]][c[0]]][MUL[b[0]][c[2]]]
    z = SUB[MUL[b[0]][c[1]]][MUL[b[1]][c[0]]]
    return ADD[ADD[MUL[a[0]][x]][MUL[a[1]][y]]][MUL[a[2]][z]]


POINTS = sorted({normal(p) for p in product(F, repeat=3) if any(p)})
INDEX = {p: i for i, p in enumerate(POINTS)}
FRAME = tuple(INDEX[p] for p in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)])


def framed_arcs():
    lines = {}
    for a, b in combinations(range(len(POINTS)), 2):
        lines[a, b] = lines[b, a] = {
            c for c, v in enumerate(POINTS) if not det(POINTS[a], POINTS[b], v)
        }

    def extend(selected, candidates):
        if len(selected) == 8:
            yield tuple(sorted(selected))
            return
        for i in sorted(candidates):
            excluded = set().union(*(lines[j, i] for j in selected))
            yield from extend(selected + (i,), {j for j in candidates if j > i} - excluded)

    forbidden = set().union(*(lines[a, b] for a, b in combinations(FRAME, 2)))
    return set(extend(FRAME, set(range(len(POINTS))) - forbidden))


def frame_images(arc):
    # Cramer's rule followed by diagonal scaling sends the fourth point to (1,1,1).
    for indices in permutations(arc, 4):
        a, b, c, d = (POINTS[i] for i in indices)

        def coords(x):
            return det(x, b, c), det(a, x, c), det(a, b, x)

        scales = tuple(INV[x] for x in coords(d))
        image = list(FRAME)
        for i in arc:
            if i not in indices:
                v = normal(tuple(MUL[x][y] for x, y in zip(coords(POINTS[i]), scales)))
                image.append(INDEX[v])
        yield tuple(sorted(image))


def determinant(rows):
    a = [list(r) for r in rows]
    value = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            value = NEG[value]
        value = MUL[value][a[j][j]]
        for i in range(j + 1, len(a)):
            factor = MUL[a[i][j]][INV[a[j][j]]]
            for h in range(j + 1, len(a)):
                a[i][h] = SUB[a[i][h]][MUL[factor][a[j][h]]]
    return value


def pivot_basis(vectors):
    pivots = {}
    for v in vectors:
        v = list(v)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [MUL[INV[v[j]]][x] for x in v]
                break
            v = [SUB[x][MUL[v[j]][y]] for x, y in zip(v, pivots[j])]
    return pivots


def profile(arc):
    # The three basis columns of the plane arc give [I_3 | B]; a parity
    # check is [-B^T | I_5]. Its 5-minors are complementary 3-minors.
    rest = sorted(set(arc) - set(FRAME[:3]))
    cols = [tuple(NEG[POINTS[i][j]] for i in rest) for j in range(3)]
    cols.extend(tuple(int(i == j) for i in range(5)) for j in range(5))
    rows = list(combinations(range(8), 4))
    minors = {(u, c): determinant([cols[u]] + [cols[i] for i in c])
              for u in range(8) for c in rows if u not in c}
    require(all(minors.values()), "Gale dual is not an arc")

    def columns():
        for u in range(8):
            for s in combinations([i for i in range(8) if i != u], 3):
                yield [minors[u, c] if u not in c and all(i in c for i in s) else 0
                       for c in rows]

    basis = pivot_basis(columns())
    weight_one = 0
    for target in range(len(rows)):
        v = [int(i == target) for i in range(len(rows))]
        for j in sorted(basis):
            if v[j]:
                v = [SUB[x][MUL[v[j]][y]] for x, y in zip(v, basis[j])]
        weight_one += not any(v)
    return len(basis), weight_one


def extension_control():
    # Coefficients of e_2 evaluated on four affine polynomials over F_3.
    grid = tuple(product(range(3), repeat=2))
    for four in combinations(grid, 4):
        c0 = sum(a * c for (a, b), (c, d) in combinations(four, 2)) % 3
        c1 = sum(a * d + b * c for (a, b), (c, d) in combinations(four, 2)) % 3
        c2 = sum(b * d for (a, b), (c, d) in combinations(four, 2)) % 3
        require(any((c0, c1, c2)), "identically zero e_2")
        require(c0 or c2, "both extreme coefficients vanish")

    # The smaller extension actually has zero coordinates.
    zeros = 0
    for four in combinations(range(1, 9), 4):
        value = 0
        for a, b in combinations(four, 2):
            value = ADD[value][MUL[a][b]]
        zeros += value == 0
    require(zeros == 10, "quadratic extension negative control")
    print("126 polynomial controls for extension degree >= 3; 10 zeros over F_9")


def main():
    extension_control()
    require(len(POINTS) == 91, "plane order")
    remaining = framed_arcs()
    total = len(remaining)
    profiles = Counter()
    while remaining:
        seed = min(remaining)
        orbit = set(frame_images(seed))
        require(seed in orbit and orbit <= remaining, "projective orbit partition")
        remaining.difference_update(orbit)
        rank, count = profile(seed)
        profiles[len(orbit), rank, count] += 1
    print(f"{total} eight-arcs through a fixed ordered frame as unordered point sets")
    for (size, rank, count), number in sorted(profiles.items()):
        print(f"{number} orbit(s) of framed size {size}: rank={rank}, unit vectors={count}")
    require(profiles == {(105, 69, 10): 1, (210, 70, 70): 1}, "orbit profiles")
    require(all(count for _, _, count in profiles), "an arc fails the weight-one condition")
    require(any(rank < comb(8, 4) for _, rank, _ in profiles), "every arc has full rank")
    require(any(count < comb(8, 4) for _, _, count in profiles), "rank-drop control")


if __name__ == "__main__":
    main()
