"""Clean-room exact exterior-moment computations in the difference basis."""

from fractions import Fraction
from itertools import combinations, permutations


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def compose(s, t):
    """Return s o t, the map i -> s(t(i))."""
    return tuple(s[x] for x in t)


def cycle_type(s):
    seen = [False] * len(s)
    lengths = []
    for start in range(len(s)):
        if not seen[start]:
            length = 0
            j = start
            while not seen[j]:
                seen[j] = True
                j = s[j]
                length += 1
            lengths.append(length)
    return tuple(sorted(lengths, reverse=True))


def sign(s):
    return -1 if (len(s) - len(cycle_type(s))) % 2 else 1


def affine_group(d, units):
    """Permutations x -> a*x + b (mod d) with a in units."""
    return sorted({tuple((a * x + b) % d for x in range(d))
                   for a in units for b in range(d)})


def det_leibniz(m):
    """Independent determinant by the Leibniz expansion (small sizes only)."""
    n = len(m)
    total = 0
    for p in permutations(range(n)):
        term = sign(p)
        for i in range(n):
            term *= m[i][p[i]]
            if term == 0:
                break
        total += term
    return total


def compound(a, k):
    """k-th compound matrix: all k x k minors, subsets in lexicographic order."""
    idx = list(combinations(range(len(a)), k))
    return [[det_leibniz([[a[i][j] for j in cols] for i in rows]) for cols in idx]
            for rows in idx]


def rep_matrix(s):
    """Matrix of P_s on R^d_0 in the basis f_j = e_j - e_{d-1}, f_{d-1} = 0."""
    d = len(s)
    n = d - 1
    a = [[0] * n for _ in range(n)]
    last = s[d - 1]
    for j in range(n):
        if s[j] != d - 1:
            a[s[j]][j] += 1
        if last != d - 1:
            a[last][j] -= 1
    return a


class RowSpace:
    def __init__(self):
        self.rows = {}

    def rank(self):
        return len(self.rows)

    def reduce(self, vec):
        v = {j: Fraction(x) for j, x in vec.items() if x}
        for p, row in self.rows.items():
            c = v.get(p)
            if c:
                for j, x in row.items():
                    nv = v.get(j, 0) - c * x
                    if nv:
                        v[j] = nv
                    else:
                        v.pop(j, None)
        return v

    def add(self, vec):
        v = self.reduce(vec)
        if not v:
            return False
        p = min(v)
        inv = 1 / v[p]
        v = {j: x * inv for j, x in v.items()}
        for row in self.rows.values():
            c = row.get(p)
            if c:
                for j, x in v.items():
                    nv = row.get(j, 0) - c * x
                    if nv:
                        row[j] = nv
                    else:
                        row.pop(j, None)
        self.rows[p] = v
        return True


def ascending_ranks(a):
    order = sorted(range(len(a)), key=lambda i: a[i])
    rank = [0] * len(a)
    for r, i in enumerate(order):
        rank[i] = r + 1
    return rank


def cusp_exponents_exact(u):
    d = len(u)
    total = sum(u, Fraction(0))
    rank = ascending_ranks(u)
    return [total - d * u[i] + (rank[i] - 1) - Fraction(d - 1, 2) for i in range(d)]


def section_cusp_example():
    print("[cusp exponents] exact worked example, d=4")
    u = [Fraction(0), Fraction(1, 9), Fraction(1, 3), Fraction(5, 9)]
    expected = [Fraction(-1, 2), Fraction(1, 18), Fraction(1, 6), Fraction(5, 18)]
    check(cusp_exponents_exact(u) == expected,
          "u = (0, 1/9, 1/3, 5/9) gives b = (-1/2, 1/18, 1/6, 5/18)")
    bad = 0
    for k in range(1, 13):
        t = Fraction(k, 13)
        if cusp_exponents_exact([(x + t) % 1 for x in u]) != expected:
            bad += 1
    check(bad == 0, "b is unchanged under the 12 off-grid rotations by k/13")
    check(cusp_exponents_exact([(-x) % 1 for x in u]) == [-x for x in expected],
          "reflection u -> -u gives -b")


def verify_laws(d):
    group = list(permutations(range(d)))
    rows = RowSpace()
    rows.add(dict.fromkeys(range(len(group)), 1))
    dihedral = set(affine_group(d, [1, -1]))
    orders = []
    for k in range(1, d):
        matrices = [compound(rep_matrix(s), k) for s in group]
        for i in range(len(matrices[0])):
            for j in range(len(matrices[0])):
                values = [m[i][j] for m in matrices]
                rows.add(dict(enumerate(values)))
                check(sum(values) == 0, "uniform exterior moment")
                if d == 4:
                    check(sum(x for x, s in zip(values, group) if s in dihedral) == 0,
                          "square symmetry exterior moment")
                signed = sum(x for x, s in zip(values, group) if sign(s) == 1)
                if k < d - 1:
                    check(signed == 0, "even subgroup lower minors")
                else:
                    check(signed == len(group) // 2, "determinant detects the even subgroup")
        orders.append(rows.rank())
    expected = {2: [2], 3: [5, 6], 4: [10, 19, 20]}
    check(orders == expected[d], "ranks of mass and successive exterior constraints")
    if d == 4:
        cycles = [s for s in group if cycle_type(s) == (d,)]
        check(len(dihedral) == 8, "nonuniform support")
        for sigma in group:
            check(sum(compose(sigma, c) in dihedral for c in cycles) == 2,
                  "translated four-cycle mass")
    print("Dimension", d, "cumulative constraint ranks", orders)


if __name__ == "__main__":
    for dimension in (2, 3, 4):
        verify_laws(dimension)
    section_cusp_example()
    print("Weyl laws, control distributions, and symmetric-unit height identities passed.")
