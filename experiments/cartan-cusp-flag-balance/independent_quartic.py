"""Clean-room quartic replay using the affine Weyl alcoves and Newton determinants."""

import math
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


class VerificationError(Exception):
    """A computed quantity contradicts a property that the argument needs."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


DIM = 4
LABELS = ("0", "1", "M", "2M")
ROOT_AFFINE = ((0, 0), (1, 0), (0, 1), (0, 2))
ALCOVE_CENTROID = (Fraction(3, 8), Fraction(1, 8), Fraction(-1, 8), Fraction(-3, 8))
FUNDAMENTAL_COWEIGHTS = (
    (Fraction(3, 4), Fraction(-1, 4), Fraction(-1, 4), Fraction(-1, 4)),
    (Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)),
    (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(-3, 4)),
)


def spread(v):
    return max(v) - min(v)


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def permutation_sign(p):
    inversions = sum(1 for a in range(len(p)) for b in range(a + 1, len(p)) if p[a] > p[b])
    return -1 if inversions % 2 else 1


def det_small(m):
    n = len(m)
    total = 0
    for p in permutations(range(n)):
        term = permutation_sign(p)
        for r in range(n):
            term *= m[r][p[r]]
        total += term
    return total


def invert(m):
    n = len(m)
    a = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(m)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col] != 0), None)
        require(pivot is not None, "singular matrix in exact inversion")
        a[col], a[pivot] = a[pivot], a[col]
        inv_p = 1 / a[col][col]
        a[col] = [x * inv_p for x in a[col]]
        for r in range(n):
            if r != col and a[r][col] != 0:
                factor = a[r][col]
                a[r] = [x - factor * y for x, y in zip(a[r], a[col])]
    return [row[n:] for row in a]


def m_exponent_of_difference(i, j):
    """Exponent of M in |a_j - a_i| for distinct roots a_i = c0 + c1 M."""
    d0 = ROOT_AFFINE[j][0] - ROOT_AFFINE[i][0]
    d1 = ROOT_AFFINE[j][1] - ROOT_AFFINE[i][1]
    if d1 != 0:
        return 1
    if d0 != 0:
        return 0
    raise VerificationError(f"roots {LABELS[i]} and {LABELS[j]} coincide")


def unit_valuation_table():
    """U[i][j] = lim log|theta_j - a_i| / log M; row = unit, column = embedding.

    Off the diagonal theta_j - a_i = (a_j - a_i)(1 + o(1)).  On the diagonal
    theta_i - a_i = 1 / prod_{k != i} (theta_i - a_k) exactly, because
    prod_k (theta - a_k) = 1.
    """
    table = []
    for i in range(DIM):
        row = []
        for j in range(DIM):
            if i != j:
                row.append(m_exponent_of_difference(i, j))
            else:
                row.append(-sum(m_exponent_of_difference(k, i) for k in range(DIM) if k != i))
        table.append(row)
    return table


def vandermonde_exponent():
    """Exponent of M in |det sigma(power basis)| = prod_{i<j} |theta_i - theta_j|."""
    return sum(m_exponent_of_difference(i, j) for i, j in combinations(range(DIM), 2))


class PeriodTorus:
    """H / Lambda for a full-rank sublattice Lambda of the coroot lattice Q^vee."""

    def __init__(self, generators):
        self.generators = [tuple(g) for g in generators]
        for g in self.generators:
            require(sum(g) == 0 and all(Fraction(x).denominator == 1 for x in g),
                    "period generator not in the coroot lattice")
        chart = [[Fraction(x) for x in g[:3]] for g in self.generators]
        self.index = abs(det_small(chart))   # [Q^vee : Lambda], chart (t0, t1, t2) identifies Q^vee with Z^3
        require(self.index != 0, "period generators are dependent")
        self.inverse = invert(chart)

    def coordinates(self, t):
        return [sum(Fraction(t[a]) * self.inverse[a][i] for a in range(3)) for i in range(3)]

    def key(self, t):
        return tuple(x - math.floor(x) for x in self.coordinates(t))

    def point(self, n):
        return tuple(sum(n[i] * self.generators[i][a] for i in range(3)) for a in range(DIM))

    def points_with_spread_at_most(self, bound):
        """All Lambda points w with max(w) - min(w) <= bound (exhaustive).

        sum(w) = 0 forces |w_a| <= spread(w), and n = w[:3] * inverse.
        """
        limits = [math.floor(bound * sum(abs(self.inverse[a][i]) for a in range(3))) for i in range(3)]
        pts = []
        for n in product(*(range(-lim, lim + 1) for lim in limits)):
            w = self.point(n)
            if spread(w) <= bound:
                pts.append((n, w))
        return pts


def permuted_centroid(w):
    c = [None] * DIM
    for a in range(DIM):
        c[w[a]] = ALCOVE_CENTROID[a]
    return tuple(c)


def alcove_centroid_containing(t):
    """Centroid of the alcove of {t_a - t_b in Z} containing a generic t in H."""
    t = [Fraction(x) for x in t]
    fractional = [x - math.floor(x) for x in t]
    require(len(set(fractional)) == DIM, "point lies on a wall t_a - t_b in Z")
    m = min(range(DIM), key=lambda a: fractional[a])
    u = [x - t[m] for x in t]
    floors = [math.floor(x) for x in u]
    parts = [x - f for x, f in zip(u, floors)]
    ranking = sorted(range(DIM), key=lambda a: parts[a], reverse=True)
    level = {ranking[0]: Fraction(3, 4), ranking[1]: Fraction(1, 2), ranking[2]: Fraction(1, 4), ranking[3]: Fraction(0)}
    centre = [floors[a] + level[a] for a in range(DIM)]
    mean = sum(centre) / DIM
    return tuple(x - mean for x in centre)


def enumerate_torus_alcoves(torus):
    """One centroid per alcove of H / Lambda, with small spread."""
    reps = {}
    for q3 in product(range(-4, 5), repeat=3):
        q = (q3[0], q3[1], q3[2], -sum(q3))
        k = torus.key(q)
        if k not in reps or spread(q) < spread(reps[k]):
            reps[k] = q
    require(len(reps) == torus.index, f"found {len(reps)} cosets of Q^vee / Lambda, expected {torus.index}")
    centroids, keys = [], {}
    for q in sorted(reps.values()):
        for w in permutations(range(DIM)):
            c = add(permuted_centroid(w), q)
            require(alcove_centroid_containing(c) == c, "constructed centroid is not an alcove centroid")
            k = torus.key(c)
            require(k not in keys, "two constructed alcoves coincide on the torus")
            keys[k] = len(centroids)
            centroids.append(c)
    simplex_volume = abs(det_small([list(w[:3]) for w in FUNDAMENTAL_COWEIGHTS])) / 6
    require(simplex_volume * len(centroids) == torus.index,
            "alcoves do not tile the torus: count * alcove volume != covolume")
    return centroids, keys, sorted(reps.values())


def newton_valuation_rows(order, U):
    """Valuation rows of 1, (theta-b1), (theta-b1)(theta-b2), (theta-b1)(theta-b2)(theta-b3)."""
    rows = [tuple([0] * DIM)]
    acc = [0] * DIM
    for b in order[:DIM - 1]:
        acc = [x + y for x, y in zip(acc, U[b])]
        rows.append(tuple(acc))
    return rows


def read_basis(s, rows, covolume_exponent):
    """Tropical reading of the basis with valuation rows `rows` at the point s.

    Returns None when the basis is not reduced at s, else (flag, exponents),
    where exponents are the sorted log_M successive minima.
    """
    shifted = [[s[j] + r[j] for j in range(DIM)] for r in rows]
    norms = [max(r) for r in shifted]
    excess = sum(norms) - sum(s) - covolume_exponent
    require(excess >= 0, "row log-norms sum below the covolume exponent (Hadamard violated)")
    if excess != 0:
        return None
    dominant = []
    for r, mu in zip(shifted, norms):
        hits = [j for j in range(DIM) if r[j] == mu]
        require(len(hits) == 1, "tie of dominant coordinates at a generic point")
        dominant.append(hits[0])
    require(sorted(dominant) == list(range(DIM)), "dominant coordinates of a reduced basis are not a permutation")
    require(len(set(norms)) == DIM, "successive minima exponents tie at a generic point")
    ranking = sorted(range(DIM), key=lambda k: norms[k])
    return tuple(dominant[k] for k in ranking), tuple(norms[k] for k in ranking)


def naive_reading(s, rows):
    """Dominant coordinates sorted by row norm, without any reducedness test."""
    shifted = [[s[j] + r[j] for j in range(DIM)] for r in rows]
    norms = [max(r) for r in shifted]
    dominant = [max(range(DIM), key=lambda j: r[j]) for r in shifted]
    ranking = sorted(range(DIM), key=lambda k: norms[k])
    return tuple(dominant[k] for k in ranking)


def integrate():
    units = unit_valuation_table()
    torus = PeriodTorus(units[:3])
    centers, _, _ = enumerate_torus_alcoves(torus)
    require(torus.index == 8 and len(centers) == 192, "affine Weyl alcove count")
    exponent = vandermonde_exponent()
    bases = [newton_valuation_rows(p, units) for p in permutations(range(DIM))]
    bound = max(spread(row) for rows in bases for row in rows)
    shifts = torus.points_with_spread_at_most(bound + max(spread(c) for c in centers))
    scaled_bases = [[[8*x for x in row] for row in rows] for rows in bases]
    counts = Counter()
    missing = 0
    naive_wrong = 0
    for center in centers:
        heights = [int(8*x) for x in center]
        require(all(x == 8*y for x, y in zip(heights, center)), "centroid grid")
        flags = set()
        untranslated = set()
        for _, delta in shifts:
            shifted = [x + 8*y for x, y in zip(heights, delta)]
            if spread(shifted) > 8*bound:
                continue
            for rows in scaled_bases:
                data = read_basis(shifted, rows, 8*exponent)
                if data is not None:
                    flags.add(data[0])
                    if not any(delta):
                        untranslated.add(data[0])
        require(len(flags) == 1, "uncovered alcove or contradictory reduced bases")
        flag = flags.pop()
        counts[flag] += 1
        missing += not untranslated
        naive_rows = [[8*k*x for x in units[0]] for k in range(DIM)]
        naive_wrong += naive_reading(heights, naive_rows) != flag
    require(missing > 0 and naive_wrong > 0, "untranslated and power-basis controls")
    require(len(counts) == 24 and sum(counts.values()) == 192, "probability mass")
    for flag, count in counts.items():
        positions = frozenset((flag.index(0) + 1, flag.index(1) + 1))
        expected = {
            (1, 2): 7, (3, 4): 7, (1, 3): 8,
            (2, 4): 8, (1, 4): 9, (2, 3): 9,
        }[tuple(sorted(positions))]
        require(count == expected, "probability for the indicated axes")
    print("Alcove counts:", sorted(Counter(counts.values()).items()),
          "identity:", Fraction(counts[(0, 1, 2, 3)], 192))
    print("Negative controls:", missing, "uncovered without translations;",
          naive_wrong, "wrong naive power-basis flags.")


if __name__ == "__main__":
    integrate()
