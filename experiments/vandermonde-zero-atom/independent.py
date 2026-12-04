#!/usr/bin/env python3
"""Exact finite controls for circle Vandermonde log-det and zero-mass formulas.

Standard library only, exact rational arithmetic, no floating point, no
sampling, no files.  Every check raises RuntimeError on failure (safe under -O).

Conventions
  circle       [0, 1); the point x stands for e(x) = exp(2 pi i x)
  Vandermonde  V[m][p] = z_p ** m: K powers (rows) by P nodes (columns)
  Grams        column Gram V^*V (P x P), row Gram VV^* (K x K), aspect c = P / K
  zero masses  column and row refer to the limiting laws of V^*V and VV^*
  kernel       K(x, y) = log|e(x) - e(y)|; uniform energy: its double integral is 0
  phase law    mu = f dx + atoms; f affine with rational data on each piece

Sections
  1  det(V^*V / N) * N^N = prod_{p != q} |z_p - z_q|            (-N log N term)
  2  bins: E log det Gram = -N log N - sum_j k_j E[log chord in bin j]
     as a formal identity in cell-pair kernel integrals, modulo uniform energy
  3  finite sampling, Cauchy-Binet, interlacing, Vandermonde/DFT projectors
  4  column = 1 - I/c, row = 1 - I, I = integral of min(c f, 1), against an
     independent max-excess derivation over arc unions
  5  exact ranks of finite Vandermonde matrices against the zero-mass formulas
"""
from fractions import Fraction as Q
from itertools import combinations


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def rat(x):
    if type(x) is Q:
        return x
    require(type(x) is int, f"non-exact value {x!r}")
    return Q(x)


# ------------------------------------------------------------- exact algebra


class G:
    """Gaussian rational re + i*im."""

    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = rat(re), rat(im)

    @staticmethod
    def of(x):
        return x if isinstance(x, G) else G(x)

    def __add__(self, o):
        o = G.of(o)
        return G(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        o = G.of(o)
        return G(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return G.of(o) - self

    def __mul__(self, o):
        o = G.of(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = G.of(o)
        return self.re == o.re and self.im == o.im

    __hash__ = None

    def __bool__(self):
        return self.re != 0 or self.im != 0

    def conj(self):
        return G(self.re, -self.im)

    def norm(self):
        return self.re * self.re + self.im * self.im

    def inv(self):
        n = self.norm()
        require(n != 0, "division by zero")
        return G(self.re / n, -self.im / n)

    def __pow__(self, m):
        base = self
        if m < 0:
            require(self.norm() == 1, "negative power of a non-unit value")
            base, m = self.conj(), -m
        out = G(1)
        for _ in range(m):
            out = out * base
        return out


def eye(n):
    return [[G(int(i == j)) for j in range(n)] for i in range(n)]


def mmul(A, B):
    cols = list(zip(*B))
    return [[sum((a * b for a, b in zip(row, col)), G()) for col in cols] for row in A]


def adj(A):
    return [[x.conj() for x in col] for col in zip(*A)]


def madd(A, B, s=1):
    return [[x + y * s for x, y in zip(ra, rb)] for ra, rb in zip(A, B)]


def mscale(s, A):
    return [[x * s for x in row] for row in A]


def meq(A, B):
    return len(A) == len(B) and all(
        len(ra) == len(rb) and all(x == y for x, y in zip(ra, rb)) for ra, rb in zip(A, B))


def trace(A):
    return sum((A[i][i] for i in range(len(A))), G())


def column(vec):
    return [[x] for x in vec]


def echelon(A):
    """Forward elimination on a copy: (rank, signed product of pivots)."""
    M, rk, d = [r[:] for r in A], 0, G(1)
    for j in range(len(M[0])):
        p = next((i for i in range(rk, len(M)) if M[i][j]), None)
        if p is None:
            d = G()
            continue
        if p != rk:
            M[rk], M[p], d = M[p], M[rk], -d
        d = d * M[rk][j]
        inv = M[rk][j].inv()
        for i in range(rk + 1, len(M)):
            if M[i][j]:
                f = M[i][j] * inv
                M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk, d


def rank(A):
    return echelon(A)[0]


def det(A):
    require(len(A) == len(A[0]), "det needs a square matrix")
    return echelon(A)[1]


def inverse(A):
    n = len(A)
    M = [list(r) + e for r, e in zip(A, eye(n))]
    for j in range(n):
        p = next((i for i in range(j, n) if M[i][j]), None)
        require(p is not None, "singular matrix")
        M[j], M[p] = M[p], M[j]
        inv = M[j][j].inv()
        M[j] = [x * inv for x in M[j]]
        for i in range(n):
            if i != j and M[i][j]:
                f = M[i][j]
                M[i] = [x - f * y for x, y in zip(M[i], M[j])]
    return [r[n:] for r in M]


def circle_point(t):
    """Rational point (1 - t^2 + 2 i t) / (1 + t^2) on the unit circle."""
    t = rat(t)
    d = 1 + t * t
    z = G((1 - t * t) / d, 2 * t / d)
    require(z.norm() == 1, "node is off the unit circle")
    return z


def roots_of_unity(P):
    require(P in (1, 2, 4), "no Gaussian-rational DFT of this size")
    return [G(1), G(0, 1), G(-1), G(0, -1)][:: 4 // P]


def vandermonde(nodes, K):
    rows, cur = [], [G(1)] * len(nodes)
    for _ in range(K):
        rows.append(cur)
        cur = [x * z for x, z in zip(cur, nodes)]
    return rows


def pair_product(nodes):
    """prod over ordered distinct pairs |z_p - z_q| = prod_{p<q} |z_p - z_q|^2."""
    out = Q(1)
    for a, b in combinations(nodes, 2):
        out *= (a - b).norm()
    return out


T_NODES = [Q(0), Q(1, 2), Q(2), Q(-1, 3), Q(3, 2), Q(-2), Q(1, 5), Q(-3, 4)]


# ----------------------------------------------- 1. Gram normalisation


def check_gram_normalisation():
    for N in range(1, 6):
        nodes = [circle_point(t) for t in T_NODES[:N]]
        V = vandermonde(nodes, N)
        d = det(mscale(Q(1, N), mmul(adj(V), V)))
        prod = pair_product(nodes)
        require(d.im == 0 and d.re * Q(N) ** N == prod, f"Gram normalisation fails at N={N}")
        for e in (0, N - 1, 2 * N, -N):  # negative controls: other log N coefficients
            require(N == 1 or d.re * Q(N) ** e != prod, f"log N coefficient {-e} undetected")
    for N in (1, 2, 4):  # equispaced: Gram = I, so sum_{p != q} log|z_p - z_q| = N log N
        nodes = roots_of_unity(N)
        V = vandermonde(nodes, N)
        require(meq(mmul(adj(V), V), mscale(N, eye(N))), "DFT Gram is not N I")
        require(pair_product(nodes) == Q(N) ** N, "equispaced pair product is not N^N")
    return "log N coefficient is -N (N <= 5); equispaced pair energy is N log N"


# ----------------------------------- 2. bin pair-kernel identity (formal)


def pair_kernel_residual(sizes, lengths=None, weight=lambda k: k, ordered=True, log_coef=None):
    """Residual LHS - RHS over the symbols log N and J[u][v] = integral of K over
    cell u x cell v (C cells of length 1/C).
      LHS  -N log N + sum over ordered distinct point pairs E K(x_p, x_q)
      RHS  -N log N - sum_j w(k_j) E K(x, x'),  x, x' iid uniform in bin j
    Bin j holds k_j = sizes[j] iid uniform points on lengths[j] consecutive cells.
    The proposed model is lengths = sizes and w(k) = k."""
    lengths = list(sizes if lengths is None else lengths)
    N, C = sum(sizes), sum(lengths)
    cells, start = [], 0
    for L in lengths:
        cells.append(range(start, start + L))
        start += L
    owner = [j for j, k in enumerate(sizes) for _ in range(k)]
    J = [[Q(0)] * C for _ in range(C)]
    counts = {}
    for p in range(N):
        for q in range(N):
            if p == q or (q < p and not ordered):
                continue
            j, l = owner[p], owner[q]
            counts[j, l] = counts.get((j, l), 0) + 1
            w = Q(C * C, lengths[j] * lengths[l])  # P(x_p in u) P(x_q in v) / |u x v|
            for u in cells[j]:
                for v in cells[l]:
                    J[u][v] += w
    for j, k in enumerate(sizes):
        w = Q(weight(k)) * Q(C * C, lengths[j] ** 2)
        for u in cells[j]:
            for v in cells[j]:
                J[u][v] += w  # subtracting the RHS term -w(k_j) E_j
    log_res = -N - (-N if log_coef is None else log_coef)
    mass = sum((x for row in J for x in row), Q(0)) / (C * C)
    return log_res, J, counts, mass


def uniform_multiple(res):
    """(True, lam) iff the residual is lam * sum(J) = lam * uniform energy = 0."""
    log_res, J = res[0], res[1]
    lam = J[0][0]
    return log_res == 0 and all(x == lam for row in J for x in row), lam


BIN_CASES = [(1,), (4,), (1, 1, 1), (2, 2), (1, 2, 3), (3, 1, 2, 2), (5, 1)]
BIN_MISTAKES = [
    ("unordered pairs", lambda s: dict(ordered=False)),
    ("weight 1 per bin", lambda s: dict(weight=lambda k: 1)),
    ("weight k(k-1) per bin", lambda s: dict(weight=lambda k: k * (k - 1))),
    ("weight k^2 per bin", lambda s: dict(weight=lambda k: k * k)),
    ("equal-length bins", lambda s: dict(lengths=[1] * len(s))),
    ("log N coefficient -2N", lambda s: dict(log_coef=-2 * sum(s))),
]


def check_bin_identity():
    for sizes in BIN_CASES:
        require(all(type(k) is int and k > 0 for k in sizes), "bin sizes must be positive integers")
        N = sum(sizes)
        res = pair_kernel_residual(sizes)
        counts = res[2]
        for j, kj in enumerate(sizes):  # enumerated pair counts vs closed form
            for l, kl in enumerate(sizes):
                want = kj * kl - (kj if j == l else 0)
                require(counts.get((j, l), 0) == want, f"pair count ({j},{l}) wrong for {sizes}")
        require(sum(counts.values()) == N * (N - 1), "ordered distinct pairs do not total N(N-1)")
        ok, lam = uniform_multiple(res)
        require(ok and lam == N * N, f"identity fails modulo uniform energy for {sizes}")
        require(res[3] == N * N, "probability weights do not total N(N-1) + N")
        require(lam != 0, "residual vanishes without the uniform-energy cancellation")
    for name, make in BIN_MISTAKES:
        require(any(not uniform_multiple(pair_kernel_residual(s, **make(s)))[0] for s in BIN_CASES),
                f"mistaken energy formula undetected: {name}")
    return (f"{len(BIN_CASES)} layouts, residual = N^2 * uniform energy; "
            f"{len(BIN_MISTAKES) + 1} mistaken forms caught")


# ------------------------------- 3. sampling, interlacing, projectors


def check_sampling():
    nodes = [circle_point(t) for t in T_NODES[:5]]
    P = len(nodes)
    for K in range(1, P + 2):
        V = vandermonde(nodes, K)
        row = mmul(V, adj(V))
        acc = [[G()] * K for _ in range(K)]
        for p in range(P):  # sampling: the row Gram is a sum of node contributions
            v = column([r[p] for r in V])
            acc = madd(acc, mmul(v, adj(v)))
        require(meq(acc, row), "row Gram is not the sum of node contributions")
        cb = sum((pair_product(S) for S in combinations(nodes, K)), Q(0))
        require(det(row) == cb, f"Cauchy-Binet sampling identity fails at K={K}")
        if K <= P:
            for S in combinations(nodes, K):
                require(det(vandermonde(list(S), K)).norm() == pair_product(S),
                        "Vandermonde determinant formula fails")
        if 1 < K < P:  # negative control: all-pairs product instead of subset sum
            require(det(row) != pair_product(nodes), "all-pairs determinant undetected")
    return "row Gram = sum of node terms; Cauchy-Binet and |det V_S|^2 exact"


def charpoly(A):
    """det(x I - A) by Faddeev-LeVerrier, low -> high; real for Hermitian A."""
    n = len(A)
    c = [G()] * n + [G(1)]
    M = [[G()] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = madd(mmul(A, M), mscale(c[n - k + 1], eye(n)))
        c[n - k] = -trace(mmul(A, M)) * Q(1, k)
    require(all(x.im == 0 for x in c), "Hermitian characteristic polynomial is not real")
    return [x.re for x in c]


def taylor_shift(p, t):
    q, n = list(p), len(p) - 1
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            q[j] += t * q[j + 1]
    return q


def eig_counts(p, t):
    """(#roots < t, #roots <= t) of a real-rooted p; Descartes' rule is exact here."""
    q = taylor_shift(p, t)
    at = next(i for i, x in enumerate(q) if x != 0)
    nz = [x for x in q if x != 0]
    above = sum(1 for u, v in zip(nz, nz[1:]) if (u > 0) != (v > 0))
    n = len(q) - 1
    return n - above - at, n - above


def grid(lo, hi, step=Q(1, 8)):
    out, t = [], Q(lo)
    while t <= hi:
        out.append(t)
        t += step
    return out


def check_interlacing():
    nodes = [circle_point(t) for t in T_NODES[:5]]
    K, P = 3, len(nodes)
    V = vandermonde(nodes, K)
    # dropping a node = principal submatrix of the column Gram
    A = mmul(adj(V), V)
    B = [r[:-1] for r in A[:-1]]
    pa, pb = charpoly(A), charpoly(B)
    top = trace(A).re + 1
    require(eig_counts(pa, Q(-1)) == (0, 0) and eig_counts(pa, top) == (P, P),
            "column Gram spectrum outside [0, trace]")
    require(eig_counts(pa, Q(0)) == (0, P - K), "column Gram must have P - K zero eigenvalues")
    for t in grid(-1, top):
        (a0, a1), (b0, b1) = eig_counts(pa, t), eig_counts(pb, t)
        require(a0 - 1 <= b0 <= a0 and a1 - 1 <= b1 <= a1, f"Cauchy interlacing fails at t={t}")
    # adding a node = rank-one update of the row Gram
    V0 = vandermonde(nodes[:-1], K)
    v = column([r[-1] for r in V])
    R0, vv = mmul(V0, adj(V0)), mmul(v, adj(v))
    R1, Rm = madd(R0, vv), madd(R0, vv, -1)
    require(meq(R1, mmul(V, adj(V))), "rank-one update is not the enlarged row Gram")
    p0, p1, pm = charpoly(R0), charpoly(R1), charpoly(Rm)
    caught = False
    for t in grid(-K - 1, trace(R1).re + 1):
        n0, n1, nm = (eig_counts(p, t)[0] for p in (p0, p1, pm))
        require(n1 <= n0 <= n1 + 1, f"rank-one update interlacing fails at t={t}")
        caught = caught or not (nm <= n0 <= nm + 1)
    require(caught, "negative control: a rank-one downdate passed the update test")
    return "node deletion and node addition interlace; downdate control caught"


def is_projector(Pi, r):
    return meq(mmul(Pi, Pi), Pi) and meq(adj(Pi), Pi) and trace(Pi) == r


def check_projectors():
    nodes = [circle_point(t) for t in T_NODES[:4]]
    P = len(nodes)
    for K in range(1, 2 * P + 1):
        V = vandermonde(nodes, K)
        if K <= P:  # onto the row space of V, acting on C^P
            Pi = mmul(mmul(adj(V), inverse(mmul(V, adj(V)))), V)
            require(is_projector(Pi, K) and meq(mmul(Pi, adj(V)), adj(V)),
                    f"row-space projector fails at K={K}")
        if K >= P:  # onto the column space of V, acting on C^K
            Pi = mmul(mmul(V, inverse(mmul(adj(V), V))), adj(V))
            require(is_projector(Pi, P) and meq(mmul(Pi, V), V),
                    f"column-space projector fails at K={K}")
    for P in (1, 2, 4):
        nodes = roots_of_unity(P)
        for m in range(-2 * P - 1, 2 * P + 2):  # aliasing: sum_p z_p^m = P [P | m]
            require(sum((z ** m for z in nodes), G()) == (P if m % P == 0 else 0),
                    f"aliasing identity fails at P={P}, m={m}")
        for K in range(1, P + 1):
            V = vandermonde(nodes, K)
            require(meq(mmul(V, adj(V)), mscale(P, eye(K))), "DFT rows are not orthogonal")
            Pi = mscale(Q(1, P), mmul(adj(V), V))  # Dirichlet-kernel projector
            require(is_projector(Pi, K) and all(Pi[i][i] == Q(K, P) for i in range(P)),
                    "DFT projector or leverage K/P fails")
            require(meq(Pi, mmul(mmul(adj(V), inverse(mmul(V, adj(V)))), V)),
                    "DFT projector differs from the general formula")
            if K < P:  # negative control: normalising by K instead of P
                require(not is_projector(mscale(Q(1, K), mmul(adj(V), V)), K),
                        "wrong projector normalisation undetected")
        V = vandermonde(nodes, 2 * P)
        require(meq(mmul(adj(V), V), mscale(2 * P, eye(P))), "oversampled DFT columns not orthogonal")
    return "general and DFT projectors idempotent, Hermitian, trace = rank"


# ------------------------------------------------------- 4. zero masses


class Law:
    """mu = f dx + atoms on [0, 1); pieces (a, b, f(a+), f(b-)), f affine on each."""

    def __init__(self, name, pieces, atoms=()):
        self.name = name
        self.pieces = [tuple(rat(v) for v in p) for p in pieces]
        self.atoms = [(rat(x), rat(m)) for x, m in atoms]
        prev = Q(0)
        for a, b, fa, fb in self.pieces:
            require(a == prev and a < b and fa >= 0 and fb >= 0, f"{name}: bad piece")
            prev = b
        require(prev == 1, f"{name}: pieces must tile [0, 1)")
        require(all(0 <= x < 1 and m > 0 for x, m in self.atoms), f"{name}: bad atom")
        require(len({x for x, _ in self.atoms}) == len(self.atoms), f"{name}: repeated atom")
        self.singular = sum((m for _, m in self.atoms), Q(0))
        require(self.ac_mass(Q(0), Q(1)) + self.singular == 1, f"{name}: total mass is not 1")

    def ac_mass(self, s, t):
        """Integral of f over [s, t], 0 <= s <= t <= 1."""
        total = Q(0)
        for a, b, fa, fb in self.pieces:
            lo, hi = max(a, s), min(b, t)
            if lo < hi:
                f_lo = fa + (fb - fa) * (lo - a) / (b - a)
                f_hi = fa + (fb - fa) * (hi - a) / (b - a)
                total += (hi - lo) * (f_lo + f_hi) / 2
        return total

    def arc(self, s, length, closed):
        """mu of the arc from s with the given length (0 <= length <= 1)."""
        end = s + length
        mass = self.ac_mass(s, min(end, Q(1))) + (self.ac_mass(Q(0), end - 1) if end > 1 else 0)
        for x, m in self.atoms:
            d = (x - s) % 1
            if (d <= length) if closed else (0 < d < length):
                mass += m
        return mass


LAWS = [
    Law("uniform", [(0, 1, 1, 1)]),
    Law("half arc", [(0, Q(1, 2), 2, 2), (Q(1, 2), 1, 0, 0)]),
    Law("pure atomic", [(0, 1, 0, 0)], [(0, Q(1, 2)), (Q(1, 3), Q(1, 3)), (Q(3, 4), Q(1, 6))]),
    Law("mixed", [(0, Q(1, 4), 1, 1), (Q(1, 4), Q(1, 2), 0, 2), (Q(1, 2), 1, Q(1, 2), Q(1, 2))],
        [(Q(1, 8), Q(1, 8)), (Q(3, 4), Q(1, 8))]),
    Law("tent", [(0, Q(1, 2), 0, 2), (Q(1, 2), 1, 2, 0)]),
    Law("spike + atom", [(0, Q(1, 8), 4, 4), (Q(1, 8), 1, 0, 0)], [(Q(1, 2), Q(1, 2))]),
    Law("atom dust + half density", [(0, 1, Q(1, 2), Q(1, 2))],
        [(0, Q(1, 8)), (Q(2, 9), Q(1, 8)), (Q(2, 3), Q(1, 8)), (Q(8, 9), Q(1, 8))]),
]
ASPECTS = [Q(1, 4), Q(1, 2), Q(2, 3), Q(1), Q(3, 2), Q(2), Q(3)]


def integral_min_one(a, b, ga, gb):
    """Integral over [a, b] of min(g, 1), g affine with g(a) = ga, g(b) = gb."""
    if ga <= 1 and gb <= 1:
        return (b - a) * (ga + gb) / 2
    if ga >= 1 and gb >= 1:
        return b - a
    r = a + (1 - ga) * (b - a) / (gb - ga)
    return integral_min_one(a, r, ga, Q(1)) + integral_min_one(r, b, Q(1), gb)


def integral_min(law, scale, shift=0):
    """Integral of min(scale * (f + shift), 1) over the circle."""
    return sum((integral_min_one(a, b, scale * (fa + shift), scale * (fb + shift))
                for a, b, fa, fb in law.pieces), Q(0))


def proposed(law, c):
    """Proposed zero masses: column = 1 - I/c, row = 1 - I, I = integral min(c f, 1)."""
    I = integral_min(law, c)
    return 1 - I / c, 1 - I, I


def mistaken_formulas(law, c):
    """Plausible wrong closed forms; each must disagree with max excess somewhere."""
    I = integral_min(law, c)
    I_fc = c * integral_min(law, 1 / c)          # integral of min(f, c)
    I_smear = integral_min(law, c, law.singular)  # singular mass spread as density
    I_inv = integral_min(law, 1 / c)              # aspect inverted
    U = min(c, Q(1))
    return {
        "column and row swapped": (1 - I, 1 - I / c),
        "uniform-law I = min(c, 1)": (1 - U / c, 1 - U),
        "I = integral of min(f, c)": (1 - I_fc / c, 1 - I_fc),
        "singular part smeared into f": (1 - I_smear / c, 1 - I_smear),
        "aspect inverted": (1 - c * I_inv, 1 - I_inv),
    }


def cyclic_pairs(xs):
    return list(zip(xs, xs[1:] + [xs[0] + 1]))


def cut_points(law, c):
    """Breakpoints, atoms and the points where f - 1/c changes sign in a piece."""
    h = 1 / c
    cuts = {a for a, _, _, _ in law.pieces} | {x for x, _ in law.atoms}
    for a, b, fa, fb in law.pieces:
        if (fa - h) * (fb - h) < 0:
            cuts.add(a + (h - fa) * (b - a) / (fb - fa))
    return sorted(cuts)


def best_union(values):
    """Brute-force max over all unions of cells (empty union = 0)."""
    require(len(values) <= 16, "too many cells for brute force")
    sums, best = [Q(0)] * (1 << len(values)), Q(0)
    for mask in range(1, 1 << len(values)):
        low = (mask & -mask).bit_length() - 1
        sums[mask] = sums[mask & (mask - 1)] + values[low]
        best = max(best, sums[mask])
    return best


def max_excess(law, c, refine=False, with_atoms=True):
    """Independent derivation as maximal excess over arc unions:
         column = sup over closed unions B of mu(B) - |B| / c
         row    = sup over open unions A of |A| - c mu(A)
    Cells: open arcs between cut points (f - 1/c keeps one sign on each) and
    degenerate closed arcs {x} at atoms (limits of shrinking arcs)."""
    cuts = cut_points(law, c)
    if refine:
        cuts = sorted(set(cuts) | {((x + y) / 2) % 1 for x, y in cyclic_pairs(cuts)})
    col, row = [], []
    for s, y in cyclic_pairs(cuts):
        mu = law.arc(s, y - s, closed=False)
        col.append(mu - (y - s) / c)
        row.append((y - s) - c * mu)
    if with_atoms:
        for x, _ in law.atoms:
            mu = law.arc(x, Q(0), closed=True)
            col.append(mu)
            row.append(-c * mu)
    return best_union(col), best_union(row)


def arc_union_table(law):
    """(closed mass, open mass, length) of every union of at most two disjoint arcs
    with endpoints on sixths, breakpoints and atoms (degenerate arcs included)."""
    pts = sorted({Q(i, 6) for i in range(6)} | {a for a, _, _, _ in law.pieces}
                 | {x for x, _ in law.atoms})
    n, memo = len(pts), {}

    def arc(i, j):  # from unrolled position i forward to j, i <= j < i + n
        key = (i % n, j - i)
        if key not in memo:
            s = pts[i % n]
            L = pts[j % n] + j // n - (s + i // n)
            memo[key] = (law.arc(s, L, True), law.arc(s, L, False), L)
        return memo[key]

    table = []
    for i in range(n):
        for j in range(i, i + n):
            a = arc(i, j)
            table.append(a)
            for k in range(j + 1, i + n):
                for l in range(k, i + n):
                    table.append(tuple(x + y for x, y in zip(a, arc(k, l))))
    return table


def fattened_excess(law, c, d):
    """Excess of a genuine arc union: positive-excess cells plus [x - d, x + d] at atoms."""
    fat = [((x - d) % 1, 2 * d) for x, _ in law.atoms]
    cuts = sorted(set(cut_points(law, c)) | {s for s, _ in fat} | {(s + L) % 1 for s, L in fat})
    total = law.singular  # every atom lies inside its fattened arc
    for s, y in cyclic_pairs(cuts):
        L, mid = y - s, ((s + y) / 2) % 1
        e = law.arc(s, L, closed=False) - L / c
        if e > 0 or any((mid - a) % 1 < La for a, La in fat):
            total += e
    return total


def hand_values(law, c):
    if law.name == "uniform":
        return max(Q(0), 1 - 1 / c), max(Q(0), 1 - c)
    if law.name == "half arc":
        return max(Q(0), 1 - 1 / (2 * c)), max(Q(1, 2), 1 - c)
    if law.name == "pure atomic":
        return Q(1), Q(1)
    return None


def check_zero_masses():
    dropped = "column over open arcs (atoms dropped)"
    caught = dict.fromkeys(mistaken_formulas(LAWS[0], Q(1)), False)
    caught[dropped] = False
    cases = hand = 0
    for law in LAWS:
        table = arc_union_table(law)
        for c in ASPECTS:
            col, row, _ = proposed(law, c)
            got = max_excess(law, c)
            tag = f"{law.name}, c={c}"
            require((col, row) == got, f"{tag}: closed form {(col, row)} != max excess {got}")
            require(max_excess(law, c, refine=True) == got, f"{tag}: refining cells changes the sup")
            require(0 <= col <= 1 and 0 <= row <= 1 and 1 - row == c * (1 - col),
                    f"{tag}: rank balance K(1 - row) = P(1 - column) fails")
            require(all(cm - L / c <= col and L - c * om <= row for cm, om, L in table),
                    f"{tag}: an explicit arc union beats the supremum")
            for d in (Q(1, 50), Q(1, 5000)):
                ex = fattened_excess(law, c, d)
                require(col - 2 * d * len(law.atoms) / c <= ex <= col,
                        f"{tag}: shrinking arcs do not approach the supremum")
            ref = hand_values(law, c)
            if ref is not None:
                require(ref == (col, row), f"{tag}: hand-derived value {ref} differs")
                hand += 1
            for name, val in mistaken_formulas(law, c).items():
                caught[name] = caught[name] or val != got
            caught[dropped] = caught[dropped] or max_excess(law, c, with_atoms=False)[0] != col
            cases += 1
    missed = [k for k, v in caught.items() if not v]
    require(not missed, f"mistaken mass formulas undetected: {missed}")
    for c in ASPECTS:  # uniform alone cannot separate min(f, c) from min(c f, 1)
        require(mistaken_formulas(LAWS[0], c)["I = integral of min(f, c)"] == proposed(LAWS[0], c)[:2],
                "uniform control unexpectedly separates min(f, c)")
    return f"{cases} (law, aspect) cases, {hand} hand values, {len(caught)} mistaken forms caught"


# ---------------------------------------------------- 5. finite ranks


def check_finite_ranks():
    uniform, atomic = LAWS[0], LAWS[2]
    half_atom = Law("half density + atom", [(0, 1, Q(1, 2), Q(1, 2))], [(0, Q(1, 2))])
    for P in range(1, 7):  # distinct nodes: exact match with the uniform law
        nodes = [circle_point(t) for t in T_NODES[:P]]
        for K in range(1, 7):
            V = vandermonde(nodes, K)
            r = rank(V)
            require(r == min(P, K) == rank(mmul(adj(V), V)) == rank(mmul(V, adj(V))),
                    f"distinct-node rank wrong at P={P}, K={K}")
            col, row, _ = proposed(uniform, Q(P, K))
            require((1 - Q(r, P), 1 - Q(r, K)) == (col, row), f"uniform zero fractions differ at P={P}, K={K}")
    for P in (3, 6, 9):  # three repeated positions (only multiplicities matter for rank)
        nodes = [circle_point(T_NODES[p % 3]) for p in range(P)]
        for K in (2, 4, 8):
            r = rank(vandermonde(nodes, K))
            col, row, _ = proposed(atomic, Q(P, K))
            require(r == min(3, K) and 0 <= col - (1 - Q(r, P)) <= Q(3, P)
                    and 0 <= row - (1 - Q(r, K)) <= Q(3, K), f"atomic control fails at P={P}, K={K}")
    for P in (2, 4, 6, 8):  # half on distinct nodes, half on the atom e(0) = 1
        nodes = [circle_point(t) for t in T_NODES[1:1 + P // 2]] + [circle_point(0)] * (P // 2)
        for K in range(1, 9):
            r = rank(vandermonde(nodes, K))
            col, row, _ = proposed(half_atom, Q(P, K))
            require(r == min(P // 2 + 1, K) and abs(col - (1 - Q(r, P))) <= Q(1, P)
                    and abs(row - (1 - Q(r, K))) <= Q(1, K), f"mixed control fails at P={P}, K={K}")
    return "uniform exact; atomic errors at most 3/P, 3/K; mixed errors at most 1/P, 1/K"


def main():
    sections = [
        ("Gram normalisation", check_gram_normalisation),
        ("bin pair-kernel identity", check_bin_identity),
        ("finite sampling", check_sampling),
        ("interlacing", check_interlacing),
        ("Vandermonde/DFT projectors", check_projectors),
        ("zero masses", check_zero_masses),
        ("finite ranks", check_finite_ranks),
    ]
    for name, run in sections:
        print(f"ok  {name}: {run()}")
    print("all exact checks passed")


if __name__ == "__main__":
    main()
