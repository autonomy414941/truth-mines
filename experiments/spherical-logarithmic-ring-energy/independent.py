#!/usr/bin/env python3
"""Exact verifier for regular latitude polygons ("rows") on the unit sphere S^2.

A row (n, t, r) is the n points with stereographic coordinates
    z_j = r * e(t + j/n),  j = 0..n-1,  e(x) = exp(2 pi i x),
with r >= 0 rational and t a rational phase in turns. All the points lie on one
circle of latitude. Points are lifted to R^3 by inverse stereographic projection
from the north pole. Every product is computed exactly in a cyclotomic field
Q(zeta_N) = Q[x]/(Phi_N), using Fractions only and no floats. Rows whose angles
are multiples of 1/6 turn are also recomputed in Q(sqrt(-3)) = Q(zeta_6), the
field of the hexagonal roots, as an independent check.

Notation: rows A = (n, t, r), B = (m, u, s); g = gcd(n, m), L = lcm(n, m);
a = r^n e(nt), b = s^m e(mu); rho = 2r / (1 + r^2), the Euclidean radius of
the latitude circle.
  cross  prod_{j,k} |P_j - Q_k|^2
           = 4^{nm} |r^L e(Lt) - s^L e(Lu)|^{2g} / ((1 + r^2)(1 + s^2))^{nm}
  cross  prod_{j,k} (z_j - w_k) = Res(x^n - a, x^m - b)
           = (-1)^{n+g} (a^{m/g} - b^{n/g})^g,   where a^{m/g} = r^L e(Lt)
  ring   prod_{j<k}  |P_j - P_k|^2 = n^n rho^{n(n-1)}           (unordered)
  ring   prod_{j!=k} |P_j - P_k|^2 = n^{2n} rho^{2n(n-1)}       (ordered)
  ring   prod_{k!=j} (z_j - z_k) = n z_j^{n-1};  prod_{j!=k} = (-1)^{n-1} n^n a^{n-1}
  ring   prod_{j<k} (z_j - z_k)^2 = disc(x^n - a) = (-1)^{n(n-1)/2} n^n (-a)^{n-1}
Negative controls (a wrong sign, a dropped or wrong phase, a halved exponent,
swapped or ignored gcd/lcm) run only where they provably differ from the true
value, and each one must be rejected.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import floor, gcd


class VerificationError(Exception):
    """Raised when an identity fails or a negative control is not rejected."""


POS, NEG = Counter(), Counter()
EIS_KEY = "independent Q(sqrt(-3)) recomputation agrees"
ZERO_KEY = "rows sharing a point give an exact zero product"
CTL_SIGN = "sign: '+' in place of '-' in r^L e(Lt) - s^L e(Lu)"
CTL_PHASE_DROP = "phase: relative phase dropped"
CTL_PHASE_GCD = "phase: e(g t) in place of e(L t)"
CTL_HALF = "exponent: halved, |D|^g in place of |D|^(2g)"
CTL_ORDERED = "exponent: ordered ring product vs unordered n^n rho^(n(n-1))"
CTL_RES_SIGN = "sign: (-1)^(n+g) dropped from the resultant"
CTL_DISC_SIGN = "sign: (-1)^(n(n-1)/2) dropped from the discriminant"
CTL_SWAP = "gcd/lcm swapped: |r^g - s^g|^(2L)"
CTL_COPRIME = "gcd ignored: coprime formula |r^(nm) - s^(nm)|^2"
CONTROLS = (CTL_SIGN, CTL_PHASE_DROP, CTL_PHASE_GCD, CTL_HALF, CTL_ORDERED,
            CTL_RES_SIGN, CTL_DISC_SIGN, CTL_SWAP, CTL_COPRIME)


def check(ok, msg):
    if not ok:
        raise VerificationError(msg)


def confirm(key, ok, ctx):
    check(ok, f"identity failed: {key} [{ctx}]")
    POS[key] += 1


def reject(key, matched, ctx):
    check(not matched, f"negative control not rejected: {key} [{ctx}]")
    NEG[key] += 1


def lcm(a, b):
    return a * b // gcd(a, b)


def frac(x):
    return x - floor(x)


# ------------------------------------------------------------------ fields
def _divexact(a, b):
    """Exact quotient of integer polynomials (coefficients low degree first), b monic."""
    a, db = list(a), len(b) - 1
    q = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        if c:
            q[i - db] = c
            for k in range(db + 1):
                a[i - db + k] -= c * b[k]
    check(not any(a), "cyclotomic division left a remainder")
    return q


@lru_cache(maxsize=None)
def cyclotomic(N):
    """Phi_N from x^N - 1 = prod_{d | N} Phi_d."""
    p = [-1] + [0] * (N - 1) + [1]
    for d in range(1, N):
        if N % d == 0:
            p = _divexact(p, cyclotomic(d))
    return tuple(p)


class Field:
    """Shared arithmetic. An element is a tuple of Fractions in a basis that starts with 1."""

    def const(self, q):
        return (F(q),) + (F(0),) * (self.d - 1)

    def add(self, x, y):
        return tuple(a + b for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple(a - b for a, b in zip(x, y))

    def scale(self, x, q):
        q = F(q)
        return tuple(a * q for a in x)

    def pow(self, x, e):
        out, base = self.one, x
        while e:
            if e & 1:
                out = self.mul(out, base)
            e >>= 1
            if e:
                base = self.mul(base, base)
        return out

    def prod(self, xs):
        out = self.one
        for x in xs:
            out = self.mul(out, x)
        return out

    def norm(self, x):
        return self.mul(x, self.conj(x))

    def rational(self, x, what):
        check(all(c == 0 for c in x[1:]), f"{what} is not rational in {self.name}")
        return x[0]


class Cyclotomic(Field):
    """Q(zeta_N) = Q[x]/(Phi_N), with zeta_N = x -> exp(2 pi i / N); basis 1, x, ..., x^(d-1)."""

    def __init__(self, N):
        self.N, self.phi, self.name = N, cyclotomic(N), f"Q(zeta_{N})"
        self.d = len(self.phi) - 1
        self.zero, self.one = (F(0),) * self.d, self.const(1)
        self.pw = [self.one]
        for _ in range(N):
            self.pw.append(self._reduce((F(0),) + self.pw[-1]))
        check(self.d == sum(1 for k in range(1, N + 1) if gcd(k, N) == 1),
              f"deg Phi_{N} != phi({N})")
        check(self.pw.pop() == self.one, f"zeta_{N}^{N} != 1")
        for p in range(2, N + 1):
            if N % p == 0 and all(p % q for q in range(2, p)):
                check(self.pw[N // p] != self.one, f"zeta_{N} is not primitive")

    def _reduce(self, c):
        c, d = list(c), self.d
        for i in range(len(c) - 1, d - 1, -1):
            if c[i]:
                t = c[i]
                for k in range(d + 1):
                    c[i - d + k] -= t * self.phi[k]
        return tuple(c[:d])

    def mul(self, x, y):
        c = [F(0)] * (2 * self.d - 1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    if b:
                        c[i + j] += a * b
        return self._reduce(c)

    def conj(self, x):
        out = self.zero
        for k, a in enumerate(x):
            if a:
                out = self.add(out, self.scale(self.pw[-k % self.N], a))
        return out

    def root(self, turns):
        k = F(turns) * self.N
        check(k.denominator == 1, f"e({turns}) is not in {self.name}")
        return self.pw[k.numerator % self.N]


class Eisenstein(Field):
    """Q(sqrt(-3)) as pairs (a, b) = a + b sqrt(-3); contains every 6th root of unity."""

    d, name = 2, "Q(sqrt(-3))"

    def __init__(self):
        self.zero, self.one = self.const(0), self.const(1)
        self.zeta6 = (F(1, 2), F(1, 2))  # exp(i pi / 3) = (1 + sqrt(-3)) / 2

    def mul(self, x, y):
        return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def conj(self, x):
        return (x[0], -x[1])

    def root(self, turns):
        k = F(turns) * 6
        check(k.denominator == 1, f"e({turns}) is not in {self.name}")
        return self.pow(self.zeta6, k.numerator % 6)


EIS = Eisenstein()
_FIELDS = {}


def field(N):
    if N not in _FIELDS:
        _FIELDS[N] = Cyclotomic(N)
    return _FIELDS[N]


def conductor(*rows):
    N = 1
    for n, t, _ in rows:
        N = lcm(N, lcm(n, t.denominator))
    return N


def hex_ok(row):
    n, t, _ = row
    return 6 % n == 0 and (6 * t).denominator == 1


def embed_eis(K, x):
    """Image of x in Q(zeta_N) with N | 6 inside Q(sqrt(-3)), mapping zeta_N to e(1/N)."""
    out = EIS.zero
    for k, c in enumerate(x):
        out = EIS.add(out, EIS.scale(EIS.root(F(k, K.N)), c))
    return out


# ---------------------------------------------------------------- geometry
def ring_points(K, row):
    n, t, r = row
    return [K.scale(K.root(t + F(j, n)), r) for j in range(n)]


def lift(K, z):
    """Inverse stereographic projection from the north pole, as (x + iy, height)."""
    s = K.rational(K.norm(z), "|z|^2")
    u, h = K.scale(z, 2 / (1 + s)), (s - 1) / (s + 1)
    confirm("lifted points lie on S^2", K.rational(K.norm(u), "|u|^2") + h * h == 1, K.name)
    return u, h


def chord2(K, p, q):
    """Squared Euclidean chord in R^3."""
    return K.add(K.norm(K.sub(p[0], q[0])), K.const((p[1] - q[1]) ** 2))


def ring_products(K, row):
    Z = ring_points(K, row)
    P, n = [lift(K, z) for z in Z], len(Z)
    U = K.prod(chord2(K, P[j], P[k]) for j in range(n) for k in range(j + 1, n))
    O = K.prod(chord2(K, P[j], P[k]) for j in range(n) for k in range(n) if k != j)
    return Z, U, O


def cross_products(K, A, B):
    Z, W = ring_points(K, A), ring_points(K, B)
    P, Q = [lift(K, z) for z in Z], [lift(K, w) for w in W]
    X = K.prod(chord2(K, p, q) for p in P for q in Q)
    R = K.prod(K.sub(z, w) for z in Z for w in W)
    return X, R


def fmt(row):
    n, t, r = row
    return f"(n={n}, t={t}, r={r})"


# ------------------------------------------------------------ verification
def verify_ring(A):
    n, t, r = A
    K = field(conductor(A))
    ctx = f"{fmt(A)} in {K.name}"
    Z, U, O = ring_products(K, A)
    a = K.scale(K.root(n * t), r ** n)
    S = K.one
    for j, z in enumerate(Z):
        confirm("ring points solve z^n = a", K.pow(z, n) == a, ctx)
        dj = K.prod(K.sub(z, w) for k, w in enumerate(Z) if k != j)
        confirm("prod_{k!=j} (z_j - z_k) = n z_j^(n-1)", dj == K.scale(K.pow(z, n - 1), n), ctx)
        S = K.mul(S, dj)
    confirm("ordered signed product = (-1)^(n-1) n^n a^(n-1)",
            S == K.scale(K.pow(a, n - 1), (-1) ** (n - 1) * n ** n), ctx)
    half = n * (n - 1) // 2
    disc = K.prod(K.pow(K.sub(Z[j], Z[k]), 2) for j in range(n) for k in range(j + 1, n))
    disc_pred = K.scale(K.pow(a, n - 1), (-1) ** (half + n - 1) * n ** n)
    confirm("prod_{j<k} (z_j - z_k)^2 = disc(x^n - a)", disc == disc_pred, ctx)
    rho = 2 * r / (1 + r * r)
    unordered = F(n) ** n * rho ** (2 * half)
    confirm("unordered ring chord^2 product = n^n rho^(n(n-1))", U == K.const(unordered), ctx)
    confirm("ordered ring chord^2 product = n^(2n) rho^(2n(n-1))", O == K.const(unordered ** 2), ctx)
    # O = unordered^2 equals unordered only if unordered is 0 or 1.
    if unordered not in (0, 1):
        reject(CTL_ORDERED, O == K.const(unordered), ctx)
    if half % 2 and disc_pred != K.zero:
        reject(CTL_DISC_SIGN, disc == K.scale(disc_pred, -1), ctx)
    if hex_ok(A):
        _, Ue, Oe = ring_products(EIS, A)
        confirm(EIS_KEY, embed_eis(K, U) == Ue and embed_eis(K, O) == Oe, ctx)


def verify_pair(A, B):
    (n, t, r), (m, u, s) = A, B
    g, L = gcd(n, m), lcm(n, m)
    K = field(conductor(A, B))
    ctx = f"{fmt(A)} x {fmt(B)} in {K.name}"
    X, R = cross_products(K, A, B)
    C = F(4) ** (n * m) / ((1 + r * r) * (1 + s * s)) ** (n * m)

    def predict(gexp, radexp, mult, sign, phased=True):
        ea = K.root(mult * t) if phased else K.one
        eb = K.root(mult * u) if phased else K.one
        D = K.add(K.scale(ea, r ** radexp), K.scale(eb, sign * s ** radexp))
        return K.scale(K.pow(K.norm(D), gexp), C)

    a, b = K.scale(K.root(n * t), r ** n), K.scale(K.root(m * u), s ** m)
    aL, bL = K.pow(a, m // g), K.pow(b, n // g)
    confirm("a^(m/g) = r^L e(Lt) and b^(n/g) = s^L e(Lu)",
            aL == K.scale(K.root(L * t), r ** L) and bL == K.scale(K.root(L * u), s ** L), ctx)
    res = K.scale(K.pow(K.sub(aL, bL), g), (-1) ** (n + g))
    confirm("prod (z_j - w_k) = (-1)^(n+g) (a^(m/g) - b^(n/g))^g", R == res, ctx)
    confirm("cross chord^2 product is real", K.conj(X) == X, ctx)
    confirm("cross chord^2 product = C |prod (z_j - w_k)|^2", X == K.scale(K.norm(R), C), ctx)
    confirm("cross chord^2 product = gcd/lcm prediction", X == predict(g, L, L, -1), ctx)
    if X == K.zero:
        POS[ZERO_KEY] += 1

    # Each control runs only where it provably differs from the true value
    # (r, s > 0):
    #  - |r^L e(x) - s^L e(y)|^2 and |r^L e(x) + s^L e(y)|^2 differ iff
    #    cos 2pi(x - y) != 0.
    #  - Changing a phase changes |D|^2 iff it changes the cosine.
    #  - M^(2g) = M^g iff M is 0 or 1.
    #  - With zero phases and r != s, f(k) = |r^k - s^k|^(1/k) is strictly
    #    increasing in k.
    M, d, pos = K.norm(K.sub(aL, bL)), t - u, r > 0 and s > 0
    if pos and frac(2 * L * d) != F(1, 2):
        reject(CTL_SIGN, X == predict(g, L, L, +1), ctx)
    if pos and frac(L * d) != 0:
        reject(CTL_PHASE_DROP, X == predict(g, L, L, -1, phased=False), ctx)
    if pos and frac((L - g) * d) != 0 and frac((L + g) * d) != 0:
        reject(CTL_PHASE_GCD, X == predict(g, L, g, -1), ctx)
    if M != K.zero and M != K.one:
        reject(CTL_HALF, K.mul(X, X) == K.scale(K.pow(M, g), C * C), ctx)
    if (n + g) % 2 and R != K.zero:
        reject(CTL_RES_SIGN, R == K.scale(res, -1), ctx)
    if pos and r != s and frac(t) == 0 and frac(u) == 0:
        if n != m:
            reject(CTL_SWAP, X == predict(L, g, g, -1), ctx)
        if g > 1:
            reject(CTL_COPRIME, X == predict(1, n * m, n * m, -1), ctx)
    if hex_ok(A) and hex_ok(B):
        Xe, Re = cross_products(EIS, A, B)
        confirm(EIS_KEY, embed_eis(K, X) == Xe and embed_eis(K, R) == Re, ctx)


KNOWN_PHI = {1: (-1, 1), 2: (1, 1), 3: (1, 1, 1), 4: (1, 0, 1), 5: (1, 1, 1, 1, 1),
             6: (1, -1, 1), 8: (1, 0, 0, 0, 1), 10: (1, -1, 1, -1, 1), 12: (1, 0, -1, 0, 1)}


def sanity():
    for N, p in KNOWN_PHI.items():
        confirm("cyclotomic polynomials match the known table", cyclotomic(N) == p, f"Phi_{N}")
    K6, K12 = field(6), field(12)
    root3 = K6.sub(K6.scale(K6.root(F(1, 6)), 2), K6.one)  # 2 zeta_6 - 1
    confirm("hexagonal field: (2 zeta_6 - 1)^2 = -3", K6.mul(root3, root3) == K6.const(-3), K6.name)
    i = K12.root(F(1, 4))
    sqrt3 = K12.add(K12.root(F(1, 12)), K12.root(F(-1, 12)))
    confirm("Q(zeta_12) contains i and sqrt(3)",
            K12.mul(i, i) == K12.const(-1) and K12.mul(sqrt3, sqrt3) == K12.const(3), K12.name)
    z6 = EIS.root(F(1, 6))
    confirm("zeta_6 in Q(sqrt(-3)) has order exactly 6",
            EIS.pow(z6, 6) == EIS.one and EIS.pow(z6, 3) == EIS.const(-1)
            and EIS.pow(z6, 2) != EIS.one, EIS.name)
    for N in (1, 2, 3, 6):
        K = field(N)
        for k in range(2 * N):
            confirm("Q(zeta_N) -> Q(sqrt(-3)) maps roots of unity correctly (N | 6)",
                    embed_eis(K, K.root(F(k, N))) == EIS.root(F(k, N)), f"N={N}, k={k}")


ROWS = [
    (1, F(0), F(0)),         # a single pole (z = 0)
    (1, F(1, 3), F(2, 3)),
    (2, F(1, 4), F(3)),
    (2, F(0), F(1)),         # an antipodal pair on the equator
    (2, F(1, 4), F(2)),      # shares points with (3, 1/12, 2) and (4, 0, 2)
    (3, F(1, 6), F(1, 2)),
    (3, F(1, 12), F(2)),
    (4, F(0), F(2)),
    (4, F(1, 8), F(7, 5)),
    (5, F(1, 10), F(3, 4)),
    (6, F(0), F(5, 3)),
    (6, F(1, 12), F(1, 3)),
]


def main():
    sanity()
    for A in ROWS:
        n, t, r = A
        check(isinstance(n, int) and n >= 1 and isinstance(t, F) and isinstance(r, F)
              and r >= 0 and (r > 0 or n == 1), f"invalid row {A}")
    check(len(set(ROWS)) == len(ROWS), "rows must be pairwise distinct")
    for A in ROWS:
        verify_ring(A)
    pairs = [(A, B) for i, A in enumerate(ROWS) for B in ROWS[i + 1:]]
    for A, B in pairs:
        verify_pair(A, B)

    pops = sorted({A[0] for A in ROWS})
    odd, even = [n for n in pops if n % 2], [n for n in pops if n % 2 == 0]
    gcds = sorted({gcd(A[0], B[0]) for A, B in pairs})
    lcms = sorted({lcm(A[0], B[0]) for A, B in pairs})
    check({1, 2, 3, 6} <= set(pops), "populations 1, 2, 3 and 6 are not all covered")
    check(bool(odd) and bool(even), "both odd and even polygons are required")
    check(1 in gcds and max(gcds) > 1, "both coprime and non-coprime pairs are required")
    for key in CONTROLS:
        check(NEG[key] > 0, f"negative control never exercised: {key}")
    for key in (EIS_KEY, ZERO_KEY):
        check(POS[key] > 0, f"check never exercised: {key}")

    print("Regular latitude polygons on S^2: exact verification (standard library only)")
    print(f"  rows {len(ROWS)}, populations n = {pops} (odd {odd}, even {even}), "
          f"rows with a phase {sum(1 for A in ROWS if A[1] != 0)}")
    print(f"  cross pairs {len(pairs)}, gcd values {gcds}, lcm values {lcms}")
    print(f"  fields: Q(zeta_N) for N = {sorted(_FIELDS)}, plus Q(sqrt(-3))")
    print("  positive checks:")
    for key, v in sorted(POS.items()):
        print(f"    {v:6d}  {key}")
    print("  negative controls (each one rejected):")
    for key in CONTROLS:
        print(f"    {NEG[key]:6d}  {key}")
    print(f"ALL CHECKS PASSED: {sum(POS.values())} identities, "
          f"{sum(NEG.values())} negative controls rejected")


if __name__ == "__main__":
    main()
