"""Exact independent replay of the two-dimensional rotation and translation tests.

The logarithmic endpoint is evaluated by a matrix exponential in the truncated
Taylor algebra, with outward-rounded Fraction intervals and a norm tail bound.
"""

import math
from fractions import Fraction as Fr
from functools import reduce

checks = 0


def check(name, ok):
    global checks
    if not ok:
        raise ArithmeticError(name)
    checks += 1


def mm(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def T(A):
    return [list(r) for r in zip(*A)]


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def lin(a, A, b, B):
    return [[a * u + b * v for u, v in zip(ra, rb)] for ra, rb in zip(A, B)]


def pyth(q):
    """(cos t, sin t) for t = 2 atan(q): an exact rational point on the unit circle."""
    denominator = 1 + q * q
    return (1 - q * q) / denominator, 2 * q / denominator


for hx, hy in ((Fr(3, 2), Fr(1)), (Fr(1, 3), Fr(5, 4))):            # hx = sqrt(x), hy = sqrt(y)
    x, y = hx * hx, hy * hy
    X, Xh = [[x, 0], [0, y]], [[hx, 0], [0, hy]]
    for q in (Fr(1, 7), Fr(2, 3), Fr(5, 2)):
        c, s = pyth(q)
        R = [[c, -s], [s, c]]
        Y = mm(mm(R, X), T(R))
        for p, P, u, v in ((1, Xh, x, y), (2, X, x * x, y * y)):     # P = X^{p/2}, u = x^p, v = y^p
            N = mm(mm(P, R), P)
            check(f"p={p}: ||N||_F^2 = u^2 + v^2 - (u-v)^2 sin^2 t",
                  sum(e * e for r in N for e in r) == u * u + v * v - (u - v) ** 2 * s * s)
            check(f"p={p}: det N = uv", N[0][0] * N[1][1] - N[0][1] * N[1][0] == u * v)
        D1 = x * x + y * y - tr(mm(mm(Xh, Y), Xh))   # tr(A+B)/2 = x^2+y^2; A^{1/4}B^{1/2}A^{1/4} = X^{1/2} Y X^{1/2}
        check("D_1^2 = (x - y)^2 sin^2 t", D1 == (x - y) ** 2 * s * s)
        check("D_1^2 = ||X - Y||_F^2 / 2", D1 == sum(e * e for r in lin(1, X, -1, Y) for e in r) / 2)
        M = mm(mm(X, mm(Y, Y)), X)                                    # A^{1/2} B A^{1/2} = X Y^2 X
        check("det(X Y^2 X) = (xy)^4", M[0][0] * M[1][1] - M[0][1] * M[1][0] == (x * y) ** 4)
        # 2x2 PSD M: (tr M^{1/2})^2 = tr M + 2 sqrt(det M), so F_2^2 = tr M + 2 (xy)^2.
        F2sq = tr(M) + 2 * (x * y) ** 2
        check("F_2^2 = (x^2+y^2)^2 - (x^2-y^2)^2 sin^2 t", F2sq == (x * x + y * y) ** 2 - (x * x - y * y) ** 2 * s * s)


xq, yq, prev = Fr(3), Fr(1), None
for s in (Fr(0), Fr(1, 2), Fr(3), Fr(40)):
    a, b = xq + s, yq + s
    c2 = (a * a - b * b) ** 2 / (2 * (a * a + b * b))
    check("exact: c_2(x+s, y+s) = (x-y)^2 - (x-y)^4 / (2((x+s)^2 + (y+s)^2))",
          c2 == (xq - yq) ** 2 - (xq - yq) ** 4 / (2 * (a * a + b * b)))
    if prev is not None:
        check("exact: c_2(x+s, y+s) strictly increases toward (x-y)^2", prev < c2 < (xq - yq) ** 2)
    prev = c2


SCALE = 1 << 200


def _dn(q):
    return Fr(math.floor(q * SCALE), SCALE)


def _up(q):
    return Fr(math.ceil(q * SCALE), SCALE)


class Iv:
    """Closed interval with outward rounding on the dyadic grid."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo, self.hi = Fr(lo), Fr(lo if hi is None else hi)

    @staticmethod
    def of(v):
        return v if isinstance(v, Iv) else Iv(v)

    def __add__(self, o):
        o = Iv.of(o)
        return Iv(_dn(self.lo + o.lo), _up(self.hi + o.hi))

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-Iv.of(o))

    def __rsub__(self, o):
        return Iv.of(o) - self

    def __mul__(self, o):
        o = Iv.of(o)
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(_dn(min(ps)), _up(max(ps)))

    __rmul__ = __mul__

    def mag(self):
        return max(-self.lo, self.hi)

    def width(self):
        return self.hi - self.lo

    def pad(self, r):
        return Iv(_dn(self.lo - r), _up(self.hi + r))

    def __contains__(self, q):
        return self.lo <= q <= self.hi

    def meets(self, o):
        return self.lo <= o.hi and o.lo <= self.hi


def ilog(r):
    """log r for rational r > 0: 2 sum_{k<N} z^{2k+1}/(2k+1), z = (r-1)/(r+1); remainder <= 2|z|^{2N+1}/((2N+1)(1-z^2))."""
    z = (Fr(r) - 1) / (Fr(r) + 1)
    # Exact powers allow the analytic tail to drop below the rounding grid.
    total, power, k = Iv(0), z, 0
    while True:
        total = total + power * Fr(2, 2 * k + 1)
        k += 1
        power = power * (z * z)
        rest = 2 * abs(power) / ((2 * k + 1) * (1 - z * z))
        if rest < Fr(1, 1 << 220):
            return total.pad(rest)


# A jet is the list of interval Taylor coefficients in theta, cut after len(jet) terms.
def jadd(a, b):
    return [u + v for u, v in zip(a, b)]


def jscale(a, q):
    return [u * q for u in a]


def jmul(a, b):
    return [sum((a[i] * b[k - i] for i in range(k + 1)), Iv(0)) for k in range(len(a))]


def jnorm(a):                          # l1 norm of coefficients: submultiplicative under truncated products
    return sum((u.mag() for u in a), Fr(0))


def jmatmul(A, B):
    return [[reduce(jadd, [jmul(A[i][k], B[k][j]) for k in range(len(B))]) for j in range(len(B[0]))]
            for i in range(len(A))]


def jexpm(M, tol=Fr(1, 1 << 160)):
    """exp of a jet matrix. ||M|| = max row sum of jet norms is submultiplicative.
    After the k-th Taylor term, every coefficient of every remainder entry is
    at most m^{k+1}/(k+1)! / (1 - m/(k+2)), where m = ||M|| and k + 2 > m."""
    n, K = len(M), len(M[0][0])
    m = max(sum(jnorm(e) for e in row) for row in M)
    term = [[[Iv(int(i == j and c == 0)) for c in range(K)] for j in range(n)] for i in range(n)]
    total, bound, k = term, Fr(1), 0
    while True:
        k += 1
        term = [[jscale(e, Fr(1, k)) for e in row] for row in jmatmul(term, M)]
        total = [[jadd(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(total, term)]
        bound = _up(bound * m / k)                                     # >= m^k / k!
        if k + 2 > m:
            rest = _up(bound * m / (k + 1) / (1 - m / (k + 2)))
            if rest < tol:
                return [[[u.pad(rest) for u in e] for e in row] for row in total]


def log_mean_H(la, lb, cj, sj):
    """(log A + log B)/2 with log A = diag(la, lb), log B = R log A R^T, R = [[cj, -sj], [sj, cj]]."""
    z = [Iv(0)] * len(cj)
    LA = [[[la] + z[1:], z], [z, [lb] + z[1:]]]
    ns = [-u for u in sj]
    LB = jmatmul(jmatmul([[cj, ns], [sj, cj]], LA), [[cj, sj], [ns, cj]])
    return [[jscale(jadd(a, b), Fr(1, 2)) for a, b in zip(ra, rb)] for ra, rb in zip(LA, LB)]


def jtrace(matrix):
    return jadd(matrix[0][0], matrix[1][1])


def iexp(value):
    return jexpm([[[value]]])[0][0][0]


EPS = Fr(1, 1 << 120)

for x, y in ((Fr(3), Fr(1)), (Fr(2), Fr(1, 3))):
    la, lb = ilog(x * x), ilog(y * y)
    logxy = (la - lb) * Fr(1, 2)                                   # L = (log x^2 - log y^2)/2
    c0 = (x * x - y * y) * logxy * Fr(1, 2)                        # c_0 = (x^2 - y^2) L / 2
    # theta-jet with cos = 1 - theta^2/2, sin = theta (exact through order 2). Since tr B = tr A,
    # D_0^2(theta) = tr A - tr exp H(theta), so c_0 = -[theta^2] tr exp H.
    trj = jtrace(jexpm(log_mean_H(la, lb, [Iv(1), Iv(0), Iv(Fr(-1, 2))], [Iv(0), Iv(1), Iv(0)])))
    c0_jet = -trj[2]
    check("theta^0: tr exp(log A) contains tr A", (x * x + y * y) in trj[0])
    check("theta^1 coefficient contains 0", 0 in trj[1])
    check("theta^2: certified jet coefficient meets (x^2 - y^2) L / 2",
          c0_jet.meets(c0) and max(c0_jet.width(), c0.width()) < EPS)
    c1, c2 = (x - y) ** 2, (x * x - y * y) ** 2 / (2 * (x * x + y * y))
    check("certified ordering c_0 > c_1 (flat) > c_2", c0_jet.lo > c1 > c2)
    for q in (Fr(1, 5), Fr(1, 2), Fr(3)):                          # finite angles t = 2 atan q
        c, s = pyth(q)
        A = [[x * x, 0], [0, y * y]]
        B = mm(mm([[c, -s], [s, c]], A), [[c, s], [-s, c]])
        check("A and B(t) do not commute", mm(A, B) != mm(B, A))
        F0 = jtrace(jexpm(log_mean_H(la, lb, [Iv(c)], [Iv(s)])))[0]
        closed = 2 * x * y * (iexp(logxy * c) + iexp(-(logxy * c))) * Fr(1, 2)
        check("tr exp[(log A + log B)/2] = 2xy cosh(L cos t), certified",
              F0.meets(closed) and max(F0.width(), closed.width()) < EPS)
        check("certified D_0^2(t) > D_1^2(t) = (x-y)^2 sin^2 t", (x * x + y * y - F0).lo > (x - y) ** 2 * s * s)

print(f"{checks} exact rational and interval tests passed.")
