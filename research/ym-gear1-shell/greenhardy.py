"""Sharp Hardy comparison at the center of a unit face on the 4D lattice.
No optimizer or floating point is used. Run with Python 3.
"""

from itertools import product
from functools import lru_cache
from pathlib import Path
from math import isqrt
import lzma, json
from math import factorial, comb
from fractions import Fraction as Q


def heatbound(m):
    D = [(4, Q(1, 12)), (3, Q(1, 3)), (2, 1), (1, 2)] + [(0, 2)] * 3
    p = [{0: 1}]
    for j in range(m):
        w = {}
        for k in range(j + 1):
            for r, x in p[j - k].items():
                t = r + int(k == 0)
                w[t] = w.get(t, 0) + 2 * comb(j, k) * x
        p.append(w)

    def integ(d):
        def h(j):
            return factorial(j + 1) * Q(5, 2) ** (j + 2) * Q(1, 144)

        return h(d // 2) if d % 2 == 0 else (h(d // 2) + h(d // 2 + 1)) / 2

    return sum(
        comb(m, k) * D[k][1] * x * integ(r + D[k][0])
        for k in range(m + 1)
        for r, x in p[m - k].items()
    ) + sum(x * integ(r + 2) / 9 for r, x in p[m].items())


def require(p, why):
    if not p:
        raise ArithmeticError(why)


def heat():
    a, b = heatbound(0), heatbound(6)
    require(a < Q(".16") and b < 58000, "heat")
    require(64 * 58000 * Q(1, 285) + Q(".08") * 285**2 < 19600, "split")
    n = 20000
    require(
        8**6 + 15 * 8**5 + 65 * 8**4 + 90 * 8**3 + 31 * 8**2 + 8 < (n - 1) ** 2,
        "Poisson",
    )
    require(
        Q(19601) * 40 * Q(n, n - 1) ** 4 + 3 * n < Q(21, 50 * 12 * 16) * n**2, "far"
    )
    require(Q(n, n - 1) ** 2 <= 1 + Q(3, n) and n < 12**4, "denominator")
    print("thermal constants", a, b, "tail comparison PASS")


R = 16
SCALE = 10**16
T = Q("39.47842")
C = Q(".02538")


def shape(a, b, c, d):
    return tuple(sorted((abs(a), abs(b))) + sorted((abs(c), abs(d))))


def nbr(u):
    for j in range(4):
        for s in (-2, 2):
            t = list(u)
            t[j] += s
            yield shape(*t)


def square(v):
    return sum(x * x for x in v)


def body():
    side = 2 * R + 4
    return sorted(
        [
            (i, j, k, l)
            for j in range(1, side, 2)
            for i in range(1, j + 1, 2)
            for l in range(0, side, 2)
            for k in range(0, l + 1, 2)
            if i * i + j * j + k * k + l * l < 4 * R * R
        ],
        key=square,
    )


@lru_cache(None)
def radii(q):
    # t=1/s, r=sqrt(t), a=t^(1/8)
    t = Q(4, q)
    r = isqrt(4 * SCALE**2 // q)
    a = isqrt(isqrt(isqrt(4 * SCALE**8 // q)))
    require(
        r * r <= SCALE**2 * t < (r + 1) ** 2 and a**8 <= SCALE**8 * t < (a + 1) ** 8,
        "enclosure",
    )
    lo = r * (1 - 2 * t - Q(21 * (a + 1), 50 * SCALE))
    hi = (r + 1) * (1 - 2 * t - Q(21 * a, 50 * SCALE))
    return lo.__floor__(), hi.__ceil__()


def exterior(v):
    q = square(v)
    t = Q(4, q)
    p = Q(v[0] ** 2 + v[1] ** 2, q)
    m = Q(sum(x**4 for x in v), q * q)
    g = C * t * (1 + t * (2 * m + p - Q(3, 2)) - 30 * t * t)
    l, h = radii(q)
    return (SCALE * g).__floor__(), (SCALE * g).__ceil__(), l, h


def core():
    raw = Path(__file__).with_name("hg16half.xz").read_bytes()
    data = json.loads(lzma.decompress(raw))
    A = body()
    require(len(A) == len(data) == 6439, "body size")
    B = {v for x in A for v in nbr(x)} - set(A)
    require(len(B) == 1250, "edge")
    K = {}
    for v, (a, b) in zip(A, data):
        require(type(a) == type(b) == int, "integer")
        K[v] = a, a, b, b
    for x in B | {v for x in B for v in nbr(x)}:
        if x not in K:
            K[x] = exterior(x)
    for l, h, r, s in K.values():
        require(0 < l <= h and 0 < r <= s, "positive")
    for v in A + sorted(B):
        l, h, r, s = K[v]
        g = 8 * l - sum(K[u][1] for u in nbr(v))
        w = 8 * r - sum(K[u][3] for u in nbr(v))
        require(g > (SCALE // 4 if square(v) == 2 else 0), ("kernel", v, g))
        require(
            w * SCALE > T * h * s + (s * SCALE // 2 if square(v) == 2 else 0),
            ("barrier", v, w),
        )
    print("integer interior and interface PASS", len(A), len(B))


class Poly(dict):
    def __add__(self, other):
        y = Poly(self)
        for i, t in polynomial(other).items():
            y[i] = y.get(i, 0) + t
        return Poly({i: v for i, v in y.items() if v})

    __radd__ = __add__

    def __mul__(self, other):
        y = Poly()
        for (a, b), x in self.items():
            for (c, d), v in polynomial(other).items():
                k = (a + c, b + d)
                y[k] = y.get(k, 0) + x * v
        return y

    __rmul__ = __mul__

    def __neg__(self):
        return -1 * self

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return other + -self

    def __pow__(self, n):
        x = polynomial(1)
        for _ in range(n):
            x = x * self
        return x

    def divide(self, n):
        require(all(a >= n or v == 0 for (a, b), v in self.items()), "Taylor")
        return Poly({(a - n, b): v for (a, b), v in self.items() if v})

    def value(self, t, u):
        return sum(x * t**a * u**b for (a, b), x in self.items())


def polynomial(f):
    return f if isinstance(f, Poly) else Poly({(0, 0): f})


def prove(z, N=8):
    # tensor-product Bernstein coefficients on [0,1/225] x each subinterval
    a = max(i for i, j in z)
    b = max(j for i, j in z)
    for k in range(N):
        cols = [[Q(0)] * (b + 1) for _ in range(a + 1)]
        for (i, j), w in z.items():
            q = Q(w, 225**i * N**j)
            for m in range(j + 1):
                cols[i][m] += q * comb(j, m) * k ** (j - m)
        E = [
            [
                sum(cols[i][m] * Q(comb(l, i), comb(a, i)) for i in range(l + 1))
                for m in range(b + 1)
            ]
            for l in range(a + 1)
        ]
        for row in E:
            for r in range(b + 1):
                v = sum(row[m] * Q(comb(r, m), comb(b, m)) for m in range(r + 1))
                require(v > 0, ("Bernstein", k, v))


t = Poly({(1, 0): 1})
u = Poly({(0, 1): 1})


def kernel():
    d = (1 + t) ** 2 - 4 * t * u

    def num(a):
        return 2 * sum(
            comb(a, 2 * j) * (1 + t) ** (a - 2 * j) * (4 * t * u) ** j
            for j in range(a // 2 + 1)
        )

    def first(a):
        return 2 * a * (2 * (a + 1) * u - 1)

    def rem(a):
        return (num(a) - (2 + first(a) * t) * d**a).divide(2) * d ** (4 - a)

    third = (rem(1) - (32 * u**2 - 24 * u + 2) * d**4).divide(1)
    prove(Q(1, 4) * d**4 + t * rem(3))
    for x, q, off in product((0, 1), (u**2, u**2 + (1 - u) ** 2), (0, 1)):
        z = (1 - u) * (1 - 2 * x) * off
        expr = (
            third
            + 2 * (q - 2 * u + 1) * rem(4)
            + (4 * (u - 1) + z) * rem(3)
            + (Q(1, 2) + x) * rem(2)
        )
        prove(155 * d**4 - expr)
    require(4 * 155 < 30 * (24 - 1), "barrier")
    print("exterior source PASS")


def power(a):
    def rising(v, n):
        w = Q(1)
        for i in range(n):
            w *= v + i
        return w / factorial(n)

    def pair(h, upper):
        row = 0 * t
        for n, order in enumerate([2, 2, 0] if upper else [3, 1, 1]):
            row += (
                2
                * rising(a, 2 * n)
                * (4 * t * h) ** n
                * sum(rising(a + 2 * n, j) * (-t) ** j for j in range(order + 1))
            )
        if upper:
            row += Q(2 * 225, 221) * (4 * t * h) ** 3
        return row

    if a == Q(1, 2):
        s = pair(Q(1), True) + 3 * pair(Q(0), True) - 8
        prove((-t + 5 * t * t - s).divide(2), 1)
    else:
        s = 4 * pair(Q(1, 4), False) - 8
        goal = -Q(15, 16) * t - 4 * t * t if a == Q(5, 8) else 3 * t - 20 * t * t
        prove((s - goal).divide(2), 1)


def barrier():
    require(4 * Q("3.14159266") ** 2 < T, "rounding pi")
    for a in [Q(1, 2), Q(5, 8), Q(3, 2)]:
        power(a)
    require(Q(21, 50) / 2 == Q(".21") and 16**2 == R * R, "small")
    require(8 - 5 - 4 * Q(".21") - Q(40, 225) > Q("1.9"), "surplus")
    require(T * C < 1 + Q(21, 50 * 12 * 16) and Q(3, 2) * T * C < Q("1.9"), "cost")
    require(20000 < 12**4, "radius")
    require(1 - Q(21, 50) - Q(2, 225) > 0, "positive")
    print("exterior W PASS")


if __name__ == "__main__":
    core()
    heat()
    kernel()
    barrier()
    print("PASS Hardy inequality for a four-corner source")
