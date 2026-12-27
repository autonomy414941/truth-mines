"""Two-variable second derivatives. Coefficients are exact or outward intervals."""

from dataclasses import dataclass

from sympy import Rational, sqrt


@dataclass(frozen=True)
class Jet:
    x: object
    u: object = 0
    v: object = 0
    uu: object = 0
    uv: object = 0
    vv: object = 0

    def components(self):
        return self.x, self.u, self.v, self.uu, self.uv, self.vv

    def map(self, f):
        return Jet(*map(f, self.components()))

    def d(self, i):
        """First jet of a derivative. Coordinates 0,1,2 are Killing directions."""
        if i == 3:
            return Jet(self.u, self.uu, self.uv)
        if i == 4:
            return Jet(self.v, self.uv, self.vv)
        return ZERO

    def __add__(a, b):
        if isinstance(b, Jet):
            return Jet(*(x + y for x, y in zip(a.components(), b.components())))
        return Jet(a.x + b, a.u, a.v, a.uu, a.uv, a.vv)

    __radd__ = __add__

    def __neg__(a):
        return a.map(lambda x: -x)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        if not isinstance(b, Jet):
            return a.map(lambda x: x * b)
        return Jet(
            a.x * b.x,
            a.x * b.u + a.u * b.x,
            a.x * b.v + a.v * b.x,
            a.x * b.uu + 2 * a.u * b.u + a.uu * b.x,
            a.x * b.uv + a.u * b.v + a.v * b.u + a.uv * b.x,
            a.x * b.vv + 2 * a.v * b.v + a.vv * b.x,
        )

    __rmul__ = __mul__

    def chain(a, f, df, ddf):
        return Jet(
            f,
            df * a.u,
            df * a.v,
            df * a.uu + ddf * a.u**2,
            df * a.uv + ddf * a.u * a.v,
            df * a.vv + ddf * a.v**2,
        )

    def inverse(a):
        r = 1 / (Rational(a.x) if isinstance(a.x, int) else a.x)
        return a.chain(r, -(r**2), 2 * r**3)

    def root(a, radical=sqrt):
        r = radical(a.x)
        return a.chain(r, 1 / (2 * r), -1 / (4 * r**3))

    def __truediv__(a, b):
        if isinstance(b, int):
            b = Rational(b)
        return a * b.inverse() if isinstance(b, Jet) else a.map(lambda x: x / b)

    def __rtruediv__(a, b):
        return a.inverse() * b

    def __pow__(a, n):
        assert isinstance(n, int) and n > 0
        return a if n == 1 else a * a ** (n - 1)


ZERO = Jet(0)
axes = range(3)
base = (3, 4)
all5 = range(5)


def matrix(f, size=3):
    return [[f(i, j) for j in range(size)] for i in range(size)]


def compose(a, b):
    return matrix(lambda i, j: sum(a[i][k] * b[k][j] for k in range(len(b))), len(a))


def invert(a):
    def cof(i, j):
        p, q = (j + 1) % 3, (j + 2) % 3
        m, n = (i + 1) % 3, (i + 2) % 3
        return a[p][m] * a[q][n] - a[p][n] * a[q][m]

    adj = matrix(cof)
    det = sum(a[0][i] * adj[i][0] for i in axes)
    scale = det.inverse()
    return det, matrix(lambda i, j: adj[i][j] * scale)
