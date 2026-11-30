"""Exact responses in Xu's counterexample, and why it needs about 2^127 vertices.

For a rooted graph X with root o and a signing s whose matrices
2 sqrt 2 I - A_s and 2 sqrt 2 I + A_s are positive definite, put
g_e = [(2 sqrt 2 I - e A_s)^{-1}]_oo and

    x(X, s) = (g_+ + g_-) / sqrt 2 = 4 [(8I - A_s^2)^{-1}]_oo.

Xu's argument (arXiv:2609.15591) needs three branches whose values of x,
minimised over signings, sum to more than 4.  A binary join of two branches
with x = 1 + 1/N gives at least 1 + 1/(N - 1).

The seed H_h is a triangle v0 v1 v2, a root o on v0, and binary trees of
height h hung from v1, v2 and o.  It has two switching classes.  The script
computes x(H_h) exactly, its limit 32/31, the number of joins the argument
needs for each h, and the order of the resulting graph.

    python3 xu_seed_response.py
"""
import math
from fractions import Fraction


class QSqrt2:
    """a + b sqrt 2 with rational a and b."""

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, o):
        o = lift(o)
        return QSqrt2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return QSqrt2(-self.a, -self.b)

    def __sub__(self, o):
        return self + -lift(o)

    def __rsub__(self, o):
        return lift(o) - self

    def __mul__(self, o):
        o = lift(o)
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = lift(o)
        norm = o.a * o.a - 2 * o.b * o.b
        return self * QSqrt2(o.a / norm, -o.b / norm)

    def __rtruediv__(self, o):
        return lift(o) / self

    def positive(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return a > 0 or b > 0
        if a <= 0 and b <= 0:
            return False
        return a * a > 2 * b * b if a > 0 else 2 * b * b > a * a

    def rational(self):
        assert self.b == 0
        return self.a


def lift(v):
    return v if isinstance(v, QSqrt2) else QSqrt2(v)


SQRT2 = QSqrt2(0, 1)
RHO = 2 * SQRT2


def tree_response(h):
    """g at the root of a complete binary tree of height h (the same for both signs)."""
    g = 1 / RHO
    for _ in range(h):
        g = 1 / (RHO - 2 * g)
    return g


def seed_x(p):
    """x of the seed whose three trees each have response p at their root."""
    total = QSqrt2(0)
    for t in (1, -1):  # triangle sign seen by e = +1; e = -1 sees -t
        a = RHO - p - t
        b = RHO - 2 / a
        c = RHO - p - 1 / b
        assert a.positive() and b.positive() and c.positive()
        total = total + 1 / c
    return (total / SQRT2).rational()


def joins_needed(x):
    """Fewest joins j with 3 (1 + 1/(N - j)) > 4, where x = 1 + 1/N; that is, j > N - 3."""
    n = 1 / (x - 1)
    return max(0, math.floor(n - 3) + 1)


def order(h, joins):
    """Xu's graph F with seeds of height h and the given number of joins."""
    seeds = 3 * 2 ** joins
    return seeds * (2 ** (h + 3) + 1) + 3 * 2 ** joins - 2


def main():
    for h in (0, 1, 2, 10, 62):
        x = seed_x(tree_response(h))
        print(f"h={h}: x(H_h) = {x} = {float(x):.9f}")
    print(f"limit h -> infinity: x = {seed_x(1 / SQRT2)}")
    first = next(h for h in range(200) if seed_x(tree_response(h)) > 1)
    print(f"x(H_h) > 1 first at h = {first}")
    best = None
    for h in range(first, 200):
        j = joins_needed(seed_x(tree_response(h)))
        size = order(h, j)
        if best is None or size < best[0]:
            best = (size, h, j)
    size, h, j = best
    j62 = joins_needed(seed_x(tree_response(62)))
    size62 = order(62, j62)
    print(f"Xu's choice: h=62, joins={j62}, order {size62} = 2^{math.log2(size62):.2f}")
    print(f"smallest order from this seed: h={h}, joins={j}, order {size} = 2^{math.log2(size):.2f}")
    print(f"difference: {size62 - size} = {(size62 - size) // 2 ** 59} * 2^59")


if __name__ == "__main__":
    main()
