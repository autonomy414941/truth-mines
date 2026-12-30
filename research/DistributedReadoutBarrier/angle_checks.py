"""Exact finite tests for the optimal sign-corner comparison.

A is one. The unsquared angular conditions determine a positive real
root of a quartic in x. Rational interval signs certify existence,
leading minors certify an interior positive block, and two identities
modulo the quartic certify a zero two-by-two Schur complement. This
checks the extremal eigenvalue directly, without a numerical eigensolver.
"""

from fractions import Fraction as F
from math import asin, atan, pi, sin, sqrt, tan


class Poly:
    """Rational polynomials of small degree, optionally reduced modulo f."""
    modulus = None

    def __init__(self, value=0):
        if isinstance(value, Poly):
            self.v = value.v
            return
        a = [F(q) for q in value] if isinstance(value, list) else [F(value)]
        m = self.modulus
        if m:
            while len(a) >= len(m):
                z = a[-1] / m[-1]
                for i in range(1, len(m)+1):
                    a[-i] -= z*m[-i]
                assert not a.pop()
        while a and not a[-1]:
            a.pop()
        self.v = tuple(a)

    def __add__(self, b):
        b = Poly(b).v
        c = [F(0)] * max(len(self.v), len(b))
        for p in (self.v, b):
            for i, v in enumerate(p):
                c[i] += v
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly([-v for v in self.v])

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        b = Poly(b).v
        if not b or not self.v:
            return Poly()
        c = [F(0)] * (len(b)+len(self.v)-1)
        for i, a in enumerate(self.v):
            for j, t in enumerate(b):
                c[i+j] += a*t
        return Poly(c)

    __rmul__ = __mul__

    def at(self, x):
        v = F(0)
        for c in reversed(self.v):
            v = v*x+c
        return v


def seed(d):
    # This floating-point search only proposes the rational number s.
    # All of the subsequent checks are exact.
    x = .9
    lo, hi = 0., pi/d
    for _ in range(55):
        a = (lo+hi)/2
        p = 2*asin(sqrt(x)*sin(a/2))
        q = 2*atan((1/x**2-1)*tan(p/2))
        if (d-2)*a + 2*p + q < pi:
            lo = a
        else:
            hi = a
    return F(2*sin((lo+hi)/4)**2).limit_denominator(10**10)


def check(d):
    assert d >= 3
    Poly.modulus = None
    x = Poly([0, 1])
    s = seed(d)
    assert 0 < s < F(1, 2)
    lo, hi = F(8999999, 10**7), F(9000001, 10**7)
    # c_j = cos(j theta), v_j = sin(j theta)/sin(theta).
    c, v = [F(1), 1-s], [F(0), F(1)]
    for _ in range(2, d-1):
        c.append(2*(1-s)*c[-1]-c[-2])
        v.append(2*(1-s)*v[-1]-v[-2])
    assert all(y > 0 for y in v[1:])
    assert -1 < c[-1] < 1
    L = v[-1]/(1+c[-1])
    q = 1+x*x-x*s
    f = s*(1-c[-1])*q*q - (1+c[-1])*(x-s)*(x-s)*x*(2-x*s)
    assert len(f.v) == 5 and f.at(lo) > 0 > f.at(hi)
    # g = x sin(phi)/sin(theta) and B are represented by pairs of
    # polynomials. All denominators are positive on the root interval.
    gu, gv = x*s*q*L, x-s
    bu, bv = 2*x*x*x+(1-2*x*x)*s, 2*(1-x*x)
    assert lo > s and hi < 1 and 2*lo**3-s > 2*(1-lo*lo)
    # Strict positivity of all proper leading minors of the interior.
    # For 1 <= j <= d-2, D_j / g^j = c_j + x cos(phi)/g * v_j.
    low = (1-hi*s)*(lo-s)/(s*(1+hi*hi-lo*s)*L)
    assert all(c[j]+low*v[j] > 0 for j in range(1, d-1))
    # Work with the interior Q multiplied by gv. Check continuants
    # modulo f to avoid growing the polynomial degree with d.
    Poly.modulus = f.v
    middle = 2*(1-s)*gu
    end = gv*x*(1-x*s)+(1-s)*gu
    a = [end]+[middle]*(d-3)+[end]
    prev, det = Poly(0), Poly(1)
    gp = Poly(1)
    for j, val in enumerate(a):
        prev, det = det, val*det-gu*gu*prev
        if j:
            gp = gp*gu
    # For the interior matrix Q before scaling, the two identities
    # become B det Q = x^2 g^(d-2), and
    # (x+B-s) det Q = x^2 det Q_left. In particular det Q > 0.
    assert not (bu*det - bv*x*x*gv*gp).v
    assert not (((x-s)*bv + bu)*det - bv*x*x*gv*prev).v
    Poly.modulus = None
    print(f"d={d:2d}  A=1  exact ground change {s}  x in ({lo},{hi})")


def triangle(x):
    # d=2, s=x. This includes the regime of a weak closing edge.
    B = x/(2*(1-x*x))
    block = 2*x*(1-x*x)
    assert block > 0 and (x+B-x)*block == x*x and B*block == x*x
    assert 2*x*(1-x*x) == (2*x) - x*(2*x*x)
    if B >= 1:
        assert (1-x)*(1+1/x) <= 2*B


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for j in range(1, 100):
        triangle(F(j, 100))
    for d in [3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 32]:
        check(d)
    print("Checked 99 rational triangles and 12 algebraic extremal pairs")


if __name__ == "__main__":
    main()
