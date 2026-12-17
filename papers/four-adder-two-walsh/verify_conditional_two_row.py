#!/usr/bin/env python3
"""Exact moment and coefficient checks for the conditional two-row dual."""
from fractions import Fraction as F

class Q:
    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, other):
        other = other if isinstance(other, Q) else Q(other)
        return Q(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        other = other if isinstance(other, Q) else Q(other)
        return Q(self.a * other.a + 6 * self.b * other.b,
                 self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return int(bool(a or b))
        if a <= 0 and b <= 0:
            return -int(bool(a or b))
        gap = a*a - 6*b*b
        return ((gap > 0) - (gap < 0)) * (1 if a > 0 else -1)


def require(test, label):
    if not test:
        raise SystemExit(f"FAIL: {label}")


def main():
    w = [Q(1), Q(8), Q(0, 6), Q(8), Q(1)]
    norm = sum(w)
    half = F(1, 2)
    max_factor = F(17, 20)
    A = sum(w[y] * (1-F(y, 2))**2 for y in range(5))
    B = (A*4 - norm) * F(1, 3)
    require(B.sign() < 0 and (A*half+B).sign() > 0, "0 < -B < A/2")
    counts = [0, 0]
    for kind in range(2):
        pair = Q()
        for s in range(64):
            d = s.bit_count()
            moment = Q()
            for y in range(5):
                m, c = 1-F(y, 2), (-1)**y
                b = (4*m*m-1)/3
                if kind == 0:
                    i, j = (s & 15).bit_count(), (s >> 4).bit_count()
                    term = [1, m, b, m*c, c][i] * [1, m, b][j]
                else:
                    term = F(1)
                    for j in (0, 2, 4):
                        term *= [1, m, m, b][(s >> j) & 3]
                moment += w[y]*term
            if d % 2:
                require(moment.sign() == 0, ("odd symmetry", kind, s))
                continue
            mag = moment if moment.sign() >= 0 else -moment
            if d == 2:
                expected = B if (kind == 0 and ((s & 15).bit_count() == 2 or s == 48)
                                 or kind == 1 and s in (3, 12, 48)) else A
                require((moment-expected).sign() == 0, ("pair moment", kind, s))
                if expected is B:
                    counts[kind] += 1
            if d in (4, 6):
                require((norm*F(1, 9)-mag).sign() >= 0, ("high moment", kind, s))
            if d == 6:
                require((-B-mag).sign() >= 0, ("six row moment", kind, s))
            for e in range(3):
                t = d - e
                if not 0 <= t <= 4:
                    continue
                # Squared check: (mag/norm)^2 <= (A/norm)^e * .85^(2t).
                rhs = norm*norm if e == 0 else (A*norm if e == 1 else A*A)
                require((rhs*max_factor**(2*t)-mag*mag).sign() >= 0,
                        ("distributed damping", kind, s, e))
    require(counts == [7, 3], "pair multiplicities")
    require((A*F(61, 100) - norm*F(1, 9)).sign() > 0, "single extra label")
    for M, L in [(1, 6), (2, 9), (4, 12), (10, 18), (100, 36)]:
        loss = 4*F(61, 100)**L*(20*M+15*M*M+6*M**3+M**4)
        require(loss < 12 - 18*F(1, 2)**L, ("support-size bound", M, L))
    v = F(35, 1000)
    require(4*(20*v+15*v*v+6*v**3+v**4) < 3, "distributed threshold")
    print("PASS: exact 128 column moments, damping inequalities and thresholds")

if __name__ == "__main__":
    main()
