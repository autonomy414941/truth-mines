"""Exact rational checks of the local estimates in RamanujanPrimes.md."""
from fractions import Fraction as Q
from sympy import symbols, cancel, lambdify, Matrix, diff


class Interval:
    """Closed interval with exact rational endpoints."""

    def __init__(self, x, y=None):
        self.l, self.r = Q(x), Q(x if y is None else y)
        assert self.l <= self.r

    def __add__(self, other):
        t = box(other)
        return Interval(self.l + t.l, self.r + t.r)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.r, -self.l)

    def __sub__(self, other):
        return self + -box(other)

    def __rsub__(self, other):
        return box(other) + -self

    def __mul__(self, other):
        t = box(other)
        v = [x*y for x in (self.l, self.r) for y in (t.l, t.r)]
        return Interval(min(v), max(v))

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == -1:
            assert self.l * self.r > 0
            return Interval(1/self.r, 1/self.l)
        if n < 0:
            return (self**-1)**(-n)
        t = Interval(1)
        for _ in range(n):
            t *= self
        return t

    def __truediv__(self, other):
        return self * box(other)**-1

    def __rtruediv__(self, other):
        return box(other) * self**-1

    def bound(self):
        return max(abs(self.l), abs(self.r))

    def inside(self, x, y):
        assert Q(x) < self.l and self.r < Q(y), (float(self.l), float(self.r), x, y)


def box(x):
    if isinstance(x, Interval):
        return x
    assert not isinstance(x, float)
    return Interval(x)


def evaluate(expr, inputs):
    """Use integer numerator and denominator polynomials only."""
    n, d = cancel(expr).as_numer_denom()
    vs = tuple(inputs)
    args = tuple(inputs.values())
    f = lambdify(vs, (n.expand(), d.expand()), modules="math")
    num, den = f(*args)
    return box(num)/box(den)


u, k = symbols("u k")
Y = lambda x: (x**2 + 18*x - 27)/8
single = u**4 - 6*u**3 + 12*u**2 - 32*u + 24
A = u*(9-2*u)/(4-u)
s = (2-u**2)/(A*(A-u**2))
t = (1-s*A)/u**2
assert cancel(s*Y(A) + t*u**3 - 1 - single/(2*u**2*(2*u-9))) == 0
I = Interval("0.95455418118619", "0.95455418118621")
assert single.subs(u, I.l) > 0 > single.subs(u, I.r)
assert evaluate(diff(single, u), {u:I}).r < 0
evaluate(A, {u:I}).inside(2, 3)
evaluate(1-s, {u:I}).inside("0.62642105", "0.62642107")
evaluate(t, {u:I}).inside("0.18", "0.19")
evaluate(1-s-t, {u:I}).inside("0.44", "0.45")
M = u*(3-u)**3/(4-u)
assert cancel(A**2-2*u*Y(A)+u**2*A-M) == 0
assert cancel((1-(2-2*u+u**2)/M).subs(u,Q(21,22))) == Q(239747,382725)
print("Single contact and rational density check passed.")

a, b, d = Q(199,212), Q(24,53), Q(8,45)
h = b-Q(1,8)
kk = d/(2*h)
AA = (Q(9,4)-a)/(2*h)
m = Q(27,8)-h*AA**2
assert AA == 2 and m == Q(875,424)
assert a*(4*b-2*d) > 1 and (a-d*AA)*4*(b-h*kk**2) > 1
assert 1-(2*a+4*b-2-d)/m == Q(10547,39375) > Q("0.26786")
print("Rational pair majorant passed.")

h = (4-u)/(8*u*(1-k**2))
b, d = h+Q(1,8), 2*h*k
A = u*(9-2*u)*(1-k)/(4-u)
Z, a = A+k*u**2, Q(9,4)-2*h*A
M = Q(27,8)-h*A**2
assert cancel(b-h*k**2-1/(2*u)) == 0 and cancel(a-d*A-u/2) == 0
t = 1/(Z*u**2)
r = (2-t*(Z+u**2))/A
f = Matrix([cancel(r*A**2+t*(Z**2+u**4)-4),
            cancel(r*Y(A)+t*(Y(Z)+u**3)-2)])
J = f.jacobian([u,k])
c = {u:Q("1.1669611871130961"),k:Q("0.2722910789505574")}
radius = Q(1,10**12)
I = {v: Interval(x-radius,x+radius) for v,x in c.items()}
inv = J.subs(c).inv()
assert all(abs(x) < Q(1,10**14) for x in inv*f.subs(c))
Jbox = [[evaluate(J[i,j],I) for j in range(2)] for i in range(2)]
for i in range(2):
    row = [int(i==j)-sum(Q(inv[i,l])*Jbox[l][j] for l in range(2)) for j in range(2)]
    assert sum(x.bound() for x in row) < Q(1,10)
for x,l,z in [(A,1,2),(Z,2,3),(a*(4*b-2*d),1,2),(M,2,3),
              (r,"0.42","0.43"),(t,"0.30","0.32"),(h,"0.32","0.33"),
              (1-r-t,"0.267861446","0.267861448")]:
    evaluate(x,I).inside(l,z)
print("Pair contacts, contraction and local sharpness enclosures passed.")
