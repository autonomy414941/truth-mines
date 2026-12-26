"""Exact checks of the trace algebra in FifthTwists.md and SixthZeros.md."""
import sympy as s

x, y, u, t = s.symbols("x y u t", real=True)


def char(i, z):
    """Trace of the irreducible SL2 representation with highest weight i."""
    a, b = 1, z
    for _ in range(i):
        a, b = b, s.expand(z * b - a)
    return a


def check(lhs, rhs=0):
    difference = s.cancel(lhs - rhs)
    if difference != 0:
        raise ArithmeticError(difference)


def haar(poly, z):
    ans = 0
    for (i,), c in s.Poly(s.expand(poly), z).terms():
        if i % 2 == 0:
            ans += c * s.catalan(i // 2)
    return s.cancel(ans)


X, H, C, V, W = [char(i, x) for i in range(2, 7)]
Y, h, D = [char(i, y) for i in range(2, 5)]
check(C * X, W + C + X)
check(W + X, (C**2 - char(4, x*x - 2)) / 2)
check(W + X, (H**2 + char(3, x*x - 2)) / 2)
check(V * x, W + C)
check(x**6, 5 + 8 * X + 4 * C + C * X)
check(V * X, C * H - x)
check(C * x, V + H)
check(X * x, H + x)
check(X**2, 1 + X + C)
check(H**2, 1 + X * C)
check(X * H, x * C + x)
check(x**2 * (x**2 - 2) * (x**2 - 3), 1 - X - C + X * C)
check(C**2 - x**2, X*((X-1)*C-X))
check(C + x, (x-1)*(H + X))
check(haar((1-X+C)**2, x) / 9, s.Rational(1, 3))
for i in range(1, 5):
    check(haar(char(i, x), x))
    check(haar(char(i, x)**2, x), 1)
print("Clebsch-Gordan, sixth moment and cancellation identities verified")

p = (u**2-4*u+1) * (u**4-5*u**3+9*u**2-7*u+1)
check(x**3 * (H + h.subs(y, -C/x)), -p.subs(u, x**2))
quad, quart = u**2-4*u+1, u**4-5*u**3+9*u**2-7*u+1
check(s.diff(quart, u, 2), 6*(2*u-3)*(u-1))
if s.Poly(p, u).count_roots(-s.oo, s.oo) != 4:
    raise ArithmeticError("extra real root")
g = 1
for a, b, c in [(180, 181, 181), (267, 268, 268),
                (2380, 2381, 2380), (3732, 3733, 3732)]:
    lo, hi, node = (s.Rational(j, 1000) for j in (a, b, c))
    if not (p.subs(u, lo)*p.subs(u, hi) < 0 and lo <= node <= hi):
        raise ArithmeticError("bad isolation")
    g *= u-node
m = haar(g.subs(u, x*x), x)
check(m, s.Rational(2159990879, 3125000000))
if m <= s.Rational(64, 1000):
    raise ArithmeticError("no separation")
print("Binary partner: 4 real roots, separating mean", m)

f = x**6+x**5-4*x**4-x**3+6*x**2-1
check(x**2*(H + t**2 - t - 1).subs(t, -C/x), (x**2-x-1)*f)
for q, coeffs in [
    (f.subs(x, 1+t), [2, 4, 4, 13, 16, 7, 1]),
    (64*(1+t)**6*f.subs(x, (s.Rational(1, 2)+t)/(1+t)),
     [11, 186, 776, 1432, 1344, 640, 128]),
]:
    check(q, sum(c*t**i for i, c in enumerate(coeffs)))
    if min(coeffs) < 1:
        raise ArithmeticError("nonpositive coefficient")
sep = (s.Rational(1, 2)-x)*(x**2-x-1)**2*(5+3*x)**2
check(haar(sep, x), -3)
print("Ternary partner: certified sign and separating mean", haar(sep, x))
