"""Sonic condition for averaged (many-phase) radial self-similar flows, checked symbolically.

Averaged equations with weight exponent e and damping kappa (d = 3: e = p-1, kappa = 2/(p-1)):
    x a' = -2 kappa a + 2 h' - 2 e h/(1-x),    b' = 4 kappa h + 2 x h' - 2 e h/(1-x),
    a = <w_U^2>, b = <w_V^2>, h = eps(x) sqrt(a b), eps = theta/(p+1), 0 < theta <= 1.
At a sonic point the linear system for (a', b') is singular. A smooth flow must then satisfy
    x theta'/theta = e (1/(1-x) - m) + kappa (2m - 1),  m = (1 + sqrt(1 - 4 eps^2))/2.
"""
import sympy as sp

x, m, r, kappa, e, S = sp.symbols("x m r kappa e S", positive=True)  # S = theta'/theta, r = sqrt(b/a)
eps = sp.sqrt(m * (1 - m))  # equivalent to m = (1 + sqrt(1 - 4 eps^2))/2
mu, nu = eps * r, eps / r
M = sp.Matrix([[x - mu, -mu], [-nu * x, 1 - nu * x]])  # unknowns (a'/a, b'/b)
R = sp.Matrix([-2 * kappa + 2 * mu * (S - e / (1 - x)), nu * (4 * kappa + 2 * x * S - 2 * e / (1 - x))])
sonic = {r: x * eps / (1 - m)}  # outflow branch: x^2 a < b
assert sp.simplify(M.det().subs(sonic)) == 0
left = sp.Matrix([[1, x]])
assert sp.simplify((left * M).subs(sonic)) == sp.zeros(1, 2)
cond = sp.simplify((left * R)[0].subs(sonic))
claimed = e * (1 / (1 - x) - m) + kappa * (2 * m - 1)
assert sp.simplify(sp.solve(cond, S)[0] * x - claimed) == 0
print("sonic condition verified")

for p in (7, 9, 15):
    for th in (1, sp.Rational(1, 2), sp.Rational(1, 1000)):
        mm = (1 + sp.sqrt(1 - 4 * (sp.S(th) / (p + 1)) ** 2)) / 2
        low = (p - 1) * (1 - mm) + sp.Rational(2, p - 1) * (2 * mm - 1)  # infimum over x, attained as x -> 0
        d = sp.symbols("d")  # constant theta, sonic point at x = 0: threshold dimension
        al = sp.Rational(2, p - 1)
        thr = sp.solve((1 + al - (d - 1) / 2) * (2 * mm - 1) + (d - 1) * sp.Rational(p - 1, 2) * (1 - mm), d)[0]
        print(f"p={p} theta={float(th):.3f}: d=3 needs x theta'/theta >= {float(low):.4f}; constant theta needs d > {float(thr):.4f}")
