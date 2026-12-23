"""Sonic condition for averaged (many-phase) radial self-similar flows, checked symbolically.

Averaged equations for (x d_x + kappa + d_tau) F_x = g(x) F^p with g = C (1-x)^{-e}:
    x a' = -2 kappa a + 2 h' - 2 e h/(1-x),    b' = -2 (p+1)(1-kappa) h + 2 x h' - 2 e x h/(1-x),
    a = <w_U^2>, b = <w_V^2>, h = eps(x) sqrt(a b), eps = theta/(p+1), 0 < theta <= 1.
At a sonic point the linear system for (a', b') is singular. A smooth flow must then satisfy
    x theta'/theta = e x/(1-x) + (p+1)(1-kappa)(1-m) + kappa,  m = (1 + sqrt(1 - 4 eps^2))/2.
The wave equation in dimension d ties the parameters: e = (d-1)(p-1)/2 and kappa = 1 + 2/(p-1) - (d-1)/2, that is e = (p+1)(1-kappa) + 2 kappa. Only then is
the condition equal to e (1/(1-x) - m) + kappa (2m-1), the form used in an earlier version of this file for all e and kappa (wrong when kappa is varied alone).
"""
import sympy as sp

x, m, r, p = sp.symbols("x m r p", positive=True)  # r = sqrt(b/a)
kappa, e, S = sp.symbols("kappa e S", real=True)  # S = theta'/theta
eps = sp.sqrt(m * (1 - m))  # equivalent to m = (1 + sqrt(1 - 4 eps^2))/2
mu, nu = eps * r, eps / r
M = sp.Matrix([[x - mu, -mu], [-nu * x, 1 - nu * x]])  # unknowns (a'/a, b'/b)
R = sp.Matrix([-2 * kappa + 2 * mu * (S - e / (1 - x)), nu * (-2 * (p + 1) * (1 - kappa) + 2 * x * S - 2 * e * x / (1 - x))])
sonic = {r: x * eps / (1 - m)}  # outflow branch: x^2 a < b
assert sp.simplify(M.det().subs(sonic)) == 0
left = sp.Matrix([[1, x]])
assert sp.simplify((left * M).subs(sonic)) == sp.zeros(1, 2)
cond = sp.solve(sp.simplify((left * R)[0].subs(sonic)), S)[0] * x
claimed = e * x / (1 - x) + (p + 1) * (1 - kappa) * (1 - m) + kappa
assert sp.simplify(cond - claimed) == 0
tied = {e: (p + 1) * (1 - kappa) + 2 * kappa}
assert sp.simplify((claimed - e * (1 / (1 - x) - m) - kappa * (2 * m - 1)).subs(tied)) == 0
d = sp.symbols("d")
assert sp.simplify(((p + 1) * (1 - kappa) + 2 * kappa - (d - 1) * (p - 1) / 2).subs(kappa, 1 + 2 / (p - 1) - (d - 1) / 2)) == 0
print("sonic condition verified")

for P in (7, 9, 15):
    for th in (1, sp.Rational(1, 2), sp.Rational(1, 1000)):
        q = (P + 1) * (1 - (1 + sp.sqrt(1 - 4 * (sp.S(th) / (P + 1))**2)) / 2)
        al = sp.Rational(2, P - 1)
        kc = -q / (1 - q)  # constant theta: a sonic point with x > 0 needs kappa < kc
        print(f"p={P} theta={float(th):.3f}: d=3 needs x theta'/theta >= {float(q * (1 - al) + al):.4f}; constant theta needs kappa < {float(kc):.5f}, that is d > {float(1 + 2 * (1 + al - kc)):.4f}")
