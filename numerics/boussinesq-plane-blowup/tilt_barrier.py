"""Polynomial barriers for the limit ODE of one stage, at kap = 19/100 and kap = 23/100.

For w = K B'/B the equation is K w' + K' w + w^2 = k1. A polynomial p with positive residual
K p' + K' p + p^2 - k1 and p < 0 at the second zero g2 of k1 shows that the flux returns; a polynomial with
negative residual and p > 0 there shows that it does not. The residuals printed here are evaluated on a grid.
"""
from fractions import Fraction as Fr

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

g = sp.symbols("g")


def fns(k):
    def K(x):
        return x * x / 2 - k * x**3 / 6

    def Kp(x):
        return x - k * x * x / 2

    def k1(x):
        return 1 - (1 - k * x) * K(x)

    return K, Kp, k1


def solution(k):
    K, Kp, k1 = fns(k)
    x = np.linspace(0.5, 1 / k, 20001)
    s = np.where(np.diff(np.sign(k1(x))) != 0)[0]
    end = brentq(k1, x[s[-1]], x[s[-1] + 1])
    r = solve_ivp(lambda x, y: [(k1(x) - Kp(x) * y[0] - y[0] ** 2) / K(x)], (1e-2, end + 0.3), [1 - 5e-3],
                  method="Radau", rtol=1e-11, atol=1e-12, dense_output=True)
    return r.sol, end


print("kap    g2       w(g2)")
for k in (0.17, 0.18, 0.19, 0.2, 0.21, 0.22, 0.23, 0.24):
    s, e = solution(k)
    print(f"{k:4.2f} {e:8.4f} {s(e)[0]:9.4f}")

print("kap  degree  denominator  residual min, max on the grid  p(g2)")
for k, off, end in ((Fr(19, 100), 0.035, 4.62), (Fr(23, 100), -0.035, 3.40)):
    s, e = solution(float(k))
    x = np.linspace(0.01, end, 600)
    y = np.array([s(t)[0] for t in x]) + off
    kq = sp.Rational(k.numerator, k.denominator)
    K = g**2 / 2 - kq * g**3 / 6
    for deg in (2, 3, 4):
        fit = np.polynomial.polynomial.polyfit(x, y, deg)
        for den in (100, 1000):
            p = sum(sp.Rational(round(c * den), den) * g**i for i, c in enumerate(fit))
            r = sp.expand(K * sp.diff(p, g) + sp.diff(K, g) * p + p**2 - 1 + (1 - kq * g) * K)
            v = sp.lambdify(g, r)(np.linspace(0, end, 4001))
            print(f"{k}  {deg}  {den}  {v.min():8.4f} {v.max():8.4f}  {float(p.subs(g, e)):8.4f}")
