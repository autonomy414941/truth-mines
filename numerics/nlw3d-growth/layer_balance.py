"""Balance of energy flux J and momentum flux P across a thin layer between two one-phase states F = f(T + k Y) of F_TT - F_YY + 4 F^7 = 0 with the same frequency.
S = (1+k)/(1-k). Prints, for a given S2 on the core side, the state S1 on the light-cone side
  (a) with equal energy flux, (b) the smallest one that needs no wave sent into the core, with the fraction of the energy flux radiated outwards."""
import numpy as np
import sympy as sp
from scipy.optimize import brentq

k = sp.symbols("k", positive=True)
J = k * (1 - k**2)**sp.Rational(1, 3)
P = (3 + 5 * k**2) * (1 - k**2)**sp.Rational(1, 3) / 8
print("J and P are both stationary at k =", [round(float(sp.nsolve(sp.diff(f, k), k, .7)), 9) for f in (J, P)], "= sqrt(3/5) =", round(float(sp.sqrt(sp.Rational(3, 5))), 9))
j, p = sp.lambdify(k, J), sp.lambdify(k, P)
S, K = lambda k: (1 + k) / (1 - k), lambda S: (S - 1) / (S + 1)
for S2 in (5., 6., 6.5, 7., 7.5):
    k2 = K(S2)
    a = brentq(lambda q: j(q) - j(k2), .7746, .999999)
    b = brentq(lambda q: p(q) - j(q) - p(k2) + j(k2), .7746, .999999)
    print("S2 = %.2f: (a) S1 = %.2f   (b) S1 >= %.2f, radiated fraction %.4f" % (S2, S(a), S(b), (p(k2) + j(k2) - p(b) - j(b)) / 2 / j(k2)))
