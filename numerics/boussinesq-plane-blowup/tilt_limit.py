"""Limit of one stage as the tilt goes to 0: K'' = 1 - kap*g, K = g^2/2 - kap*g^3/6, k1 = 1 - K K''.

With B = v/K the amplitude equation (K^2 B')' = k1 B becomes v'' = v/K^2, and the flux is K v' - K' v.
Prints, for several kap, the first return of the flux to 0 and the ratio of the new tilt to the old one.
"""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

g = sp.symbols("g", positive=True)
Kf, v = sp.Function("K")(g), sp.Function("v")(g)
B = v / Kf
res = sp.diff(Kf**2 * sp.diff(B, g), g) - (1 - Kf * sp.diff(Kf, g, 2)) * B
print("symbolic residual:", sp.simplify(res.subs(sp.diff(v, g, 2), v / Kf**2)))


def K(g, k):
    return g * g / 2 - k * g**3 / 6


def Kp(g, k):
    return g - k * g * g / 2


def first_return(kap, g0=0.02):
    """First zero of the flux, i.e. of v'/v - K'/K, from the Riccati equation for v'/v."""
    def rhs(g, y):
        return [1 / K(g, kap) ** 2 - y[0] ** 2]

    def event(g, y):
        return y[0] - Kp(g, kap) / K(g, kap)

    event.terminal, event.direction = True, -1
    y0 = 1 / K(g0, kap) + Kp(g0, kap) / (2 * K(g0, kap))
    r = solve_ivp(rhs, (g0, 0.999 / kap if kap > 0 else 6), [y0], events=event, method="Radau",
                  rtol=1e-11, atol=1e-12)
    return r.t_events[0][0] if len(r.t_events[0]) else np.nan


print("kap      return   new/old tilt")
for kap in [0, 0.05, 0.1, 0.15, 0.18, 0.2, 0.205, 0.208, 0.21, 0.2101, 0.21017]:
    gr = first_return(kap)
    k1 = 1 - (1 - kap * gr) * K(gr, kap)
    print(f"{kap:7.5f} {gr:8.5f} {-k1 / K(gr, kap):9.6f}")
