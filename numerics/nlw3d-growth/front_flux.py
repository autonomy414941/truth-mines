"""Amplitude equations for a resonant pair of waves (A moves with +v, B with -v, growth rate mu), seen from a front moving at speed c < v.

(d_t + (v-c) d_s) A = mu B,  (d_t - (v+c) d_s) B = mu A.
1. (v-c) A^2 + (v+c) B^2 is constant in s for steady states: the perturbation cannot be large behind the front and small ahead of it.
2. All spatial exponents of modes with a real frequency sigma are imaginary if and only if c < v (for sigma = 0).
"""
import numpy as np
import sympy as sp

v, c, mu, sig, lam = sp.symbols("v c mu sigma lambda", positive=True)
A, B = sp.symbols("A B", real=True)
dA, dB = mu * B / (v - c), -mu * A / (v + c)
Q = (v - c) * A**2 + (v + c) * B**2
assert sp.simplify(sp.diff(Q, A) * dA + sp.diff(Q, B) * dB) == 0
print("steady flux is conserved")
for vv, m in ((0.835, 0.0231), (0.895, 0.0187), (0.933, 0.0069)):
    for cc in (0.6, 0.6667):
        worst = 0
        for s in np.linspace(-0.3, 0.3, 601):
            r = np.roots([-(vv**2 - cc**2), -2j * s * cc, -(s**2) - m**2])  # (i s+(v-c)l)(i s-(v+c)l) = mu^2
            worst = max(worst, np.max(np.abs(r.real)))
        print(f"v={vv} c={cc}: largest real part of a spatial exponent {worst:.1e}; growth along the front ray mu*sqrt(1-c^2/v^2) = {m*np.sqrt(1-cc**2/vv**2):.4f} omega")
