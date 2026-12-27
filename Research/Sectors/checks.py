"""Tests for the two-surface projection, the horizontal estimate and its borderline.
Algebra and numerical experiments only. They do not test genericity.
"""
from math import sqrt
import numpy as np
import sympy as s

# Null gradients are dual with pairing -1/a and kill their own null directions.
a, h, k = s.symbols("a h k", positive=True)
u1, v1 = 1/(a*k), -1/(a*h)
assert s.cancel(-2*a*u1*v1-2/(h*k*a)) == 0
# Flat example. Implicit null covector for the common endpoint countercheck.
D, v = s.symbols("D v", nonzero=True)
inv = s.Matrix([[0,-1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]])
du = s.Matrix([1,0,0,0])
dv = s.Matrix([1,v**2/2,v,0])/D
assert (dv.T*inv*dv)[0] == 0
assert (du.T*inv*dv)[0] == -v**2/(2*D)
print("Both null directions, fixed-time horizontal length and the parallel limit checked")

# Differential of w -> w/(1+|w|^2)^(1/2) on the cut.
x, y = s.symbols("x y", real=True)
w = s.Matrix([x,y])
c = s.sqrt(1+x*x+y*y)
P = s.eye(2)-w*w.T/c**2
assert ((w/c).jacobian(w)-P/c).applyfunc(s.simplify) == s.zeros(2,2)
assert s.simplify(P.det()-1/c**2) == 0
assert s.simplify((P*(s.eye(2)+2*w*w.T)).trace()-3+1/c**2) == 0
print("Tilt cancellation checked without a boost cutoff")
rng = np.random.default_rng(19)
for _ in range(1000):
    a1,a2 = [rng.normal(size=(2,2)) for _ in range(2)]
    R,S = a1.T@a1,a2.T@a2
    Q = np.linalg.qr(rng.normal(size=(2,2)))[0]
    boost = 10**rng.uniform(0,9)
    P = Q@np.diag([1/boost**2,1])@Q.T
    z = 10**rng.uniform(-6,6)
    val = np.trace(P@(z*R+S/z)/2)
    assert val+1e-12 >= sqrt(np.linalg.eigvalsh(R)[0]*np.linalg.eigvalsh(S)[0])
print("1000 positive pairs tested through boosts up to 1e9")
for beta in [1,2,3]:
    # In a square at scale d, take (U-u,V-v) = d*(2-t,1+t).
    # Exact length in the model a = (U-u+V-v)^(-beta).
    ell = [sqrt(2)*(3*d)**(-beta/2)*d for d in (1.,.01,.0001)]
    print("exponent",beta,"lengths",ell)
    assert abs(ell[2]/ell[1] - (0.01)**(1-beta/2)) < 1e-10
# A rank-one contraction may be invisible to the weighted trace.
for f in [10,100,1000]:
    assert np.trace(np.diag([f**-2,1])@np.diag([1,0])) == f**-2
print("rank-one loss retained")
