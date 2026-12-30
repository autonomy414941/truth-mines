"""Clock action, moving speed cutoff, and profile checks."""
import math
from fractions import Fraction as Q
from random import Random

import numpy as np
import sympy as sy


rng = Random(624074)
num = lambda: Q(rng.randint(-32, 32), rng.randint(1, 13))


def action():
    rho, xi, c = 1+abs(num()), num(), 1+abs(num())
    # positive matrix in the contravariant angular slots
    M = np.array([[rho,xi],[xi,c+xi**2/rho]])
    Minv = np.array([[c+xi**2/rho,-xi],[-xi,rho]])/(rho*c)
    b = np.array([num(),num()])
    a, R, mu = [1+abs(num()) for _ in range(3)]
    Z = np.array([num(),num()])
    W = (Z@M@Z+mu*R**2)/2
    s_u, s_t = (W-b@Z)/a, -R/a
    ds = Z/a
    Vx, Vt = b-M@Z, mu*R
    assert s_u + ds@Vx + s_t*Vt == -W/a
    w, wt = np.array([num(),num()]), num()
    cost = ((w-b)@Minv@(w-b)+wt*wt/mu)/(2*a)
    err = ((w-Vx)@Minv@(w-Vx)+(wt-Vt)**2/mu)/(2*a)
    assert s_u + ds@w + s_t*wt + cost == err >= 0


def primitive():
    k,y,d = sy.symbols('k y d',positive=True)
    G = sy.Function('G')
    F = d*(G(k*(1+y/d))-G(k))
    # chi(r)=r G'(r)
    t = sy.symbols('t')
    chi = lambda r: (t*G(t).diff(t)).subs(t,r)
    assert sy.simplify(F.diff(y)-chi(k*(1+y/d))/(1+y/d)) == 0
    assert sy.simplify(k*F.diff(k)-d*(chi(k*(1+y/d))-chi(k))) == 0
    # sample a C1 monotone cutoff with bounded derivative of its square root
    root = lambda l: np.clip((l+math.log(2))/math.log(2),0,1)
    chi = lambda l: root(l)**2
    def Glog(l):
        return (math.log(2)/3)*root(l)**3+np.maximum(l,0)
    rng2 = np.random.default_rng(6030)
    logk = rng2.uniform(-100,20,100000)
    r = np.exp(rng2.uniform(-23,160,100000))
    top = logk+np.log1p(r)
    Fd = Glog(top)-Glog(logk)
    dc = chi(top)-chi(logk)
    yw = r/(1+r)*chi(top)
    assert (chi(top)/(1+r)<=2*np.exp(logk)*(1+1e-12)).all()
    assert (dc[logk>0]==0).all()
    assert (dc**2<=10*yw+1e-20).all()
    assert (Fd**2<=4*yw*(1+np.log1p(r)**2)+1e-20).all()


def smooth_clipping():
    # Constant action density. A straight interpolation can leave the
    # active set, and a clipped depth obeys just the one-sided inequality.
    rng2 = np.random.default_rng(38760)
    r = rng2.normal(size=(10000,3))
    w = rng2.normal(size=(10000,3))
    b = rng2.normal(size=(10000,3))
    s0 = rng2.normal(size=10000)
    s1 = s0 + (.5*r*r+(w-b)*r).sum(axis=1)
    fall = np.clip(s0,0,1)-np.clip(s1,0,1)
    assert np.all(fall<=.5*((w-b)**2).sum(axis=1)+1e-12)


def profiles():
    # A coefficient of height A_j/d_j on fraction l_j of the band
    # contributes A_j l_j to L1 and A_j sqrt(l_j) to the mixed norm.
    j = np.arange(1,2**16+1,dtype=float)
    f = j**(-1.08)
    assert np.isfinite(f.sum())
    l = j**(-4.)
    A = j**.5
    c = A*np.sqrt(l)
    assert np.allclose(c,j**(-1.5))
    assert c.sum()<3 and A.sum()>1e5
    # Countertest for replacing the mixed norm by L1 and weighted L2.
    # A=1 on a fraction j^-2, hence L1 and weighted L2 both sum
    # j^-2 while the square roots sum 1/j. A small positive baseline
    # can be added without changing these comparisons.
    A = 1.
    l = j**(-2.)
    assert (A*l).sum()<2 and (A*A*l).sum()<2
    assert (A*np.sqrt(l)).sum()>11


if __name__ == "__main__":
    for _ in range(600):
        action()
    print("600 exact actions and completed squares")
    primitive()
    print("symbolic primitives and 100000 cutoff tests")
    smooth_clipping()
    profiles()
    print("clipping and spiky profile comparisons")
