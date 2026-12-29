"""Exact algebra and independent tests for clocks.tex (Python 3, SymPy).

These are checks of identities, signs, sharpness and limiting examples.
They do not prove existence of any exit or perpetual observation tube.
"""
from random import Random
from math import sqrt, hypot
import sympy as s

r, a, R, z, m, t, v, x = s.symbols("r a R z m t v x", positive=True)


def zero(expr):
    assert s.factor(expr) == 0, s.factor(expr)


def barrier():
    eta = 2*a/r-a**2/r**2
    u = r/R+(1-r/R)*eta
    zero(1-u-(1-r/R)*(1-a/r)**2)
    zero(s.diff(u,r)+2*u/r-3/R-(2*a/r**2*(1-r/R)-eta/R))
    # Algebraic lower bound on the bracket after taking the square-root tangent.
    f = 2*(1-z)+(2-x)*z*(2*z-1)/(1+z)
    zero(f.subs(x,1)-(2-z)/(1+z))
    zero(f.subs(x,0)-(2-2*z+2*z**2)/(1+z))
    zero((f.subs(x,0)-1)*(1+z)-(1-z)*(1-2*z))
    zero((f.subs(x,1)-s.Rational(1,2))*(1+z)-3*(1-z)/2)
    # Change of variables in the error integral.
    y = s.symbols("y",positive=True)
    zero(s.trigsimp(s.diff(R/s.cosh(y),y)/(R/s.cosh(y)*s.tanh(y))+1))
    # Radial derivative near infinite boost. Substitute w = |D r|^2.
    w, p = s.symbols("w p", positive=True)
    E = 1/s.sqrt(1-z*z)
    zero(s.diff(z*E,z)*p*w/((1+w*z*z*E**2)*E)
         -p*w/(1+(w-1)*z*z))
    print("barrier, bracket >= 1/2, integral, uniform radial term: exact")


def index_and_clocks():
    b, H, L, c = s.symbols("b H L c", positive=True)
    zero((c**2*H-3*(1-c)**2/L).subs(c,3/(3-H*L))-H/(1-H*L/3))
    B = s.symbols("B",positive=True)
    # Minkowski orthogonal projections in the radial-time plane.
    g = s.diag(-1,1)
    for X,e in [(s.Matrix([0,m/s.sqrt(B**2+m**2)]),
                 s.Matrix([s.sqrt(B**2+m**2),-B])/m),
                (s.Matrix([m/s.sqrt(B**2-m**2),0]),
                 s.Matrix([B,s.sqrt(B**2-m**2)])/m)]:
        P = X + (X.dot(g*e))*e
        zero(P.dot(g*P)-1)
        zero(P.dot(g*e))
    # Flat initial end and flat future sphere. q = m^2/2.
    Ci = s.sqrt(1+m*m)
    Co = s.sqrt(1-m*m)
    for Z,lam in [(Ci*t+r,t/Ci),(t+Co*(b-r),-(b-r)/Co)]:
        zero(-s.diff(Z,t)**2+s.diff(Z,r)**2+m*m)
        zero(s.diff(Z,m)/m-lam)
    print("index and flat clock derivatives, including both signs: exact")


def graph():
    # Metric -dT^2+dr^2+r^2 dOmega^2 with T=t+ t^2(1+r).
    T = t+t**2*(1+r)
    W = r**2*s.diff(T,t)
    G = s.diag(0,1)-s.Matrix([s.diff(T,t),s.diff(T,r)])*s.Matrix(
        [[s.diff(T,t),s.diff(T,r)]])
    h = G.inv()
    # F is the new graph, L is the inertial graph T=L(v,r).
    Lr,Lv = s.symbols("Lr Lv")
    Fr = (Lr-s.diff(T,r))/s.diff(T,t)
    Fv = Lv/s.diff(T,t)
    zero(W*(-h[1,0]+h[1,1]*Fr)-r**2*Lr)
    zero(W*Fv-r**2*Lv)
    # Nonaffine spacelike hyperboloids. The mass derivative term is nonzero.
    L = s.sqrt(v*v/(m*m)+r*r)
    div = s.diff(r*r*s.diff(L,r),r)+s.diff(m*m*r*r*s.diff(L,v),v)
    zero(div-(3*m*m/v)*r*r*s.diff(L,v))
    # Maximum of the two clocks C t +/- x, and minimum. Test the jump sign.
    C = s.sqrt(1+m*m)
    for k in [1,-1]:
        left,right = (v+k*x)/C,(v-k*x)/C
        jump = s.diff(right-left,x)
        zero(C*jump+2*k)
    print("graph current, nonzero mass term, two opposite cut measures: exact")


def stress():
    rng = Random(190623)
    for _ in range(24000):
        # Test extreme boost and barrier values without subtracting nearly equal numbers.
        x0,z0 = 10**rng.uniform(-9,0),1-10**rng.uniform(-12,0)
        aa = x0*(2-x0)
        u = z0+(1-z0)*aa
        rat = (1-x0)*sqrt((1+u)/(1+z0))
        excess = 2*(1-z0)-(2-x0)*z0+3*z0*(2-x0)*(u+z0)/((1+z0)*(1+rat))
        assert excess >= .5-1e-10
        mm = 10**rng.uniform(-6,-1)
        rr = rng.random()
        tt = rng.uniform(0,5)
        d = rng.uniform(-tt,tt)
        # Every feasible flat emitter is dominated by the exact clock.
        assert rr+d+mm*sqrt(max(0,tt*tt-d*d)) <= rr+hypot(1,mm)*tt+1e-12
        dist = rng.random()
        delay = dist+10**rng.uniform(-9,2)
        assert delay-mm*sqrt(delay**2-dist**2) >= sqrt(1-mm**2)*dist-1e-12
    # Finite total proper time does not force an exact exponent in (1,2).
    # Omega = u(log u)^2 has critical power 1 with integrable inverse.
    # Omega = u^2(log u)^2 has critical power 2 with divergent inverse square root.
    zero(s.diff(-1/s.log(r),r)-1/(r*s.log(r)**2))
    zero(s.diff(s.log(s.log(r)),r)-1/(r*s.log(r)))
    print("24,000 deterministic barrier and competing path tests passed")


if __name__ == "__main__":
    barrier()
    index_and_clocks()
    graph()
    stress()
