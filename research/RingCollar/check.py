"""Exact calculations for the separated potential, the regular chart and band.
Requires Python with SymPy. The PDE estimates are on paper.
"""
from pathlib import Path
from runpy import run_path
from sympy import Matrix, Rational as Q, cancel, diff, expand, factor, symbols

# Reuse the explicit polynomials of Rings, including the independent
# determinant and inverse coefficient identities.
r = run_path(str(Path(__file__).resolve().parents[1] / "TimelikeTubes" / "check.py"))
a, z, x, y, u, v, n, l = [r[k] for k in "azxyuvnl"]
G, A, P, H, X, Y, eq = [r[k] for k in ["G", "A", "B", "H", "X", "Y", "eq"]]
d = 1-a**2
t, k, q = symbols("t k q")
horizon = -1/a
S = {n: a**2, l: 2*a, u: k, v: -(1+a**2)*k/2+a*q}


def potential():
    angular = X(z).subs(S)
    radial = Y(z).subs(S)/d**3
    locked = cancel(radial.subs(q, 0))
    vh = cancel(locked.subs(z, horizon))
    delta = cancel(locked-vh)
    eq(delta, k**2*(1+a**2)**2*(z+1/a)**2/(4*d*(z*z-1)), "V")
    eq(cancel(angular.subs({q: 0, z: -a})/d**3) + vh, -k*k/4, "negative")
    eq(diff(delta,z).subs(z, horizon), 0, "first correction")
    eq(diff(delta,z,2).subs(z, horizon), k**2*a**2*(1+a**2)**2/(2*d**2), "second")
    v1 = cancel((z+1/a)*diff(radial,q).subs(q,0))
    v2 = cancel((z+1/a)**2*diff(radial,q,2)/2)
    eq(v1.subs(z,horizon), 4*k/d, "mixed residue")
    eq(v2.subs(z,horizon), -4/d**2, "quadratic pole")
    eq(diff(v2,z).subs(z,horizon), -8*a**3/d**3, "subleading pole")
    print("All extremal parameters, angular sign and first two derivatives, three residues")


def coordinates():
    # Ring scale R^2 = 2, k_PS = 1, Durkee angular order (phi,psi).
    for p, X0 in [(Q(1,3),Q(1,4)),(Q(2,5),Q(-2,5)),(Q(3,4),0)]:
        sub = {n:p*p,l:2*p,x:X0,y:t-1/p}
        def value(f):
            return cancel(f.subs(sub))
        hp, hm = value(H(x,y)), value(H(y,x))
        D = 1-p*p
        Axy = value(G(x)*A(y)+G(y)*P(x))
        Ayx = value(G(y)*A(x)+G(x)*P(y))
        L = p*value(l*(x-y)*(1-x*x)*(1-y*y)
                    *(1+l*l-n*n+2*(x+y)*l*n-x*y*n*(1-l*l-n*n)))
        W = -4*p*D/hm
        Of = W*value((1-x*x)*y)*p
        Os = W*value((1+y)*(1+l-n+x*x*y*n*(1-l-n)+2*n*x*(1-y))/(1-l+n))
        alpha = Matrix([1, Of, Os])
        pref = 2*hp/((X0-t+1/p)**2*D**2)
        orbit = (-hm/hp*alpha*alpha.T +
                 pref/(hp*hm)*Matrix([[0,0,0],[0,Ayx,-L],[0,-L,-Axy]]))
        orbit = orbit.applyfunc(cancel)
        omega = (1-p)/(2*(1+p))
        gen = Matrix([1,omega*(1+p*p)/(2*p),omega])
        for component in orbit.subs(t,0)*gen:
            eq(component, 0, "stationary horizon line")
        eq((gen.T*orbit.diff(t)*gen)[0].subs(t,0),0,"degenerate")
        a0 = -4/(1-p)**2
        a1 = -4*p*(1+p*p)/(D*(1-p)**2)
        shift = gen*(a0/t**2+a1/t) + Matrix([0,1/t,0])
        gti = (orbit*shift).applyfunc(cancel)
        gtt = cancel((shift.T*gti)[0] - pref/value(G(y)))
        for entry in [*gti, gtt]:
            val = entry.subs(t,0)
            if val.is_finite is not True:
                raise ArithmeticError("unremoved pole")
        if (gen.T*gti)[0].subs(t,0) <= 0:
            raise ArithmeticError("wrong generator normalization")
        # Exact full inverse at a regular exterior point.
        t0 = (1/p-1)/3
        inv = orbit.subs(t,t0).inv()
        lm = q-(1+p*p)*k/(2*p)
        label = Matrix([0,k,lm])
        fac = 2*hp/(X0-t+1/p)**2
        calc = (X(x)+Y(y)).subs(S).subs({a:p,x:X0,y:t0-1/p})
        eq((label.T*inv*label)[0]*fac.subs(t,t0),calc, "full orbit inverse")
    print("Full five-dimensional ring orbit block, regular chart poles and future sign at three cuts")


def band():
    # At a = 1/3 the momentum ratio is 5/3. Both signs occur for real
    # fields. The negative product can overwhelm both squares.
    for j in [2, 7, 31, 97]:
        w = Q(1,j)
        n1, h = j*j, -j
        if not w*w*n1 <= abs(h) <= n1:
            raise ArithmeticError("not in example band")
        if h*h+h*n1+w*w*n1*n1 >= 0 and j > 2:
            raise ArithmeticError("expected negative sign")
    print("Mixed sign tests include a genuinely negative range")


if __name__ == "__main__":
    r["check_metric"]()
    potential()
    coordinates()
    band()
