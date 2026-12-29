"""Exact scalar ring spectrum. No numerical eigensolver is used."""
from collections import defaultdict
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

from sympy import Poly, Rational as R, cancel, diff, together, symbols

D = run_path(str(Path(__file__).resolve().parents[1]/'TimelikeTubes'/'check.py'))
a, b, u, v, l, n, x, y, G, X, Y, eq, require = [
    D[k] for k in "a b u v l n x y G X Y eq require".split()]
t, r, q, z, m, s = symbols("t r q z m s")  # t=X, r=radial v
d = 1-a*b
P = (1-t*t)*(1-q*t)
Q = r*(r+q)*(1-r*r)
F = 1+t*r
w = 1-q*t
p = z+q*q
U = w/(1-t*t)+((q+z*t)**2-z*z*w*w)/((1+z)**2*w)
W = m*m*r*(r+q)/(1-r*r)-p*r/(r+q)


def transform():
    D["check_metric"]()
    h = (a-b)/d
    sub = {n: a*b, l: a+b}
    tx = (x+a)/(1+a*x)
    ry = -(1+a*y)/(y+a)
    eq(diff(tx, x)*diff(ry, y)/F.subs({t: tx, r: ry})**2,
       1/(x-y)**2, "density")
    eq(G(x).subs(sub)*diff(tx, x)**2, d*P.subs({q: h, t: tx}), "P")
    eq(-G(y).subs(sub)*diff(ry, y)**2, d*Q.subs({q: h, r: ry}), "Q")
    eq(-F*(diff(P*r/F**2,t)+diff(Q*t/F**2,r)),
       -q*t+2*r*r+q*r, "conjugation")
    sc = b*(1+a*a)/(a+b)
    aspect = sc**2/(a*b)
    L = a+1/a
    j = cancel(1-h*L)
    eq(j, (b-a**3)/(a*d), "aspect sign")
    eq(1+((L*L-4)*j)/(1+j)**2, aspect, "horizon ratio")
    eq(L*L*(j+h*h)/(1+j)**2, aspect, "horizon ratio 2")
    sub.update({u: 1, v: -sc})
    # Compare each rational summand up to an additive constant.
    # Substituting after cancellation keeps the algebra small.
    partx = cancel(X(x).subs(sub)/d**3)
    party = cancel(Y(y).subs(sub)/d**3)
    angular = cancel(together(U.subs({q: h, z: j, t: tx})))
    radial = cancel(W.subs({q: h, z: j, m: 1, r: ry})
                    + (aspect-1)*ry*(ry+h)/(1-ry**2))
    shift = cancel(partx.subs(x,0)-angular.subs(x,0))
    eq(partx-angular, shift, "angular separation")
    eq(party-radial, -shift, "radial separation")
    print("Exact inverse, Jacobian, conjugation, horizon ratio and separated potentials")


def bernstein(poly, box):
    """Convert one direction at a time using binomial translation and elevation."""
    base = Poly(poly, *box)
    h = base.as_dict()
    degrees = base.degree_list()
    for j, (degree, (l0,h0)) in enumerate(zip(degrees,box.values())):
        w0 = [[sum(R(comb(i,k)*comb(r0,k),comb(degree,k))*
                   l0**(i-k)*(h0-l0)**k for k in range(min(i,r0)+1))
               for r0 in range(degree+1)] for i in range(degree+1)]
        g = defaultdict(int)
        for exp, coeff in h.items():
            for i, y0 in enumerate(w0[exp[j]]):
                g[exp[:j]+(i,)+exp[j+1:]] += y0*coeff
        h = dict(g)
    grid = product(*(range(n+1) for n in degrees))
    values = [h.get(k,0) for k in grid]
    require(min(values)>0,(degrees,min(values)))
    return len(values),min(values)


def derivative():
    # s=-dq/dz. Both expressions are affine in s and multi-affine
    # with respect to s and the inverse square of the azimuthal number.
    def rate(f):
        return (1-2*q*s)*f-p*(diff(f,z)-s*diff(f,q))

    counts,mins = 0, []
    mult = (1+z)**3*w*w*(1-t*t)
    for f0 in [U, U-q*t]:
        C = cancel(together(mult*(rate(f0)-R(1,2))))
        for s0, xt in product([0,R(1,2)],[(-1,0),(0,1)]):
            k0,lo = bernstein(C.subs(s,s0), {t:xt,q:(0,R(1,8)),z:(R(3,4),1)})
            counts += k0
            mins.append(lo)
    for s0 in [0,R(1,2)]:
        k0,lo = bernstein((rate(w)-R(1,4)).subs(s,s0),
                          {t:(-1,1),q:(0,R(1,8)),z:(R(3,4),1)})
        counts += k0
        mins.append(lo)
    print("Angular derivative Bernstein coefficients:",counts,"minimum",min(mins))


def threshold():
    k = symbols("k")
    A = r*r*(1-r*r)
    eq(diff(A/(2*r),r)-A/(4*r*r)+2*r*r,R(1,4)+3*r*r/4,
       "Hardy remainder")
    eq(U.subs({q:0,z:1}),1/(1-t*t)-(1-t*t)/4,"spheroidal")
    B = -k*t/(1-t*t)
    eq(-diff((1-t*t)*B,t)-(1-t*t)*B**2+k*k/(1-t*t), k*(k+1),
       "ground state")
    J = (1-t*t)+t*2*(k+1)*(1-t*t)*B/k
    eq(J,1-(2*k+3)*t*t,"second moment")
    gap = k*k-R(1,4)-(k*(k+1)-k*k/4+k*k/(4*(2*k+3)))
    poly = Poly(cancel(4*(2*k+3)*gap).subs(k,r+5),r)
    require(min(poly.all_coeffs())>0, "strict supercriticality for k >= 5")
    print("Sharp Hardy remainder, angular threshold polynomial",poly.as_expr())


if __name__=='__main__':
    derivative()
    threshold()
    transform()
