"""Checks for exponentially close Wilson quadratures with unlike Fisher zeros.
No modified quadrature is a proposed Wilson measure.
"""
from itertools import combinations, product
from math import pi, sqrt, exp
from collections import defaultdict
import numpy as np
import mpmath as mp


def need(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def guards():
    # Each flat coordinate stack is specified by two axes and two bases.
    # For each twisted target use two prescribed links, on opposite sides
    # and at different transverse coordinates. No other stack touches both.
    count = 0
    for L in (4, 6, 8, 14):
        def incident(mu, x):
            out = set()
            for nu in range(4):
                if mu == nu:
                    continue
                a, b = sorted((mu, nu))
                for shift in (0, -1):
                    v = list(x)
                    v[nu] = (v[nu]+shift) % L
                    out.add((a, b, v[a], v[b]))
            return out
        for a,b in combinations(range(4),2):
            for i,j in product(range(L),repeat=2):
                x = [0]*4
                x[a], x[b] = i, j
                y = [L//2]*4
                y[a], y[b] = i, (j+1)%L
                need(incident(a, x)&incident(a, y) == {(a,b,i,j)})
                # A single guard leaves other stacks touching that link.
                need(len(incident(a, x)) == 6)
                count += 1
    print(count, "stack isolation pairs, single-guard foil passed")


def packing():
    # Exact assignment with one modular sum per orientation.
    L, radius = 104, 3
    sites = defaultdict(set)
    occupied = {}
    cells = L//(radius+1)
    def key(x):
        return tuple(t//(radius+1) for t in x)
    neighbors = {i: ((i-1)%cells,i,(i+1)%cells) for i in range(cells)}
    for label, (a, b) in enumerate(combinations(range(4),2)):
        c, d = sorted(set(range(4))-{a,b})
        color = (4*radius+1)*label
        for i,j in product(range(L),repeat=2):
            z = (a,b,i,j)
            v = [0]*4
            v[a],v[b] = i,j
            v[c] = (radius+1)*(i+(2*radius+1)*j)%L
            v[d] = (color-sum(v))%L
            x = tuple(v)
            for k in product(*(neighbors[q] for q in key(x))):
                for old in sites.get(k,()):
                    need(any(min(abs(p-q),L-abs(p-q)) > radius
                             for p,q in zip(occupied[old],x)), old,z)
            sites[key(x)].add(z)
            occupied[z] = x
    need(len(occupied)==6*L*L)
    print(len(occupied), "ordinary-target separated sites by modular sums")


def filters():
    mp.mp.dps = 90
    test = [mp.mpf(0), mp.mpf("1.07"),mp.mpf("2.18"),mp.mpf(4)]
    a = mp.mpf(1)/(16*(len(test)+1))
    coeff = {0: mp.mpf(1)}
    for t in test:
        for _ in range(2):
            ans = defaultdict(mp.mpf)
            for i,u in coeff.items():
                ans[i-1] += u/2
                ans[i] -= u*mp.cosh(t*a)
                ans[i+1] += u/2
            coeff = dict(ans)
    need((max(coeff)+1)*a < mp.mpf('.25'))
    def direct(z):
        return sum(u*mp.exp(i*a*z) for i,u in coeff.items())*(mp.sinh(a*z)/(a*z) if z else 1)
    def factor(z):
        return (mp.sinh(a*z)/(a*z) if z else 1)*mp.fprod((mp.cosh(a*z)-mp.cosh(a*t))**2 for t in test)
    for t in test:
        need(abs(direct(t))+abs(mp.diff(direct,t)) < mp.mpf("1e-82"))
    for z in (-2, 3, mp.mpc("2.18",".12"),mp.mpc("2.18",".2917")):
        need(abs(direct(z)-factor(z)) < mp.mpf("1e-81"))
        need(abs(factor(z)) > mp.mpf("1e-50"))
    # Dropping the square can change the sign on the real axis.
    need(mp.fprod(mp.cosh(a)-mp.cosh(a*t) for t in test)<0)
    print("compact signed density, real double zeros and unsquared foil passed")


def harmonic():
    # Chebyshev integration on S^3 for a traceless guard. Given the
    # axial component u the orthogonal part is uniform on S^2.
    k = np.arange(1,121)
    u = np.cos(pi*k/121)
    weights = (2/121.)*np.sin(pi*k/121)**2
    def value(z, alpha):
        rec = 0j
        for j in (0, 1, 2):
            for sign in (1., -1.):
                w = np.zeros((len(u), 3))
                w[:, j] = sign*np.sqrt(1-u*u)
                proj = np.cos(alpha)*u-np.sin(alpha)*w[:,0]
                side = np.sin(alpha)*u+np.cos(alpha)*w[:,0]
                field = side**2-(1-proj**2)/3.
                rec += (weights*field)@np.exp(z*u)/6
        return rec
    for alpha in (0., .2, .5, 1., 2.1):
        for z in (1., -2., 7.5, 3+.5j, 12+1.5j, 8-1.4j):
            exact = complex(2*mp.besseli(3,z)/z)*(2/3)*np.sin(alpha)**2
            need(abs(value(z,alpha)-exact) <= 1.e-13*max(1., np.exp(np.real(z))))
    # Residual direction for five aligned and one orthogonal staple.
    A = np.array([5.,1.]); D = np.array([5.,-1.])
    need(1-(A@D)**2/((A@A)*(D@D)) > .14 and np.linalg.norm(A)*.292 < pi/2)
    print("30 spherical-harmonic guard quadratures passed")


def vertical():
    # Numerical winding on the specified circles. Work with the
    # normalized two-exponential expression, including nonzero errors.
    for V in (28**4, 64**4, 128**4):
        gap = .04*V
        for height in (.112,.181,.26):
            k = round((height*gap/pi-1)/2)
            for offset in (-.009,.009):
                rho = .25
                p = np.linspace(0,2*pi,400)
                h = (2*k+1)*pi*1j+rho*np.exp(1j*p)
                s = h/gap
                a = (np.exp(.001*s)+np.exp(-.0009*s))/2
                b = np.exp(.0006*(s+2.18))
                W = a+(1+offset)*np.exp(h)*b+.0001*np.exp(.6*h)
                need(min(abs(W)) > .19)
                need(max(abs(W-1-np.exp(h))) < .02)
                winding = np.unwrap(np.angle(W))
                need(abs((winding[-1]-winding[0])/(2*pi)-1) < 1.e-10)
    # If both windows occupy essentially the same location there is
    # no volume-order oscillation on a bounded imaginary interval.
    need(.02*.292 < pi)
    print("18 vertical-circle winding checks passed")


if __name__ == "__main__":
    guards()
    packing()
    filters()
    harmonic()
    vertical()
