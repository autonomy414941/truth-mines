#!/usr/bin/env python3
"""Adversarial checks for the proof.  Run with Python 3, SymPy and mpmath.

Finite checks do not certify infinite Euler products, a fixed point, or a
counterexample to automorphic GRH. No network access or external datasets.
"""
from fractions import Fraction as Q
from itertools import product
import mpmath as mp
import sympy as sp


def require(ok, note):
    if not ok:
        raise ArithmeticError(note)


def exponents():
    # The log is absorbed into the factor 40 p^(-7/20).
    y = Q(1, 2) - Q(3, 20)
    require(y == Q(3, 8) - Q(1, 40), 'log absorption')
    for k in range(1, 32):
        require(y * (k + max(3-k, 0)) >= Q(21, 20), 'Euler majorant')
    require(1 - Q(3, 20) - Q(1, 8) == Q(29, 40), 'kernel strip')
    require(3 * (Q(1, 2) - Q(1, 6)) == 1, 'summability endpoint')
    require((Q(1, 10) * 9)**2 == Q(81, 100), 'logarithm margin')
    print('nonlinear majorant, strip and endpoint checks passed')


def cauchy_jump():
    # Independent quadrature of the jump using JUST the displacement datum.
    # The isolated even logarithm is holomorphic to the right of the
    # verticals. Closing to the right predicts log P outside, zero inside.
    mp.mp.dps = 40
    a, b = mp.mpf('0.1'), mp.mpf('0.014')
    theta, c = mp.mpf('0.125'), mp.mpf(1)/9
    def boundary(z):
        return mp.log1p(-a*a/(z*z))-mp.log1p(b*b/(z*z))
    def C(x,z):
        def integrand(t):
            w = x+1j*t
            return boundary(w)*(1/(z-w)-1/(z+w))/(2*mp.pi)
        y=abs(z.imag)
        cut=sorted(set([-mp.inf,-4,-1,-y,0,y,1,4,mp.inf]))
        return mp.quad(integrand,cut)
    err = []
    for z in [mp.mpc('0.118','0.071'),mp.mpc('0.119','-0.043'),
              mp.mpc('0.6','0.17'),mp.mpc('0.0','0.2')]:
        left,right=C(c,z),C(theta,z)
        err.extend([abs(left - (boundary(z) if z.real>c else 0)),
                    abs(right - (boundary(z) if z.real>theta else 0))])
        if c<z.real<theta:
            err.append(abs(left-right-boundary(z)))
            require(abs(right-left-boundary(z))>mp.mpf('0.01'),'wrong jump sign')
        if z.real==0:
            err.append(abs(C(theta,-z)-right))
    require(max(err)<mp.mpf('1e-28'), 'Cauchy displacement jump')
    print('Cauchy boundary, max quadrature residual', mp.nstr(max(err),5))


def displacement():
    # Use an analytic family with moving zeros and a nonconstant derivative.
    # The wrong denominator leaves an actual pole when the input moves.
    mp.mp.dps=50
    a=mp.mpf('0.1')
    worst=mp.mpf(0)
    for v in [40,140,700,3000,18000]:
        base=mp.pi/(2*v)
        for delta in [mp.mpf('0.1'),mp.mpf('-0.1'),mp.mpf('0.5')]:
            def F(z): return delta*z/(1+z)
            def B(z): return mp.exp(v*z+F(z))
            def phase(t): return v*t+delta*t/(1+t*t)
            b=mp.findroot(lambda t:phase(t)-mp.pi/2,base)
            require(0<b<mp.mpf(1)/9, 'pair on correct side of contour')
            require(abs(b-base) <= abs(delta)*base/(v-abs(delta)), 'motion bound')
            def old(z): return B(z)+B(-z)
            def moved(z): return old(z)*(z*z-a*a)/(z*z+b*b)
            for s in [1,-1]:
                z = 1j*s*b
                worst=max(worst,abs(old(z)))
                require(abs(old(1j*s*base))>mp.mpf('1e-7'),'frozen pole mutation')
                limit=mp.diff(old,z)*(z*z-a*a)/(2*z)
                require(abs(limit)>mp.mpf('1e-8'), 'removable point stays nonzero')
                u=mp.mpf('1e-19')
                worst=max(worst,abs(moved(z+u)/limit-1))
                require(moved(s*a)==0 and abs(mp.diff(moved,s*a))>1,'simple target')
                require(abs(moved(s*a/2)/moved(-s*a/2)-1)<mp.mpf('1e-38'),'reflection')
            for j in range(1,5):
                t=mp.findroot(lambda s:phase(s)-(j+mp.mpf('0.5'))*mp.pi,(2*j+1)*base)
                worst=max(worst,abs(moved(1j*t)))
    require(worst<mp.mpf('1e-13'),'pair displacement')
    print('moving pair, max limit or zero residual',mp.nstr(worst,6))


def fixed_rank():
    # Directly find all roots on semicircles. Use neither polynomial
    # root software nor the recurrence for power traces.
    mp.mp.dps=65
    def shape(b):
        return (1-mp.cos(mp.pi/b))/32
    def full(b,x,y,t,sgn):
        def f(a):
            return 2*(mp.cos(b*a)-(1+x)*mp.cos((b-1)*a)
                      +(x-y/2)*mp.cos((b-2)*a))+t
        q=[j*mp.pi/b for j in range(b+1)]
        out=[]
        for j in range(b):
            lo,hi=q[j:j+2]
            require(f(lo)*f(hi)<0,'endpoint signs')
            for _ in range(204):
                mid=(lo+hi)/2
                if (-1)**j*f(mid)>0:
                    lo=mid
                else:
                    hi=mid
            z=mp.expj((lo+hi)/2)
            out.extend((sgn*z,sgn*mp.conj(z)))
        return out
    def P(z,b,x,y,t):
        return (z**(2*b)+1-(1+x)*(z**(2*b-1)+z)
                +(x-y/2)*(z**(2*b-2)+z*z)+t*z**b)
    err=[]
    for b,sgn in product([7,8,17],[-1,1]):
        h=shape(b)
        for u,vv,r in [(0,0,10),(1,-1,10),(-1,1,11),(1,1,11)]:
            x,y,t=u*h,vv*h,r*h
            v=full(b,x,y,t,sgn)
            d=len(v)
            require(d==2*b,'size')
            require(min(abs(z-w) for j,z in enumerate(v)
                        for w in v[:j])>h/100,'repeat')
            err += [abs(mp.fprod(v)-1), max(abs(abs(z)-1) for z in v),
                    max(abs(P(sgn*z,b,x,y,t)) for z in v)]
            sym=[a*c for i,a in enumerate(v) for c in v[i:]]
            alt=[a*c for i,a in enumerate(v) for c in v[i+1:]]
            require((len(sym),len(alt))==(d*(d+1)//2,d*(d-1)//2),'row dimension')
            err += [abs(mp.fprod(sym)-1),abs(mp.fprod(alt)-1)]
            for k in [1,2,3,4,5,6,b,2*b]:
                t1=mp.fsum(z**k for z in v)
                t2=mp.fsum(z**(2*k) for z in v)
                s=mp.fsum(z**k for z in sym)
                w=mp.fsum(z**k for z in alt)
                err += [abs(2*s-t1**2-t2),abs(2*w-t1**2+t2),abs(s+w-abs(t1)**2)]
                if k==1:
                    err += [abs(t1-sgn*(1+x)),abs(t2-1-y-x*x),
                            abs(s-1-x-x*x-y/2),abs(w-x+y/2)]
                if x==y==0 and k<=6:
                    err += [abs(t1-sgn**k)]
                if x==y==0 and k<=3:
                    err += [abs(s-1),abs(w)]
            # Check avoidance under a simultaneous displacement saturating
            # both componentwise Lipschitz bounds.
            dt=(21-2*r)*h
            for sx,sy in product([1,-1],repeat=2):
                require(min(abs(P(sgn*z,b,x+sx*dt/10,y+sy*dt/10,t+dt))
                            for z in v)>abs(dt)*mp.mpf('0.49'),'collision')
        # t=0 destroys simplicity, and at b=6 the central coefficient
        # collides with the sixth power sum.
        require(abs(P(1,b,0,0,0))+abs(mp.diff(lambda z:P(z,b,0,0,0),1))
                <mp.mpf('1e-50'),'double-root mutation')
    v=full(6,mp.mpf(0),mp.mpf(0),10*shape(6),1)
    require(abs(mp.fsum(z**6 for z in v)-1)>shape(6),'sixth moment mutation')
    require(max(err)<mp.mpf('1e-54'),'fixed-rank Euler realization')
    print('simple local roots and both squares, 24 signed systems, max error',mp.nstr(max(err),5))
    print('free-variable separation, zero-middle and degree-12 mutations checked')
    # Work on the two groups of units modulo distinct primes.
    # The first carries the quadratic and the second every test character.
    # Reduce integer polynomials modulo the cyclotomic polynomial.
    X=sp.Symbol('X')
    exc=0
    for ell,q in [(5,7),(7,5),(11,13)]:
        phi=sp.cyclotomic_poly(q-1,X)
        g=sp.primitive_root(q)
        units=list(range(1,ell))
        sums=[sp.zeros(3) for _ in range(q-1)]
        for a,b in product(units,range(q-1)):
            u=next(i for i in range(1,ell*q) if i%ell==a and i%q==pow(g,b,q))
            c=sp.legendre_symbol(u,ell)
            J=sp.Matrix([[c,0],[1,Q(1,2)],[1,Q(-1,2)]])
            V=sp.Matrix([[c,Q(1,2),Q(1,2)],[0,1,-1]])
            for j in range(q-1):
                sums[j]+=J*V*X**((b*j)%(q-1))
            if ell==5:
                exc+=(J*V)[1,0]*c
        for j,S in enumerate(sums):
            for i in range(3):
                for k in range(3):
                    want=(ell-1)*(q-1) if i==k and j==0 else 0
                    require(sp.rem(S[i,k]-want,phi,X)==0,'exact residue')
    require(exc==24,'allowing the excluded quadratic creates a mixed pole')
    print('Dirichlet residues by exact cyclotomic arithmetic, mixed-pole mutation detected')


def nonreal_jump():
    mp.mp.dps=42
    def f(j,w):
        return (1+mp.j*j)/((w+1+mp.j*j/3)**2)
    def C(v,j,z):
        def integrand(t):
            w=v+mp.j*t
            return (f(j,w)/(z-w)-f(-j,w)/(z+w))/(2*mp.pi)
        y=abs(z.imag)
        return mp.quad(integrand,[-mp.inf,-4,-1,-y,0,y,1,4,mp.inf])
    a,b=mp.mpf(1)/9,mp.mpf(1)/8
    errs=[]
    for j in [-1,1]:
        z=mp.mpc((a+b)/2,'0.171')
        errs += [abs(C(a,j,z)-C(b,j,z)-f(j,z)),abs(C(a,j,z)-C(a,-j,-z)),
                 abs(C(a,-j,mp.conj(z))-mp.conj(C(a,j,z)))]
        require(abs(C(a,j,z)-C(a,j,-z))>mp.mpf('0.00001'),'conjugate label mutation')
    require(max(errs)<mp.mpf('1e-31'),'non-real Cauchy pair')
    print('nonreal row reflection and jump, max residual',mp.nstr(max(errs),5))



if __name__ == '__main__':
    for test in (exponents, cauchy_jump, displacement, fixed_rank, nonreal_jump):
        test()
    print('All finite checks passed')
