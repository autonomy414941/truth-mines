#!/usr/bin/env python3
"""Adversarial checks for the proof.  Run with Python 3, SymPy and mpmath.

Finite checks do not certify infinite Euler products, a fixed point, or a
counterexample to automorphic GRH. No network access or external datasets.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod, factorial
from random import Random
import mpmath as mp
import sympy as sp


def require(ok, note):
    if not ok:
        raise ArithmeticError(note)


def test_power_sums():
    # Exhaust actual signed permutations in the smallest block model used
    # here for squares. Omega = F_3, H = {+-1}.  Not used for higher degrees.
    values = defaultdict(Counter)
    signs = list(product((-1, 1), repeat=6))
    n = 0
    for h, v, b, eps in product((1, -1), range(3), product(range(2), repeat=3), signs):
        perm = [2 * ((h*i+v) % 3) + (t+b[i]) % 2
                for i in range(3) for t in range(2)]
        x = sum(eps[i] for i in range(6) if perm[i] == i)
        y = sum(eps[i]*eps[perm[i]] for i in range(6) if perm[perm[i]] == i)
        # Independent checks on symmetric and exterior square basis traces
        sy, ex = sum(perm[i] == i for i in range(6)), 0
        for i in range(6):
            for j in range(i):
                if {perm[i],perm[j]} == {i,j}:
                    sy += eps[i]*eps[j]
                    ex += eps[i]*eps[j]*(1 if perm[i]==i else -1)
        require((2*sy,2*ex) == (x*x+y,x*x-y), 'square trace formulas')
        values[(h, sum(b)%2, prod(eps))][x, y] += 1
        n += 1
    # Matrix of derivatives for Std, Sym^2_0, wedge^2
    gx = sp.symbols('x')
    jac = sp.Matrix([[1,0],[gx,Q(1,2)],[gx,Q(-1,2)]])
    require(jac.subs(gx,0).rank()==2, 'the old point is insufficient')
    expect = sp.Matrix([[1,0,0],[0,Q(5,4),Q(3,4)],[0,Q(3,4),Q(5,4)]])
    for c, counts in values.items():
        gram = sp.zeros(3)
        for (x,y), count in counts.items():
            j = jac.subs(gx, x)
            gram += j*j.T*count
        gram /= sum(counts.values())
        require(gram == expect and gram.det()==1, 'conditional right inverse')
        require(gram*expect.inv() == sp.eye(3), 'residue identity')
        require(sum(cnt*x for (x,y),cnt in counts.items())==0,'trace mean')
        require(sum(cnt*(x*x-y) for (x,y),cnt in counts.items())==0,'wedge mean')
    require((n, len(values)) == (3072,8), 'exhaustion')
    # Mutation. A cyclic block translation alone can have a fiber with
    # no fixed point. In this case the third equation cannot be solved.
    require((jac.subs(gx,0)*jac.subs(gx,0).T).det()==0, 'fixed-point obstruction')
    print(f'signed permutations {n}, cosets {len(values)}. Square residues exact')


def rotation_grid():
    # Check the coset and rotation gadget. No expansion of the huge wreath group.
    rng = Random(6504505)
    checks = 0
    for r, m, ell, q in [(2,1,3,7),(3,2,5,31),(4,3,11,23),(5,4,17,103),(6,4,17,103)]:
        require(ell>max(m*m,r,2) and q>r*r+2 and (q-1)%ell==0
                and sp.isprime(ell) and sp.isprime(q),'prime data')
        N = lcm(*range(1,r+1))
        while N <= r*(r+1):
            N *= 2
        forms = [(1,i) for i in range(ell)]+[(0,1)]
        for a,b in product(range(ell), repeat=2):
            nf = sum((a*u+b*v)%ell==0 for u,v in forms)
            require(nf == (len(forms) if a==b==0 else 1), 'projective blocking')
        good = {z for z in range(N) if N//gcd(z,N)>r}
        for b in range(N):
            require(any((b-z)%N in good for z in good), 'two spare rotations')
        for _ in range(220):
            h1,h2 = rng.randrange(ell),rng.randrange(ell)
            fixed = q**(ell+1) if h1==h2==0 else q
            grid = [rng.randrange(r+1) for _ in range(r)]
            wanted = rng.randrange(N)
            delta = rng.choice([-1,1])
            rot = [N//j for j in range(1,r+1) for _ in range(grid[j-1])]
            spare = fixed-2-len(rot)
            require(spare>=0, 'spare count')
            rem = (wanted-sum(rot)-spare)%N
            z = next(x for x in good if (rem-x)%N in good)
            rot += [z,(rem-z)%N]
            require((sum(rot)+spare)%N==wanted, 'prescribed translation sum')
            for k in range(1,r+1):
                value = 0
                for j,z in enumerate(rot):
                    length = N//gcd(z,N)
                    if k%length==0:
                        value += N
                        if j==len(rot)-1:
                            value += length*(delta**(k//length)-1)
                require(value==N*sum(grid[i-1] for i in range(1,r+1) if k%i==0),
                        'triangular trace grid')
                checks += 1
    # A single spare block cannot realize a prescribed zero translation.
    require(0 not in good, 'one spare fails')
    print(f'conditional grid {checks} exact traces with both total signs')


def parts(t, k=None):
    if t==0:
        yield ()
    else:
        for a in range(min(t,t if k is None else k),0,-1):
            for p in parts(t-a, a):
                yield (a,)+p


def weyl(part, n):
    # Weyl dimension of the corresponding harmonic tensors in B and D.
    rank = n//2
    rho = [Q(n,2)-j-1 for j in range(rank)]
    v = [u+(part[j] if j<len(part) else 0) for j,u in enumerate(rho)]
    d = prod(u/w for u,w in zip(v,rho)) if n%2 else Q(1)
    for i in range(rank):
        for j in range(i):
            d *= (v[j]**2-v[i]**2)/(rho[j]**2-rho[i]**2)
    return d


def harmonic():
    # Construct actual orthogonal characters by the orthogonal
    # Jacobi-Trudi formula. Check dimensions independently in B and D.
    r = 7
    p = sp.symbols('p1:'+str(r+1))
    h = defaultdict(lambda: sp.Integer(0))
    h[0] = sp.Integer(1)
    for i in range(1,r+1):
        h[i] = sp.expand(sum(p[j-1]*h[i-j] for j in range(1,i+1))/i)
    table, labels = [], []
    for b in range(1,r+1):
        for lam in parts(b):
            d = len(lam)
            mat = sp.Matrix(d,d, lambda i,j: h[lam[i]-i+j]-h[lam[i]-i-j-2])
            # Laplace expansion on a sparse row, avoiding enormous
            # intermediate expressions in a generic symbolic determinant.
            def det(T):
                if T.rows==0:
                    return sp.Integer(1)
                i = min(range(T.rows),key=lambda i: sum(v!=0 for v in T.row(i)))
                return sp.expand(sum((-1)**(i+j)*T[i,j]*det(T.minor_submatrix(i,j))
                                     for j in range(T.cols) if T[i,j]!=0))
            poly = det(mat)
            for n in [2*r+2,2*r+3,2*r+6,2*r+7]:
                require(poly.subs(dict.fromkeys(p,n))==weyl(lam,n), 'Weyl dimension')
            table.append(poly)
            labels.append(lam)
    require(table[0]==p[0] and table[1]+table[2]+1==p[0]**2, 'pole summand')
    # Stack the coefficients of all partial derivatives after the
    # invertible linear grid substitution. An exact coefficient Gram matrix.
    N = 840
    sub = dict(zip(p,[N*sum(p[j-1] for j in range(1,i+1) if i%j==0)
                      for i in range(1,r+1)]))
    coefficients = defaultdict(lambda: [0]*len(labels))
    for row,poly in enumerate(table):
        for j,u in enumerate(p):
            dp = sp.Poly(sp.diff(poly,u).subs(sub, simultaneous=True),*p)
            for powers,val in dp.terms():
                coefficients[j,powers][row] = val
    M = sp.Matrix(list(coefficients.values()))
    require(M.to_DM().rank()==len(labels), 'gradient separates all labels')
    print(f'harmonic dimensions {len(labels)*4}, gradient rank {len(labels)} exact')
    # At x=0 a pair of square tests is invisible in the standard linearization.
    old = sp.Matrix([sp.diff(t,p[0]) for t in table[:3]])
    require(old.subs(p[0],0).T==sp.Matrix([[1,0,0]]), 'gradient mutation')


def local_jets():
    # Exact trace coordinate Jacobian for the reserve pairs. The roots can
    # be moved to disjoint nearby pairs by the inverse function theorem.
    X = sp.Symbol('x')
    f = [sp.Integer(2),X]
    for j in range(2,19):
        f.append(sp.expand(X*f[j-1]-f[j-2]))
    for n in [3,6,9,12,15,18]:
        x = [Q(2*j-n,n) for j in range(n)]
        D = sp.Matrix(n,n,lambda i,j: sp.diff(f[i+1],X).subs(X,x[j]))
        v = prod(x[i]-x[j] for i in range(n) for j in range(i))
        require(D.det(method='domain-ge')==factorial(n)*v and v!=0, 'Vandermonde identity')
        D[:,1] = D[:,0]
        require(D.det(method='domain-ge')==0, 'duplicate pair must fail')
    print('Vandermonde through 18, repeated-pair mutations detected')


def exponents():
    theta=Q(1,8)
    def powers(t):
        return (Q(3,2)-3*t,Q(3,2)-3*t,2-4*t,4*(Q(1,2)-t))
    require(min(powers(theta))==Q(9,8), 'summability slack')
    require(min(powers(Q(1,6)))==1, 'strict endpoint failure')
    require(1-2*theta>Q(1,2) and Q(1,10)<Q(9,80)<theta,'strip margins')
    print('strict prime-sum exponents and endpoint mutation checked')


def cauchy_jump():
    # Independent quadrature of (20) using JUST the displacement datum.
    # The isolated even logarithm is holomorphic to the right of the
    # verticals. Closing to the right predicts log P outside, zero inside.
    mp.mp.dps = 40
    a, b = mp.mpf('0.1'), mp.mpf('0.014')
    theta, c = mp.mpf('0.125'), mp.mpf('0.1125')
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
            require(0<b<mp.mpf('0.1125'), 'pair on correct side of contour')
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


def inverse_design():
    # Independent finite nonlinear stress test of the derivative inversion
    # in (16). Includes the two signs of the displacement and non-real twists.
    mp.mp.dps = 90
    wanted=mp.matrix(['0.13','-0.17','0.23'])
    dets=[]
    for s in [1,-1]:
        J=mp.matrix([[1,0],[s,mp.mpf('0.5')],[s,mp.mpf('-0.5')]])
        dets.append(J)
    T=sum((J*J.T for J in dets),mp.zeros(3))/2
    def traces(x,y):
        return mp.matrix([x,(x*x+y)/2-1,(x*x-y)/2])
    ratios=[]
    for k in [3,6,12,18]:
        eta=mp.power(10,-k)
        avg=mp.zeros(3,1)
        for s,J in zip([1,-1],dets):
            dx,dy=J.T*(T**-1)*wanted*eta
            avg+=(traces(s+dx,mp.mpf(3)+dy)-traces(mp.mpf(s),mp.mpf(3)))/2
        ratios.append(mp.norm(avg-wanted*eta)/(eta**2))
    require(max(ratios)-min(ratios)<mp.mpf('1e-22') and min(ratios)>0,
            'quadratic nonlinear remainder')
    # Nonreal unitary characters on a cyclic group. Omission of the
    # conjugate exchanges a twist with its inverse and breaks the residue.
    for n in [3,5,7,9]:
        M=mp.matrix([[mp.expj(2*mp.pi*j*k/n) for k in range(n)] for j in range(n)])
        require(mp.norm(M*M.H/n-mp.eye(n))<mp.mpf('1e-35'),'twist residue')
        require(mp.norm(M*M.T/n-mp.eye(n))>1, 'conjugation mutation')
    print('nonlinear residue correction, error / step^2 =',mp.nstr(ratios[0],10))


if __name__=='__main__':
    for test in [test_power_sums, rotation_grid, harmonic, local_jets, exponents,
                 inverse_design, cauchy_jump, displacement]:
        test()
    print('All finite checks passed')
