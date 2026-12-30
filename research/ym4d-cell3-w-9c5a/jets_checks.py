"""Ward jets, flat derivative transport and complex-pole checks."""
from itertools import product, combinations, permutations
from math import pi
import numpy as np
from scipy.linalg import block_diag
from gaussian_checks import symbol
from stencil import check, OFFSETS, E
from flux_checks import dagger

res = np.array(list(product((0,1), repeat=4)))
directions = list(range(4))


def grad(q):
    return np.exp(1j*q)-1.


def precision(E, q):
    a = 1./E
    h = grad(q)
    return np.diag(a)-np.outer(a*h, a*h.conj())/np.dot(abs(h)**2,a)


def odd(q):
    # A transverse first-order analytic germ that violates inversion.
    # The fourth variable is absent. In each product the two curls
    # annihilate the exact forward lattice gradient.
    z = np.exp(1j*q)
    h = z-1
    T = np.zeros((4,4),complex)
    for a,b,c in permutations(range(3)):
        T[a,b] = (1 if b == (a+1)%3 else -1)*z[a]*h[c]
    return (T+dagger(T))/2


def test_form(q, mode):
    if mode == 'odd':
        return odd(q)
    if mode == 'mass':
        return np.eye(4)
    h = grad(q)
    return (abs(h)**2).sum()*np.eye(4)-np.outer(h,h.conj())


def one_step(q):
    # Per unitary Bloch amplitude on the 16 aliases.
    ps = (q+2*pi*res)/2
    full, straight = [], []
    for p in ps:
        H = np.zeros(4,complex)
        prefixes = {}
        for z in OFFSETS:
            t = sum(map(abs,z))
            r = np.zeros(4,complex)
            for d in range(4):
                if z[d]:
                    y = tuple(z-z[d]*E[d])
                    r += prefixes[y]/t
                    r[d] += z[d]*np.exp(1j*p@(y if z[d]>0 else z))/t
            prefixes[z] = r
            H += 2.**(-4-t)*r
        S = np.diag((1.+np.exp(1j*p))*np.prod(np.cos(p/2)**2))
        C = S-np.outer(grad(q),H)
        check(np.max(abs(C@grad(p)-grad(q))) < 1.e-12, 'connector telescoping')
        straight.append(S/4.)
        full.append(C/4.)
    return ps, full, straight


def tree_check():
    rng = np.random.default_rng(127)
    for _ in range(8):
        q = rng.uniform(.25,2.5,size=4)*rng.choice([-1,1],4)
        ps, full, straight = one_step(q)
        C = np.hstack(full)
        U = np.kron(np.exp(1j*res@ps.T)/4., np.eye(4))
        free = np.ones(64,bool)
        for x in res:
            if any(x):
                d = max(i for i,j in enumerate(x) if j)
                r = np.dot(x-E[d], [8,4,2,1])
                free[4*r+d] = False
        I = dagger(U)[:, free]
        pre = 8.
        def schur(t, mode):
            H = block_diag(*(test_form(p,'curl')+t*test_form(p,mode) for p in ps))
            P = dagger(I)@(H+pre*dagger(C)@C)@I
            L = pre*I@np.linalg.solve(P,dagger(C@I))
            return pre*(np.eye(4)-C@L), L
        H,L = schur(0.,'curl')
        ref = precision(symbol(q,2)[0],q)
        check(abs(H-ref).max() < 1.e-11,'tree Schur versus alias precision')
        for mode in ['curl','odd','mass']:
            A = block_diag(*(test_form(p,mode) for p in ps))
            h = 2.e-5
            diff = (schur(h,mode)[0]-schur(-h,mode)[0])/(2*h)
            exact = dagger(L)@A@L
            check(abs(diff-exact).max() < 1.e-5,'Schur envelope')
            V = np.vstack([dagger(S)@H/(abs(grad(p))**2).sum()
                           for p,S in zip(ps,straight)])
            error = abs(exact-dagger(V)@A@V).max()
            if mode == 'mass':
                check(error > 1.e-6, 'omitting transversality fails')
            else:
                check(error < 1.e-11, 'current transport through tree gauge')
        a = np.diag(np.exp(1j*q))
        check(abs(a@odd(-q)@dagger(a)-odd(q)).max() > .01, 'odd foil')
    print('actual 49-variable Bloch derivative, Schur envelope and Ward foil passed')


def lift():
    # Exact symbolic division over the Laurent polynomial ring in
    # independent h_i=z_i-1. Here R(h)=h^*/h=-1/(1+h), on real p.
    # Reduce both contractions to h using a diagonal row multiplier.
    import sympy as sy
    v = sy.symbols('h0:4')
    h = sy.Matrix(v)
    zero = {t:0 for t in v}
    def div(f):
        f = sy.expand(f)
        vals = []
        for t in v:
            nxt = f.subs(t,0)
            vals.append(sy.cancel((f-nxt)/t))
            f = nxt
        check(f == 0,'row vanishes at zero')
        return sy.Matrix(vals)
    def koszul(z):
        # z column, z.T h=0. Decompose z=W h, W skew.
        W = sy.zeros(4,4)
        p = z.copy()
        for r in range(3,-1,-1):
            a = p[r].subs({v[i]:0 for i in range(r)})
            check(sy.expand(a) == 0,'dependence on remaining component')
            w = div(p[r])
            for i in range(r):
                W[r,i] += w[i]
                W[i,r] -= w[i]
                p[r] -= w[i]*v[i]
                p[i] += w[i]*v[r]
            p = p.applyfunc(sy.expand)
        check(p == sy.zeros(4,1) and (W*h-z).applyfunc(sy.expand) == sy.zeros(4,1),
              'skew division')
        return W
    rng = np.random.default_rng(184)
    for _ in range(6):
        X = sy.Matrix(4,4,lambda i,j: sum(int(a)*v[b]*v[c] for a,b,c
            in zip(rng.integers(-4,4,3),rng.integers(4,size=3),rng.integers(4,size=3)))
            +int(rng.integers(-4,4))*v[i]+int(rng.integers(-4,4)))
        right,left = X*h,X.T*h
        B = sy.Matrix.hstack(*(div(f) for f in right)).T
        w = (left-B.T*h).applyfunc(sy.expand)
        W = koszul(w)
        check(W.subs(zero) == sy.zeros(4,4),'second order lifts once more')
        T = sy.zeros(4,4)
        for i,j in combinations(range(4),2):
            col = div(W[i,j])
            T[:,i] += col*v[j]
            T[:,j] -= col*v[i]
        diff = X-B-T
        check((diff*h).applyfunc(sy.expand) == sy.zeros(4,1) and
              (diff.T*h).applyfunc(sy.expand) == sy.zeros(4,1),'both contractions')
        check(diff.subs(zero) == sy.zeros(4,4),'transverse implies no mass')
    print('symbolic two-sided Ward lift passed')


def powers():
    # For one axial q, only the same alias in the other axes remains.
    # The transverse coarse precision and straight transfer are scalar.
    q = 1.4
    for k in [2,4,8,12,16]:
        n = 2**k
        p = (q+2*pi*np.arange(n))/n
        d = (2*np.sin(p/2))**2
        h = (2*np.sin(q/2))**2/(n*n*d)
        noise = 0.
        for l in range(k):
            m = 2**l
            u = (q+2*pi*np.arange(m))/m
            noise += (((np.sin(q/2)/(m*np.sin(u/2)))**4).sum()/m**2)/8
        E = ((h/n)**2/d).sum()+noise
        phi = (h/n/d/E)**2 / n**2
        even = np.dot(d,phi)
        odd0 = abs(np.dot(np.sin(p),phi))
        mass = phi.sum()
        check(.001 < even*n**2 < 10., 'even transverse decay')
        check(.001 < odd0*n < 10., 'odd transverse decay')
        check(.001 < mass < 10., 'nondecaying mass coefficient')
        print('n and normalized even, odd, mass',n,round(even*n*n,6),
              round(odd0*n,6),round(mass,6))
    # Complex continuation across a null cone requires a removable
    # singularity argument, not a |p|^{-2} bound on a full strip.
    t = .03
    p = np.array([t, 2j*np.arcsinh(np.sin(t/2)),0.,0.])
    check(abs((4*np.sin(p/2)**2).sum()) < 1.e-16 and np.linalg.norm(p) > .03,
          'nonzero complex null vector')
    print('complex null-cone counterexample passed')



def remainder():
    # A large fixed Lipschitz constant requires subtracting sufficiently
    # many Taylor coefficients before passing to a real-flux remainder.
    L = 900.
    for order in [2, 6]:
        a = 1.
        for _ in range(70):
            a = (L*a+1.)/4**(order+1)
        if order == 2:
            check(a > 1.e75, 'second order alone can be unstable')
        else:
            check(0 < a < .001, 'high-order loss absorbed')
    # Convolution of two equal marginal decay factors costs a linear
    # factor. The second jet has a strictly stronger propagation factor.
    for rate in [0., 1.e-9, .001]:
        e0, e1, e2 = 1.,1.,1.
        for k in range(1,120):
            e0 = e0/4+rate
            e1 = e1/4+e0+rate
            e2 = e2/16+e1+e0+rate
            check(e2 < 10*((k+1)*4.**(-k)+rate), 'decay with slowly varying weight')
    print('high-order closure and adiabatic convolution passed')

if __name__ == '__main__':
    tree_check()
    lift()
    powers()
    remainder()
