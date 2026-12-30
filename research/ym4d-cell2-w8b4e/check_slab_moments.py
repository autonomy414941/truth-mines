"""Finite-dimensional tests of the weighted two-slab argument.

The Hermite operators are explicit. The second evaluation enumerates
the full random path with the original, possibly unaligned, closing time.
"""
from itertools import product
from math import comb, factorial, sqrt, exp
import numpy as np

rng = np.random.default_rng(815441)


def need(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def near(a, b, atol=3.e-11):
    need(np.allclose(a, b, rtol=1.e-10, atol=atol), np.max(abs(a-b)))


def adj(a):
    return np.swapaxes(a.conj(), -1, -2)


def power(a, j):
    return np.linalg.matrix_power(a, j)


def norm(a):
    return np.linalg.norm(a)


def hermite(k):
    # Real orthonormal probabilists' Hermites on two independent normals.
    terms = [(n-i, i) for n in range(4*k+1) for i in range(n+1)]
    r = len(terms)
    ops = np.zeros((2, r, r))
    for a, alpha in enumerate(terms):
        for i in range(2):
            if alpha[i]:
                beta = list(alpha)
                beta[i] -= 1
                b = terms.index(tuple(beta))
                ops[i, a, b] = ops[i, b, a] = sqrt(alpha[i])
    q = comb(2*k+2, 2)
    return terms[:q], ops


def sign_rotate(terms, r):
    # r is a signed permutation. Rows are initial coefficients in the
    # sphere argument, columns are coefficients at the next vertex.
    p = np.zeros((len(terms), len(terms)))
    for a, alpha in enumerate(terms):
        beta = tuple(np.abs(r)@np.array(alpha))
        p[terms.index(beta), a] = np.prod(np.sum(r, axis=0)**np.array(alpha))
    near(p@p.T, np.eye(len(p)))
    return p


def model(d, n):
    x = rng.uniform(size=(n, n))
    t = .58*np.eye(n)+.25*x@x.T
    t /= np.linalg.eigvalsh(t)[-1]
    a = power(t, d)
    r = np.zeros((n, n, 2, 2), dtype=int)
    e = np.zeros((n, n, 2))
    for i in range(n):
        for j in range(i, n):
            g = np.eye(2, dtype=int)
            if i < j:
                if rng.integers(2):
                    g = g[::-1, :]
                g = g*np.where(rng.random(2)<.5, 1, -1)
            else:
                g = -g
            # Deliberate negative eigenvalues on the Gaussian variable.
            u = rng.normal(size=2)
            u *= rng.uniform(.4, 1.)/norm(u)
            r[i,j] = g
            r[j,i] = g.T
            e[i,j] = u
            e[j,i] = -g.T@u
    near(e + np.einsum('ijab,jib->ija', r, e), 0.)
    return t, a, r, e


def pair_series(a, r, e, k):
    n = len(a)
    terms, ops = hermite(k)
    q = len(terms)
    b = np.zeros((2*k+1, n, q, n, q))
    h0 = np.zeros((n,q,n,q))
    for i, j in product(range(n), repeat=2):
        h0[i,:,j,:] = a[i,j]*sign_rotate(terms, r[i,j])
        for v in range(n):
            w = e[i,v]+r[i,v]@e[v,j]
            rot = sign_rotate(terms, r[i,v]@r[v,j])
            op = w[0]*ops[0]+w[1]*ops[1]
            u = np.eye(len(op))[:,:q]
            for l in range(2*k+1):
                mat = u[:q]@rot
                need(np.linalg.norm(mat, 2) <= (8*sqrt(k))**l/factorial(l)+1.e-12)
                b[l,i,:,j,:] += (a[i,v]*a[v,j])*mat
                u = (op@u)/(l+1)
    b = b.reshape(2*k+1,n*q,n*q)
    h0 = h0.reshape(n*q, n*q)
    near(b[0], h0@h0)
    need(min(np.linalg.eigvalsh(h0))<0.)
    for l, mat in enumerate(b):
        near(adj(mat), (-1)**l * mat)
    return b, q


def exact(t, a, r, e, l, d, h, k):
    n = len(t)
    z = np.trace(power(t,l))
    last = power(t,l-d*h)
    result = np.zeros(2*k+1)
    for path in product(range(n), repeat=h+1):
        w = last[path[-1],path[0]]/z
        mat = np.eye(2)
        u = np.zeros(2)
        for i,j in zip(path, path[1:]):
            w *= a[i,j]
            u += mat@e[i,j]
            mat = mat@r[i,j]
        for j in range(2*k+1):
            result[j] += w*(u@u)**j
    near(result[0], 1.)
    return result


def series_and_surplus():
    cases = 0
    worst = 0.
    for n, d, k, h in product((2,3), (2,3,5), (1,2,3), (2,4,6)):
        t,a,r,e = model(d,n)
        b, q = pair_series(a,r,e,k)
        l = 10*d*h+2
        # Also check a closing interval shorter than one probed slab.
        for length in (l, h*d+1):
            y = exact(t,a,r,e,length,d,h,k)
            z = np.trace(power(t,length))
            u = np.zeros((2*k+1,n*q,n))
            u[0,::q,:] = np.eye(n)
            for _ in range(h//2):
                u = np.array([sum(b[j]@u[m-j] for j in range(m+1))
                              for m in range(2*k+1)])
            coeff = np.trace(u[:,::q,:]@power(t,length-d*h),axis1=1,axis2=2)/z
            near(coeff[1::2],0.)
            for j in range(k+1):
                near(coeff[2*j]*(2**j*factorial(j)),y[j])
            worst = max(worst,(y[k]**(1/(2*k)))/sqrt(h*k))
        # Weighted columns and spare time estimates, including at the largest p.
        p = 2*h
        z = np.trace(power(t,l))
        eta = 1/sqrt(h)
        eig,Q = np.linalg.eigh(t)
        u = np.zeros((2*k+1,n*q,n))
        u[0,::q,:] = Q
        for s in range(0,h+1,2):
            if s:
                u = np.array([sum((eta**j)*b[j]@u[m-j] for j in range(m+1))
                              for m in range(2*k+1)])
            moments = exact(t,a,r,e,l,d,s,k)
            budget = sum((2*sqrt(k)*eta)**j*sqrt(moments[j])/factorial(j)
                         for j in range(2*k+1))
            # At any one circle point the pointwise bound on the path applies.
            for zz in (1.,1j, .6+.8j):
                w = sum(zz**i*piece for i,piece in enumerate(u))/sqrt(z)
                J = b[0]+2j*zz.imag*eta*b[1]
                for W in (b[0], b[1]/(8*sqrt(k)), J/sqrt(1+256*k*eta**2)):
                    x = power(W,p)@w
                    val = norm(x*(eig**(l/2-d*(s+2*p))))
                    need(val<=budget+2.e-11, val, budget)
        cases += 1
    print(cases,"two-slab Hermite histories checked at both period closures;",
          "largest norm ratio",worst)


def directions():
    from check_reversal import foils
    foils()
    tested = 0
    for n in (2,3,10,20):
        for p in (1,2,3,10,20,100):
            for _ in range(50):
                v = rng.normal(size=n)+1j*rng.normal(size=n)
                v /= norm(v)
                x = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
                c = adj(x)@x/(2*n)
                y = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
                d = (y-adj(y))/sqrt(n)
                a = 10**rng.uniform(-5.,1.)
                r = max(1., norm(power(c,p)@v)**(1/p), norm(power(d,p)@v)**(1/p))
                bound = r**4+2*r**2/p
                near((norm(c@v)**2+norm((c-np.eye(n))@v)**2),
                     (1+2*np.vdot(v, (c@c-c)@v).real))
                need(norm(c@v)**2+norm((c-np.eye(n))@v)**2<=bound+1.e-10)
                need(norm((c+a*d)@v)**2<=bound+2*r**2*a**2+1.e-10)
                tested += 1
    # With c self-adjoint of both signs the desired estimate fails,
    # even with no losses in the bounds on powers.
    c = np.diag([1.,-1.])
    d = np.array([[0.,1.],[-1.,0.]])
    v = np.array([1.,1.])/sqrt(2)
    p = 100000
    a = .01
    need(norm((c+a*d)@v)**2>1+2/p+2*a*a)
    need(norm((c@c+a*(c@d+d@c))@v)**2<=1.)
    # A non-normal coefficient can lose all control by its pth power.
    mat = np.array([[0.,100.],[0.,0.]])
    need(norm(power(mat,2)@v)==0. and norm(mat@v)>70)
    # One-sided, nonreversing unit increments move ballistically.
    need(1000>30*sqrt(1000))
    print(tested, "weighted moment inequalities, with signed, nonnormal and drift foils")


def scales():
    for p in range(1,51):
        for u in np.geomspace(1., 100., 350):
            # divide t^2-r^2 <= r^2 (t/r)^(2p) / p by (t/r)^(2p)
            need((u*u-1.)*u**(-2*p)<=1/p)
    for t in np.geomspace(1.e-5, 100., 800):
        from math import log,expm1
        need(log(sqrt(1+8*t*t)+(expm1(t)-t)) <= 8*t*t)
    # Ensure unused time and a bounded number of pieces at every period.
    for L in range(2,401,2):
        for d in range(1,L):
            H = (L-1)//d
            if H>=20:
                m = (H//20)*2
                need((H+m-1)//m<=20)
                p = 2*m
                need(2*d*(m+2*p)<L)
    # A uniform bound independent of dimension for actual repeated Gaussian
    # multiplications. Projecting to the scalar probe only would erase all odd
    # parts, so even two consecutive equal increments would have a wrong norm.
    for k in range(1,8):
        terms,ops = hermite(k)
        q = len(terms)
        g = ops[0]
        need(norm(g@np.eye(len(g))[:,0])==1.)
        need(g[0,0]**2==0. and (g@g)[0,0]==1.)
        for j in range(2*k+1):
            v = power(g,j)
            need(np.linalg.norm(v[:,:q], 2) <= (4*sqrt(k))**j+1.e-10)
            near(v[0,0], (factorial(j)/(2**(j//2)*factorial(j//2)))
                  if j%2==0 else 0.)
    print("scalar interpolation, periods through 400, Gaussian degree and clipping foils")


if __name__=="__main__":
    directions()
    scales()
    series_and_surplus()
