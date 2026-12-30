"""Tests of triangular residual gauges and integration at near-fourth-power strides."""
from itertools import combinations, product
from math import sqrt, pi
import numpy as np
from scipy import sparse as sp
from scipy.integrate import quad
from stencil import check, OFFSETS, D, E, ONE, average, adj, gauge, qmul, norm, expq, unit
from sandwich_checks import tree_gauge


def ix(x, L):
    return int(np.ravel_multi_index(tuple(np.array(x) % L), (L,)*4))


def curl(L):
    row, col, val = [], [], []
    for x in product(range(L), repeat=4):
        j = ix(x, L)
        for k, (i, l) in enumerate(combinations(D, 2)):
            row.extend([6*j+k]*4)
            col.extend([4*j+i, 4*ix(x+E[i], L)+l, 4*ix(x+E[l], L)+i, 4*j+l])
            val.extend([1, 1, -1, -1])
    return sp.csr_matrix((np.array(val, float), (row, col)), shape=(6*L**4, 4*L**4))


def transforms(n):
    L = 2*n
    free = np.ones(4*L**4, dtype=bool)
    I = sp.lil_matrix((4*L**4, 4*n**4))
    S = sp.dok_matrix((4*n**4, 4*L**4))
    H = sp.dok_matrix((n**4, 4*L**4))
    for y in product(range(n), repeat=4):
        Y = np.array(y)
        k = ix(Y,n)
        for e in product((0,1), repeat=4):
            x = 2*Y+e
            r = ix(x,L)
            if any(e):
                mu = max(i for i in D if e[i])
                free[4*ix(x-E[mu], L)+mu] = False
            for mu in D:
                choices = [([0,1] if e[i] and i != mu else [0]) for i in D]
                offsets = list(product(*choices))
                for off in offsets:
                    I[4*r+mu, 4*ix(Y+off, n)+mu] += .5/len(offsets)
        edge_sum = {}
        for z in OFFSETS:
            v = 2.**(-4-sum(map(abs, z)))
            h = {}
            for mu in D:
                s = z[mu]
                if not s:
                    continue
                u = z-s*E[mu]
                r = sum(map(abs, z))
                for edge, val in edge_sum[tuple(u)].items():
                    h[edge] = h.get(edge, 0.)+val/r
                edge = 4*ix(2*Y+(u if s>0 else z), L)+mu
                h[edge] = h.get(edge, 0.)+s/r
            edge_sum[z] = h
            for i, a in h.items():
                H[k,i] += v*a
            for mu in D:
                for p in [2*Y+z,2*Y+z+E[mu]]:
                    S[4*k+mu,4*ix(p,L)+mu] += v
    S = S.tocsr()
    I = I.tocsr()
    H = H.tocsr()
    tail = np.array([ix(np.array(y)+E[i],n) for y in product(range(n), repeat=4) for i in D])
    C = S+H[np.arange(4*n**4)//4]-H[tail]
    R = sp.eye(len(free), format='csr')[:, free]
    check(free.sum() == 49*n**4, 'free links')
    return I, C, R


def flat():
    old, new = [], []
    for s in range(2):
        n = 2**s
        I, C, R = transforms(n)
        check(np.max(abs(I.sum(axis=1).A-.5)) < 1.e-12, 'interpolation rows')
        check(np.max(abs(I.sum(axis=0).A-8)) < 1.e-12, 'interpolation columns')
        # The map on gradients is ordinary vertex interpolation.
        rng = np.random.default_rng(247)
        f = rng.standard_normal((n,)*4)
        a = np.stack([np.roll(f, -1, i)-f for i in D], axis=-1).ravel()
        check(np.max(abs(curl(2*n)@I@a)) < 1.e-12, 'curl of interpolated gradient')
        check(np.max(abs(C@I@a-a)) < 1.e-12, 'C I reproduces gradients')
        for lst, A in [(old, I*0), (new,I)]:
            if not lst:
                z = R
                L = -sqrt(8)*C@z
            else:
                z0, L0 = lst[-1]
                z = sp.hstack([A@z0,R], format='csr')
                step = sp.hstack([(sp.eye(C.shape[0])-C@A)@z0, -C@R], format='csr')
                L = sp.vstack([sp.hstack([L0,sp.csr_matrix((L0.shape[0],R.shape[1]))]),
                               sqrt(8)*step])
            lst.append((z, L))
        for title, lst in [('tree',old),('residual',new)]:
            z, L = lst[-1]
            M = sp.vstack([curl(2*n)@z,L])
            H = (M.T@M).toarray()
            val = np.linalg.eigvalsh(H)
            check(val[0] > 1.e-5, 'positive constrained Hessian')
            print('depth, variables, coordinate, min/max spectrum, log det',
                  s+1,len(val),title,*np.round([val[0], val[-1], np.log(val).sum()], 7))
            if title == 'tree':
                det = np.log(val).sum()
            else:
                check(abs(det-np.log(val).sum()) < 1.e-8, 'triangular determinant equality')


def frame():
    # Impose arbitrary tree values from the coarse field. Arguing only
    # from the linear interpolation of internal axes would miss this step.
    rng = np.random.default_rng(2547)
    x = unit(rng.normal(size=(4,)*4+(4,4)))
    coarse = rng.normal(size=(2,)*4+(4,3))*.12
    I, _, R = transforms(2)
    pred = (I@coarse.reshape(-1,3)).reshape((4,)*4+(4,3))
    w = expq(pred)
    _, u = tree_gauge(x)
    _, v = tree_gauge(w)
    y = gauge(x, qmul(adj(v), u))
    r = (R@np.ones(R.shape[1])).astype(bool)
    check(abs(y.reshape(-1,4)[~r]-w.reshape(-1,4)[~r]).max() < 1.e-12,'prescribed trees')
    check(abs(average(y)-average(x)).max() < 1.e-12,'centered output invariance')
    print('nonlinear prescribed-tree identity passed')


def density():
    # The comparison E exp(-B R) against a Gaussian uses a centered
    # cubic remainder whose derivative is quadratic.
    def trial(B, a, b):
        # R=a sin(x)^3 + b sin(x)^4 has bounded second derivative.
        R = lambda x: a*np.sin(x)**3+b*np.sin(x)**4
        D = lambda x: (3*a*np.sin(x)**2+4*b*np.sin(x)**3)*np.cos(x)
        def E(f):
            return quad(lambda t: np.exp(-t*t/2)*f(t/sqrt(B)), -12,12,epsabs=1.e-14)[0]/sqrt(2*pi)
        lhs = np.log(E(lambda x: np.exp(-B*R(x))))
        rhs = -B*E(R)+B*E(lambda x: D(x)**2)
        check(lhs <= rhs+1.e-12 and abs(rhs) < 1/B, 'quadratic transport comparison')
        return lhs
    for B in [1., 4., 32., 256., 4096.]:
        trial(B,.025,.005)
        val = trial(B,.025,0.)
        check(val > 0, 'odd perturbation still changes normalization')
    print('Gaussian transport comparison passed')


def trace_foil():
    # A scalar tensor with repeated channels can have a trace vector
    # much larger than its Hilbert-Schmidt norm. Alternating color kills it.
    for n in [4, 16, 64, 256]:
        # T=e_1 tensor I, contraction on the last two slots.
        check(n**2 == n*np.linalg.norm(np.eye(n))**2, 'scalar trace amplification')
    eps = np.zeros((3,3,3))
    for (i,j,k) in [(0,1,2),(1,2,0),(2,0,1)]:
        eps[i,j,k] = 1.
        eps[i,k,j] = -1.
    check(np.all(np.einsum('ijj->i', eps) == 0.), 'invariant color trace')
    print('large scalar trace and exact color cancellation passed')


def projected_action(z):
    # A batch of 2^4 cells with the full nonlinear centered action.
    # The root cell period one is just for finite local algebra testing.
    U = expq(z.reshape(2,2,2,2,4,-1,3).swapaxes(4,5))
    act = np.zeros(U.shape[4])
    for i,j in combinations(D, 2):
        a, b = U[..., i, :], U[..., j, :]
        p = qmul(qmul(a, np.roll(b, -1, axis=i)),
                 adj(qmul(b, np.roll(a, -1, axis=j))))
        act += .5*np.sum((p-ONE)**2, axis=(0,1,2,3,5))
    acc = np.zeros((U.shape[4], 4, 4))
    G = {}
    for off in OFFSETS:
        x = np.array(off)
        d = sum(abs(x))
        g = ONE
        if d:
            g = np.zeros((U.shape[4], 4))
            for mu in D:
                if not x[mu]:
                    continue
                y = x-x[mu]*E[mu]
                edge = (U[tuple(y%2)][:, mu] if x[mu] > 0
                        else adj(U[tuple(x%2)][:, mu]))
                g += qmul(G[tuple(y)], edge)/d
        G[off] = g
        for mu in D:
            middle = qmul(U[tuple(x%2)][:, mu], U[tuple((x+E[mu])%2)][:, mu])
            acc[:, mu] += 2.**(-4-d)*qmul(qmul(g, middle), adj(g))
    act += 8.*((acc[...,1:]**2).sum(axis=-1)/(norm(acc)[...,0]+acc[...,0])).sum(axis=1)
    return act


def color_hessian():
    rng = np.random.default_rng(5336)
    _, _, R = transforms(1)
    W = R@rng.normal(size=(49, 3))
    W = np.linalg.qr(W)[0]
    base = np.kron(W, np.eye(3))
    broken = base@np.linalg.qr(rng.normal(size=(9,5)))[0]
    v = R@rng.normal(size=(49,3))
    def det(t, directions):
        k = directions.shape[1]
        delta = 1.e-4
        X = directions.T.reshape(k,64,3)
        terms = np.array([s*X[:,None]+r*X[None] for s,r in product([-1.,1.],repeat=2)])
        inputs = t*v+delta*terms.reshape(-1,64,3)
        vals = projected_action(np.moveaxis(inputs,0,1)).reshape(4,k,k)
        H = (vals[0]-vals[1]-vals[2]+vals[3])/(4*delta**2)
        check(np.linalg.eigvalsh(H).min() > .1, 'projected Hessian')
        return np.linalg.slogdet(H)[1]
    for directions in (base, broken):
        slopes = []
        for t in [.004, .002, .001]:
            slopes.append((det(t,directions)-det(-t,directions))/(2*t))
        print('symmetric log determinant slopes', directions.shape[1], np.round(slopes, 7))
        if directions is base:
            check(abs(slopes[-1]) < 5.e-4, 'no linear trace')
        else:
            check(abs(slopes[-1]) > .01, 'a broken color subspace can have a linear trace')


if __name__ == '__main__':
    flat()
    frame()
    density()
    trace_foil()
    color_hessian()
