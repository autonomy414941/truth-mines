"""Stress tests for a graded collar in a 4D Wilson history.
Tests are exact identities or deterministic finite comparisons, not sampling
claims about the field. The last model reduces the 81-shift stencil on a slab.
"""
from itertools import combinations
from math import log
import numpy as np
from stencil import adj, average, check, energy, expq, fresh, gauge, noise_cost, unit


def gauge_cut():
    rng = np.random.default_rng(4119)
    g = unit(rng.normal(size=(8, 8, 8, 8, 4)))
    u = gauge(fresh(8), g)
    v = gauge(fresh(4), g[::2, ::2, ::2, ::2])
    old = energy(u)+8*noise_cost(average(u), v)
    a = u.copy()
    a[2:6] = fresh(8)[2:6]
    naive = energy(a)+8*noise_cost(average(a), v)
    check(old < 1.e-23 and naive > 1000, 'abrupt seam on flat input')
    # Keeping the vertex identifications in this example gives zero.
    restored = gauge(fresh(8), g)
    good = energy(restored)+8*noise_cost(average(restored), v)
    check(good < 1.e-23, 'consistent frames on the seam')
    print('flat history, abrupt replacement, consistent frames', old, naive, good)


def balance():
    rng = np.random.default_rng(9321)
    for K in range(1, 22):
        lo = 2.**(-K)
        A = 512
        radius = 2*A
        # Random 4D boxes, biased toward the graded boundary.
        x = rng.uniform(-radius, radius, size=(3000, 4))
        x[:, 0] = radius-rng.uniform(-1., 1., size=len(x))*A*2.**rng.uniform(-K, 1., len(x))
        def H(t):
            return np.clip((radius-np.abs(t).max(axis=1))/A, lo, 1.)
        def leaf(t):
            r = np.ones(len(t))
            for _ in range(K):
                k = r[:, None]
                a = np.floor(t/k)*k
                far = np.maximum(abs(a), abs(a+k))
                r = np.where(r > H(far), r*.5, r)
            check(np.all((r <= H(t)) & (H(t) <= (2+2/A)*r+2.e-13)), 'maximal leaves')
            return r
        r = leaf(x)
        # Neighbor that touches a random vertex from a random orthant.
        v = np.floor(x/r[:, None])+rng.integers(0, 2, size=x.shape)
        y = (v+1.e-5*rng.choice([-1., 1.], size=x.shape))*r[:, None]
        ry = leaf(y)
        check(np.all((.5*r <= ry) & (ry <= 2*r)), 'balanced incident faces')
        z = x+H(x)[:, None]*rng.uniform(-32, 32, size=x.shape)
        rz = leaf(z)
        check(np.all((.25*r <= rz) & (rz <= 4*r)), 'finite scale overlap')
    print('4D dyadic grading and incident scale tests passed')


def simplex():
    # The complex U(1) subgroup of quaternionic line transport.
    rng = np.random.default_rng(180)
    s = 5
    ang = rng.normal(size=(s, s))
    ang -= ang.T.copy()
    phases = np.exp(1j*rng.normal(size=s))
    def projection(V, b):
        b = b/np.linalg.norm(b)
        T = b[:, None]*b[None, :]*V
        vals, frames = np.linalg.eigh(T)
        check(vals[-2] < .5 < vals[-1], 'small simplex spectral gap')
        u = frames[:, -1]
        return np.outer(u, u.conj())
    def transport(V, i, j):
        state = np.eye(s, dtype=complex)[:, j]
        for t in np.linspace(0., 1., 41)[1:]:
            p = t*np.eye(s)[i]+(1-t)*np.eye(s)[j]
            state = projection(V, p)@state
            state /= np.linalg.norm(state)
        return state[i]
    def curv(V):
        b = np.arange(1, s+1)/15.
        P = projection(V, b)
        h = 1.e-5
        d = [(projection(V, b+a*h)-projection(V, b-a*h))/(2*h) for a in np.eye(s)]
        return max(np.linalg.norm(P@(d[i]@d[j]-d[j]@d[i])@P)
                   for i, j in combinations(range(s), 2))
    for eps in [0., 1.e-5, .001, .03]:
        V = np.exp(1j*eps*ang)
        U = phases[:, None]*V*phases.conj()[None, :]
        check(all(abs(transport(U, i, j)-U[i, j]) < 1.e-12
                  for i, j in combinations(range(s), 2)), 'exact edge holonomies')
        c = curv(U)
        check(c <= 200*eps+2.e-8 and abs(c-curv(V)) < 1.e-8, 'gauge covariant curvature')
    # At a rough triangle the >1/2 projection can have rank two.
    bad = (2*np.eye(3)-np.ones((3, 3)))/3.
    check(np.sum(np.linalg.eigvalsh(bad) > .5) == 2, 'rough rank counterexample')
    print('projection, exact edges, curvature, rough rank foil passed')


def M(a):
    b = np.exp(2j*a)
    # When both x and y are shifted the two possible orders of
    # their connector steps have distinct phases. Averaging the two
    # independent connectors gives the squared modulus of the average.
    out = .5*b
    for d in (-1, 1):
        c = .5+.5*np.cos(.5*(a-np.roll(a, d)))**2
        out += .25*c*np.roll(b, d)
    return out[::2]


def reduced():
    rng = np.random.default_rng(510)
    a = rng.uniform(-.2, .2, size=8)
    u = fresh(8)
    u[..., 1, :] = expq(a[:, None, None, None, None]*np.array([1., 0., 0.]))
    v = fresh(4)
    b = rng.uniform(-.2, .2, size=4)
    v[..., 1, :] = expq(b[:, None, None, None, None]*np.array([1., 0., 0.]))
    w = average(u)
    check(abs(w[..., 1, 0]+1j*w[..., 1, 1]-M(a)[:, None, None, None]).max() < 1.e-13,
          'reduced mean from literal 81-shift kernel')
    b2 = np.exp(2j*a)
    shared = (.25*np.roll(b2, -1)+.5*b2+.25*np.roll(b2, 1))[::2]
    check(np.max(abs(shared-M(a))) > .0001, 'shared connector foil')
    d = abs(M(a))-(M(a)*np.exp(-1j*b)).real
    check(abs(noise_cost(w, v)-4**3*d.sum()) < 1.e-10, '4D slab cost')
    check(abs(energy(u)-8**3*(1-np.cos(a-np.roll(a, -1))).sum()) < 1.e-10,
          '4D slab action')


def slab():
    # In the y links take old phases h*A(x) with a compact taper
    # across a collar. Then charge a mesh interpolation and a sharp
    # zeroing against the old collar on these actual homogeneous slabs.
    # All costs per unit transverse 3-volume.
    length, left, right, A = 32, 8, 24, 4
    def action(a):
        h = length/len(a[0])
        cost = (2*np.sin(.5*(a[0]-np.roll(a[0], -1)))**2).sum()/h**3
        for p, q in zip(a, a[1:]):
            m = M(p)
            h *= 2
            # stable equivalent to |M| - Re(M*conj(V))
            cost += (.5*abs(m)*abs(m/abs(m)-np.exp(1j*q))**2).sum()/h**3
        return cost
    for rough in [False, True]:
        ratios = []
        for K in [2, 4, 6, 8, 10, 12]:
            h0 = 2.**(-K)
            rng = np.random.default_rng(682+K)
            hs = h0*2.**np.arange(K+1)
            def H(x):
                return np.clip(np.minimum(x-left, right-x)/A, h0, 1.)
            old, abrupt = [], []
            for h in hs:
                x = np.arange(0., length, h)
                a = .14*np.clip(1.-np.minimum(x-left, right-x)/3., 0., 1.)
                if rough:
                    a += rng.uniform(-.02, .02, len(x))*((H(x) < 1.) & (x > left) & (x < right))
                old.append(h*a)
                abrupt.append(np.where((x >= left) & (x < right), 0., h*a) if h < 1. else h*a)
            # Coarsest dyadic intervals in the grading, in order.
            nodes = []
            def visit(x, h):
                if h <= min(H(x), H(x+h)):
                    nodes.append((x, h))
                else:
                    visit(x, h*.5)
                    visit(x+h*.5, h*.5)
            for x in range(left, right):
                visit(float(x), 1.)
            nodes.append((right, h0))
            grid, a = [], []
            for i, (x, h) in enumerate(nodes):
                h = max(h, nodes[i-1][1])
                j = int(round(np.log2(h/h0)))
                grid.append(x)
                a.append(old[j][int(x/h)]/h)
            trial = []
            for h, u in zip(hs, old):
                x = np.arange(0., length, h)
                trial.append(np.where(h < .75*H(x), h*np.interp(x, grid, a), u))
            c = action(old)
            vals = action(trial)/c, action(abrupt)/c
            ratios.append(vals)
            check(vals[0] <= 4., 'graded 4D replacement')
        print('slab rough =', rough, 'graded and abrupt ratios', np.round(ratios, 4).tolist())
        if not rough:
            check(ratios[-1][1] > 500 and ratios[-1][0] < 2., 'abrupt surface divergence')



def summable():
    # A kink of the connection costs h^2 in link mismatch, on
    # a codimension-one set. A smooth interior has cubic error.
    def cost(h, alpha):
        x = np.arange(0., 1., h)
        if alpha:
            a = h*.1*abs(1.-2*x)
        else:
            a = h*.1*np.sin(2*np.pi*x)
        b = 2*a[::2]
        m = M(a)
        return (.5*abs(m)*abs(m/abs(m)-np.exp(1j*b))**2).sum()/(2*h)**3
    for kink in [False, True]:
        vals = [cost(2.**(-k), kink) for k in range(4, 15)]
        rate = np.log2(vals[-2]/vals[-1])
        check(abs(rate-(1 if kink else 2)) < .001, 'interface and bulk orders')
        print('kink', kink, 'dyadic action exponent', round(rate, 6))
    A = 2**16
    for K in [3, 8, 31, 85, 317]:
        # Worst overlap of enlarged backward supports, including
        # endpoints. The lowest level has no positive inner radius.
        intervals = [((A/64-50)*2.**(-k) if k < K else -50*2.**(-k),
                      (A*64+50)*2.**(-k)) for k in range(1, K+1)]
        peak = max(sum(x <= t <= y for x, y in intervals) for t, _ in intervals)
        check(peak <= 15, 'dyadic seams have bounded overlap')
        # Repeatedly charging all back cones at the same position fails.
        check(sum(-2.**(-k) <= 0. <= 2.**(-k) for k in range(K)) == K,
              'unseparated seam foil')
    print('graded overlap through depth 317 passed')


def shell_haar():
    # Vary every edge with at least one endpoint in a half-open union
    # of root blocks. Incoming and outgoing links are both necessary.
    from itertools import product
    for t in [1, 2, 3]:
        def inside(x):
            return all(0 <= v < 2*t for v in x)
        def root(x):
            return tuple(2*(v//2) for v in x)
        varying = tree = incoming = 0
        for x in product(range(-1, 2*t+1), repeat=4):
            check(inside(x) == inside(root(x)), 'complete nodes of each tree')
            for d in range(4):
                y = tuple(v+(d == i) for i, v in enumerate(x))
                if not (inside(y) or inside(x)):
                    continue
                varying += 1
                if not inside(x):
                    incoming += 1
                if root(x) == root(y):
                    check(inside(x) and inside(y), 'tree inside')
                    if all(v % 2 == 0 for v in x[d+1:]):
                        tree += 1
                else:
                    check(root(y)[d]-root(x)[d] == 2, 'single coarse crossing')
        check(varying == 4*(2*t)**3*(2*t+1), 'all incident links')
        check(tree == 15*t**4 and incoming == 4*(2*t)**3, 'free and boundary count')
    for K in [1, 4, 8, 40, 110, 500]:
        # Entropy price of decreasing radii in the lower bound and
        # decreasing curvature weights in the upper bound.
        check(sum((1+j)*16.**(-j) for j in range(K)) < 1.14, 'summable rank distortion')
        check(sum(2.**(-j-1) for j in range(K)) <= 1., 'available action')
    print('boundary gauge counts and rank summability passed')


def resolvent():
    rng = np.random.default_rng(15)
    L = 101
    d = np.minimum(np.arange(L), L-np.arange(L))
    A = (d <= 6).astype(float)*.02
    v = sum(np.roll(np.eye(L), j, axis=0)*a for j, a in enumerate(A))
    G = np.linalg.inv(np.eye(L)-v)
    check(np.min(G) > -1.e-13 and np.max(G.sum(axis=0)) < 1.4,
          'positive resolvent with column control')
    check(np.all(G[0] <= 2*np.exp(-.13*d)), 'exponential envelope')
    for _ in range(400):
        w = rng.exponential(size=L)
        cost = rng.exponential(size=L)
        source = np.maximum(w-v@w, cost)
        check(np.max(w-G@source) < 1.e-10, 'replacement recurrence')
    # A pointwise expectation estimate does not by itself give an
    # extensive log-moment estimate if bad events are perfectly shared.
    n = 64
    p = .001
    joint = np.logaddexp(np.log1p(-p), log(p)+n)
    separated = n*np.log1p(p*np.expm1(1.))
    check(joint > 100*separated, 'shared randomness foil')
    print('resolvent and shared-event foil passed')

def fill():
    # Numerical form of the iterated inequality. Check that a single
    # rough boundary can be suppressed at only polynomial distance in K.
    for K in range(1, 151):
        k = K+1
        Q = 5*k*k
        rho = Q/(1+Q)
        D = 2**(4*K)
        n = int(np.ceil((Q+1)*(4*K*log(2)+60*log(k)+50)))
        logtail = 4*log(10*n)+log(D)+n*log(rho)
        check(logtail <= -10*log(k), 'polynomial collar eats exponential boundary')
        check(abs((1-rho)*(1-rho**n)/(1-rho)+rho**n-1.) < 1.e-14,
              'convex weights for conditional exponential bound')
    print('hole filling through K=150 passed')


if __name__ == '__main__':
    gauge_cut()
    balance()
    simplex()
    reduced()
    slab()
    summable()
    shell_haar()
    resolvent()
    fill()
