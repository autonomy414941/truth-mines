"""Integer certificate for the noise vs. bare entropy comparison and finite boxes.

Calculations through certificate() use integer and rational arithmetic only.
The final determinant test is a separate small floating-point diagnostic.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, factorial, isqrt, prod


def require(test, cause):
    if not test:
        raise ArithmeticError(cause)


# Polynomial in t = 1/n^2. H = n h-h correlation, B = b-b correlation / n.
def mul(a, b):
    c = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def h(r):
    return (Q(2, 3), Q(1, 3)) if r == 0 else (Q(1, 6), -Q(1, 6))


def b(r):
    return [Q(c*sum((-1)**k*comb(6, k)*(3-abs(r)-k)**p for k in range(4-abs(r))), 120)
            for p, c in [(5, 1), (3, -5), (1, 4)]]


def entries():
    # For E_i in the Fourier basis, offsets in its own direction have
    # modulus r, t counts the nonzero transverse components of the offset.
    weight = {}
    for r in range(3):
        for t in range(4):
            a = b(r)
            for k in range(3):
                a = mul(a, h(k < t))
            weight[r, t] = sum(v*Q(4**j, 4**j-1) for j, v in enumerate(a, 1))
    # A common denominator for all subsequent convolutions.
    from math import lcm
    d = lcm(*(x.denominator for x in weight.values()))
    w = {k: int(x*d) for k, x in weight.items()}
    require(all(Q(w[k], d) == v for k, v in weight.items()), 'denominator')
    return d, w


def convolve(a, b):
    c = Counter()
    for (i, j, k, l), x in a.items():
        for (m, n, r, s), y in b.items():
            c[i+m, j+n, k+r, l+s] += x*y
    return c


ZERO = (0, 0, 0, 0)


def fourier(d, w, center):
    filt = []
    for mu in range(4):
        offsets = product(*(range(-2, 3) if i == mu else range(-1, 2) for i in range(4)))
        kernel = {v: w[abs(v[mu]), sum(map(abs, v))-abs(v[mu])] for v in offsets}
        require(3*sum(kernel.values()) == 4*d and kernel[ZERO] >= d, 'link spectrum checks')
        filt.append(kernel)
    f = Counter()
    for i in range(4):
        x = {tuple(k if j == i else 0 for j in range(4)): a for k, a in [(-1, -1), (0, 2), (1, -1)]}
        for j in range(4):
            if j != i:
                x = convolve(x, filt[j])
        f.update(x)
    den = center*d**3
    p = {v: (den if v == ZERO else 0)-x for v, x in f.items()}
    require(sum(p.values()) == den and min(p.values()) >= 0, 'nonnegative normalized walk')
    require(max(abs(u) for v in p for u in v) <= 4, 'frequency size')
    for axis, sign in product(range(4), (1, -1)):
        mgf = sum(Q(3)**(sign*v[axis])*x for v, x in p.items())/den
        require(mgf <= Q(4, 3), 'walk mgf')
    require(p[ZERO]*6 >= den, 'holding probability')
    print('Fourier coefficient count, holding probability, mgf at log(3)',
          len(f), float(Q(p[ZERO], den)), float(mgf))


GRID = 64
M = 1 << 64
DEG = 161


def cos_grid():
    # On each quadrant use half-angle identities with integer interval
    # square roots. Grid entries are lower endpoints, scaled by M.
    vals = {0: (M, M), 1: (-M, -M)}
    for _ in range(5):
        L = max(vals)
        out = {}
        for i in range(L+1):
            lo, hi = vals[i]
            s, t = isqrt((M+lo)*M//2), isqrt((M+hi)*M//2)+1
            t = min(M, t)
            out[i], out[2*L-i] = (s, t), (-t, -s)
        vals = out
    require(max(vals) == GRID//2, 'angle count')
    # Near pi the square root at the midpoint amplifies spurious interval
    # width. That midpoint is exactly 0, and endpoints are exactly +/-1.
    vals[0] = M, M
    vals[GRID//2] = -M, -M
    vals[GRID//4] = 0, 0
    err = max(hi-lo for lo, hi in vals.values())
    require(err <= 100, 'cosine enclosure')
    return [vals[i][0] for i in range(GRID//2+1)], err


def eval_link(x, i, w):
    a, b0, c = [x[j] for j in range(4) if j != i]
    theta = (M**3, 2*(a+b0+c)*M**2, 4*(a*b0+a*c+b0*c)*M, 8*a*b0*c)
    z = x[i]
    v = (M*M, 2*z*M, 4*z*z-2*M*M)
    return sum(v[r]*theta[t]*w[r, t] for r in range(3) for t in range(4))


def sum_series(y):
    # Fixed point evaluation of sum_{k=1}^DEG y^k / k.  |y| <= M.
    require(abs(y) <= M, 'characteristic function range')
    z, total = y, 0
    for k in range(1, DEG+1):
        total += z//k
        z = (z*y)//M
    return total


def grid(d, w, center):
    xs, error = cos_grid()
    count, total = 0, 0
    den = center*(d*M**5)**3
    for v in combinations_with_replacement(range(GRID//2+1), 4):
        factor = 24*2**sum(0 < i < GRID//2 for i in v)//prod(factorial(k) for k in Counter(v).values())
        count += factor
        x = [xs[i] for i in v]
        E = [eval_link(x, i, w) for i in range(4)]
        s = [2*(M-x[i]) for i in range(4)]
        f = sum(s[i]*prod(E[j] for j in range(4) if j != i) for i in range(4))
        phi = M-(f//den)
        phi0 = M-sum(s)//8
        total += factor*(sum_series(phi)+2*sum_series(phi0))
    require(count == GRID**4, 'grid orbit count')
    # Each characteristic function is a convex combination of products of
    # T_k(cos(q_i)), with |k|<=4 and max |T_k'|<=16.  There are four axes.
    rounding = Q(3*DEG*(64*error+4), M)
    winding = 3*8*Q(4, 3)**DEG * Q(1, 3)**GRID * sum(Q(1, k) for k in range(1, DEG+1))
    return Q(total, M*count), rounding+winding


def certificate():
    center = 12
    d, w = entries()
    fourier(d, w, center)
    value, err = grid(d, w, center)
    # log(12/8)=2 atanh(1/5), a positive series with geometric tail.
    ratio = sum(Q(2, (2*k+1)*5**(2*k+1)) for k in range(20))
    rem = Q(2, 41*5**41)*Q(25, 24)
    low = Q(3, 2)*(value-err-ratio-rem)
    # Optional two-sided check. s >= (4/pi^2)|q|^2, pi < 22/7.
    # Positive return terms bounded by a Gaussian integral. For negative
    # phi use holding probability >=1/6, and for the simple walk symmetry.
    pi_bound = Q(22, 7)
    tail = ((center*pi_bound/16)**2+4*(8*pi_bound/16)**2)/(2*DEG**2)
    tail += Q(3, DEG+1)*Q(2, 3)**(DEG+1)
    high = Q(3, 2)*(value+err-ratio+tail)
    require(low > Q(16005, 10**8) and high < Q(60664, 10**8), 'entropy separation')
    print('combined rounding + winding bound', float(err))
    print('entropy difference outer bounds', float(low), float(high))



def dirichlet(R):
    import numpy as np
    from itertools import combinations
    site = list(product(range(1, R+1), repeat=4))
    edges, faces = [], []
    def bases(ids):
        return product(*(range(0 if k in ids else 1, R+1) for k in range(4)))
    for i in range(4):
        edges.extend((x, i) for x in bases([i]))
    for i, j in combinations(range(4), 2):
        faces.extend((x, i, j) for x in bases([i, j]))
    def move(x, k):
        return tuple(a+(i == k) for i, a in enumerate(x))
    ids, nums = {x: i for i, x in enumerate(site)}, {x: i for i, x in enumerate(edges)}
    grad = np.zeros((len(edges), len(site)))
    d = np.zeros((len(faces), len(edges)))
    for r, (x, i) in enumerate(edges):
        for y, s in [(x, -1), (move(x, i), 1)]:
            if y in ids:
                grad[r, ids[y]] = s
    for r, (x, i, j) in enumerate(faces):
        for e, s in [((x, i), 1), ((move(x, i), j), 1), ((move(x, j), i), -1), ((x, j), -1)]:
            if e in nums:
                d[r, nums[e]] = s
    require(np.max(abs(d@grad)) == 0, 'Dirichlet complex')
    tree = [i for i, (x, k) in enumerate(edges) if k == 0 and x[0] < R]
    keep = [i for i in range(len(edges)) if i not in tree]
    require(abs(np.linalg.det(grad[tree])-1) < 1.e-12, 'forest minor')
    logdet = lambda a: np.linalg.slogdet(a)[1]
    scalar = logdet(grad.T@grad)
    one = logdet(d.T@d+grad@grad.T)
    fixed = logdet(d[:, keep].T@d[:, keep])
    eigen = 2-2*np.cos(np.pi*np.arange(0, R+1)/(R+1))
    scalar2 = sum(np.log(sum(eigen[i] for i in x)) for x in site)
    one2 = sum(np.log(sum(eigen[i] for i in x)) for x, _ in edges)
    for err in [scalar-scalar2, one-one2, fixed-one+2*scalar]:
        require(abs(err) < 2.e-9, 'forest determinant identity')
    # An incorrect single gauge Jacobian would cost an extensive amount.
    require(abs(fixed-one+scalar) > 1, 'missing gauge Jacobian countercheck')
    print('Dirichlet side, vertices, edges, log det tree', R, len(site), len(edges), fixed)


def independent_spectrum():
    import numpy as np
    rng = np.random.default_rng(11492)
    d, w = entries()
    for _ in range(50):
        q = np.pi*rng.uniform(-1, 1, 4)
        h0 = np.expm1(1j*q)
        x = np.cos(q)
        s = abs(h0)**2
        E = np.zeros(4)
        for k in range(24):
            n = 2**k
            H = ((2*n*n+1)+(n*n-1)*x)/float(3*n**3)
            B = sum((1 if l == 0 else 2)*np.cos(l*q)*float(sum((-1)**r*comb(6, r) *
                    comb((3-l-r)*n+2, 5) for r in range(4-l))/n**4) for l in range(3))
            E += B*H.prod()/H
        z = [round(v*M) for v in x]
        ec = [eval_link(z, i, w)/(M**5*d) for i in range(4)]
        require(max(abs(ec-E)) < 2.e-13, 'exact vs truncated')
        curl = np.column_stack([-h0[1:], h0[0]*np.eye(3)])
        fc = np.linalg.det(curl@np.diag(E)@curl.conj().T).real
        pred = s[0]**2*E.prod()*np.sum(s/E)
        require(abs(fc-pred) < 1.e-11, 'symbol determinant')
    print('independent link and temporal-curl spectra passed')


if __name__ == '__main__':
    certificate()
    independent_spectrum()
    for size in (1, 2, 3):
        dirichlet(size)
