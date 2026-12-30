"""Replicated pulse traces, chessboard Minkowski, moment induction and overlap."""
from itertools import product
from math import factorial, log, sqrt
import numpy as np
from stencil import check


def pulse():
    # A finite Abelian thermal model with two disjoint probes, endpoint
    # actions x->x+a, y->y+b, z->z+a+b, and a coupling through x+y-z.
    # The transfer commutes with both gauges. Each arc is in normal gauge.
    N = 7
    indices = np.array(list(product(range(N), repeat=3)))
    ang = 2*np.pi*indices/N
    x, y, z = ang.T
    h = .31*np.cos(x+y-z)
    L = np.exp(1.3*(np.cos(ang[:, None]-ang[None, :])-1).sum(axis=2)+h[:, None]+h[None, :])
    L /= np.linalg.eigvalsh(L).max()
    diff = indices[:, None]-indices[None, :]
    match = ((diff[..., 0]+diff[..., 1]-diff[..., 2]) % N == 0)/N**2
    def proj(width):
        f = np.exp(2j*np.pi*np.arange(-width, width+1)[:, None]*np.arange(N)/N).sum(axis=0).real
        return match*f[diff[..., 0] % N]*f[diff[..., 1] % N]
    P = proj(0)
    T = L@P
    check(np.max(abs(T-T.T)) < 1.e-14, 'commutation')
    fs = np.cos(x), np.sin(y)
    ds = [a[None, :]-a[:, None] for a in fs]
    def differentiated(H):
        # Extract both mixed second derivatives of a two-step product.
        rows = {(i, j): H@(L*ds[0]**i*ds[1]**j)@H/(factorial(i)*factorial(j))
                for i, j in product(range(3), repeat=2)}
        A = sum(B@rows[2-i, 2-j] for (i, j), B in rows.items())
        return 4*P@A@P
    B = P@((L@L)*ds[0]**2*ds[1]**2)@P
    num = np.trace(B@T@B@T)
    den = np.trace(np.linalg.matrix_power(T, 6))
    values = []
    for k in (0, 1, 2):
        p = proj(k)
        check(np.max(abs(p@p-p)) < 1.e-12 and np.max(abs(p@L-L@p)) < 1.e-12,
              'finite projection')
        A = differentiated(p)
        values.append(float(np.trace(A@T@A@T)/den))
        if k in (1, 2):
            check(np.max(abs(B-A)) < 1.e-12, 'unchanged thermal coefficient')
    check(abs(values[0]-num/den) > 1.e-4, 'vacuum projection is insufficient')
    print('mixed moment exact, full gauge only, degree 1, degree 2', float(num/den), values)


def replicated_norm():
    # Coupled real ring with reflection planes through the endpoint sites
    # of each length-three tile and independent auxiliary randomness.
    rng = np.random.default_rng(95422)
    m = 4
    S = rng.uniform(.15, 1., (m, m))
    K = S@S.T
    t = 6
    total = np.trace(np.linalg.matrix_power(K, 3*t))
    def kernel(F):
        return K@(K*F.mean(axis=-1))@K
    def repeat(F):
        x = kernel(F)
        return (np.trace(np.linalg.matrix_power(x@x.T, t//2))/total)**(1./t)
    for _ in range(50):
        A, B = rng.normal(size=(2, m, m, 5))
        for p in [1, 2, 6, 11]:
            mag = lambda X: repeat(abs(X)**p)**(1./p)
            check(mag(A+B) <= mag(A)+mag(B)+1.e-12, 'tile triangle inequality')
            check(mag(A*B) <= (repeat(abs(A)**(2*p))*repeat(abs(B)**(2*p)))**(.5/p)+1.e-12,
                  'tile Holder')
        K0, K1 = kernel(abs(A)), kernel(abs(B))
        label = [K0, K0.T, K1, K0.T, K1, K1.T]
        mixed = np.trace(np.linalg.multi_dot(label))/total
        check(mixed <= (repeat(abs(A))*repeat(abs(B)))**3+1.e-12,
              'mixed tiles with auxiliary draws')
    print('chessboard triangle and mixed repeated norms passed')


def recursion():
    # Scalar majorization after the quadratic update. Normalize constants
    # to one, paying ten units for the accumulated quadratic term.
    A, D = 2., 64.
    for k in (1, 3, 5, 12, 24, 50, 100):
        n = 2.**k
        for exp in (0, 2, 10, 18):
            x = 2.**(-exp)/(2**16*(1+k))
            # x=n*p/B. At input d the doubled moment sees 2*d*x/n.
            terms = []
            for j in range(k):
                r = 2.**(j-k)
                z = 2*r*x
                terms.append(((A*sqrt(z)+D*(1+j)*z)**2+z)/r)
            rhs = sqrt(x)+(k+1)*x+sum(terms)
            check(rhs <= A*sqrt(x)+D*(k+1)*x, 'dyadic doubled moments close')
            check(abs(sum(2.**j for j in range(k))-n+1) <= max(1., 1.e-12*n),
                  'geometric shell')
    # Absolute path splitting gives n^2 instead of n*(1+log n).
    # Overlapping copies of one Gaussian do not obey a uniform separated cost.
    for p in (4, 16, 64, 256):
        norm = (sum(log(2*j-1) for j in range(1, p+1))/(2*p))
        check(norm >= log(sqrt(p)/2), 'Gaussian overlap witness')
    print('moment induction and repeated-probe counterexample passed')


def weights():
    # Non-negligible high-scale tails do not require fresh precision at
    # every step. The lower envelope sees the precision times its stride.
    for k in (2, 8, 16, 39, 90):
        ranks = range(k)
        kappas = [k-j for j in ranks]
        beta = k+1
        A = min([beta]+[2.**(j+1)*kappas[j] for j in ranks])
        check(A == beta, 'running envelope')
        check(sum(1/x for x in kappas) <= 2**(k+1)/A, 'noise accumulation')
        m = 2**k
        for c in (0, m//2, m-1):
            t = 2**16*m
            d = t//3
            # Two offsets cover any closed footprint of width <= (2^14)m.
            for j in range(k+1):
                a = 2**16*(2**j)
                left = c % a
                right = (c-d) % a
                check(max(min(left, a-left), min(right, a-right)) > 2**13*(2**j),
                      'shifted grids')
    print('running weight and packing margins passed')


if __name__ == '__main__':
    pulse()
    replicated_norm()
    recursion()
    weights()
