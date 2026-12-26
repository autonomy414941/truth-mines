"""Finite coefficient and support audits of AllTriple.md. Python 3.10+, no dependencies."""
from functools import cache
from itertools import product
from math import prod
from random import Random

P = 1000003
Z = 43


def inv(a):
    return pow(a, -1, P)


def det(rows):
    a = [[y % P for y in x] for x in rows]
    out = 1
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return 0
        if j != k:
            a[j], a[k] = a[k], a[j]
            out = -out
        out = out*a[j][j] % P
        x = [v*inv(a[j][j]) % P for v in a[j]]
        for k in range(j+1, len(a)):
            a[k] = [(u-a[k][j]*v) % P for u, v in zip(a[k], x)]
    return out % P


@cache
def partitions(total, r, maximum=100):
    if not r:
        return ((),) if not total else ()
    return tuple((a,)+v for a in range(min(maximum, total), -1, -1)
                 for v in partitions(total-a, r-1, a))


def subrows(lam, cap=100):
    if not lam:
        yield ()
        return
    for a in range(min(cap, lam[0])+1):
        for x in subrows(lam[1:], a):
            yield (a,)+x


def wedge(x, lam):
    return det([[pow(z, a+len(lam)-i-1, P) for z in x] for i, a in enumerate(lam)])


@cache
def schur(x, lam):
    return wedge(x, lam)*inv(wedge(x, (0,)*len(x))) % P


def he(x, size):
    h = [1]+[0]*size
    e = h.copy()
    for y in x:
        for j in range(1, size+1):
            h[j] = (h[j]+y*h[j-1]) % P
        for j in range(size, 0, -1):
            e[j] = (e[j]+y*e[j-1]) % P
    return h, e


def test_rank(m, bound=8):
    r = m+2
    alpha = tuple(range(2, 2+r))
    db = tuple(map(inv, alpha))
    beta0 = tuple(range(11, 10+m))
    beta = beta0+(inv(prod(alpha)*prod(beta0)),)
    assert prod(alpha)*prod(beta) % P == 1
    h, e = he(beta, bound+2*r+2)
    m0 = (0,)*m
    r0 = (0,)*r
    denom = wedge(alpha, r0)
    variables = [(a*b) % P for a, b in product(alpha, beta)]
    assert all((1-Z*x) % P for x in variables)
    rankin = inv(prod(1-Z*x for x in variables))
    weights = [t for d in range(bound+1) for t in partitions(d, r)]
    max_coefficient = 5
    top_weights = [t for d in range(max_coefficient+1) for t in partitions(d, m)]
    top_cache = {}
    for j, k in product(range(r), repeat=2):
        if j == k:
            continue
        keep = [a for a in range(r) if a not in [j, k]]
        perm = keep+[j, k]
        sig = (-1)**sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        xi = tuple(alpha[a] for a in keep)
        cross = [(x*y) % P for x, y in product(xi, beta)]
        test = he(cross, max_coefficient)[0]
        for d in range(max_coefficient+1):
            val = sum(schur(xi, t)*schur(beta, t) for t in top_weights if sum(t) == d)
            assert val % P == test[d]
        c = sig*prod(xi)**2*wedge(xi, m0)*inv(denom)
        top_cache[j, k] = (tuple(map(inv, xi)), c*inv(prod(1-Z*x for x in cross)) % P)

    @cache
    def operation(lam):
        w, u, *tail = lam
        ans = sum(pow(-Z, j+l, P)*e[j]*e[l]*schur(db, (w-j, u-l, *tail))
                  for j, l in product(range(m+1), repeat=2))
        return ans % P

    @cache
    def tail_action(nu):
        wt = nu[2:]
        answer = 0
        for tau in subrows(wt):
            entries = [[e[a-b-i+j] if 0 <= a-b-i+j <= m else 0
                        for j, b in enumerate(tau)] for i, a in enumerate(wt)]
            term = det(entries)*pow(-Z, sum(wt)-sum(tau), P)
            answer += term*operation(nu[:2]+tau)
        return answer % P

    for lam in weights:
        w, u, *tail = lam
        # Independent Laplace expansion of the normalized Whittaker sum.
        raw = 0
        for (j, k), (xi_inv, coeff) in top_cache.items():
            raw += coeff*schur(xi_inv, tuple(tail))*pow(alpha[j], 1-u, P)*pow(alpha[k], -w, P)
        assert (raw-rankin*operation(lam)) % P == 0, (m, lam)
        # Inverse by complete symmetric minors on all slots and elementary minors on tails.
        inverse = 0
        for nu in subrows(lam):
            minor = det([[h[a-b-i+j] if a-b-i+j >= 0 else 0
                          for j, b in enumerate(nu)] for i, a in enumerate(lam)])
            inverse += minor*pow(Z, sum(lam)-sum(nu), P)*tail_action(nu)
        assert inverse % P == schur(db, lam), (m, lam)
    return len(weights)



def parameters():
    rng = Random(13037)
    rng3 = range(3)
    valid = 0
    branch = [0, 0, 0]
    for _ in range(18000):
        n = rng.randrange(30)
        # Necessary inequalities alone suffice here.
        H = [rng.randrange(max(n, 1)) for _ in rng3]
        if 2*max(H) > sum(H):
            continue
        k = [rng.randrange(9) for _ in rng3]
        h = [H[i]+rng.randrange(min(n-H[i], k[i])+1) for i in rng3]
        old = [rng.randrange(min(h[i], n-H[i], (n+k[i])//2)+1) for i in rng3]
        end = [rng.randrange(h[i], n+k[i]+1) for i in rng3]
        u = [rng.randrange(min(old[i], n+k[i]-end[i])+1) for i in rng3]
        e = h.copy()
        initial = sum(e)
        if n < initial:
            # Minimize independently by exhaustive search.
            candidates = product(*(range(old[i], h[i]+1) for i in rng3))
            e = min((x for x in candidates if sum(x) > n and
                     all(2*x[i] <= sum(x)+k[i] for i in rng3)), key=lambda x: (sum(x), x))
            assert 3*(2*n+sum(k)-sum(e)) >= n+sum(k) > 0
            branch[0] += 1
        E = sum(e)
        p = n-E
        c = [k[i]+E-2*e[i] for i in rng3]
        assert min(c) >= 0
        a = [e[i]-u[i] for i in rng3]
        b = [end[i]-e[i] for i in rng3]
        J = [max(0, b[i]-a[i]) for i in rng3]
        if p >= 0:
            failure = [i for i in rng3 if n+k[i] < end[i]+old[i]]
            if failure:
                i = failure[0]
                assert J[i] <= p+c[i] < b[i]
                branch[1] += 1
            else:
                J = [max(0, end[i]+old[i]-2*e[i]) for i in rng3]
                assert all(p+c[i] >= J[i] for i in rng3)
                branch[2] += 1
        else:
            assert all(J[i] <= c[i] for i in rng3)
        N = sum(k)+E+sum(a)+sum(b)
        assert sum(c) == sum(k)+E
        assert 18*(sum(c)+sum(J)+2*min(p, 0)) >= N
        for i in rng3:
            assert e[i]+p+c[i]-b[i] == n+k[i]-end[i]
            assert p+c[i] >= b[i]-a[i]
            assert max(0, b[i]-a[i]) <= J[i] <= b[i]
            m = rng.randrange(1, 10)
            r = m+2
            R = a[i]+b[i]
            assert (-2*r*R+2*(J[i]+a[i]-b[i])+r*R+b[i]-a[i]-2*J[i]
                    +2*R+m*R+b[i]-a[i]) == 0
            # Test (22)-(23) before applying the spherical estimates.
            w0 = rng.randrange(-R, 1) if m > 1 else -R
            exponent = (4*m*(a[i]-w0)-(2*m+1)*(a[i]-b[i])
                        + 5*(R+m*w0)-(a[i]-b[i]+2*J[i]))
            cost = 2*r*R+2*(b[i]-a[i])-4*J[i]-exponent
            assert cost == -2*J[i]-R-m*w0
        valid += 1
    assert min(branch) > 0
    return valid, branch


if __name__ == "__main__":
    print("Exact modular Laplace and inverse checks by rank", [test_rank(m) for m in range(1, 7)])
    print("Three-block checks and cutoff counts", parameters())
