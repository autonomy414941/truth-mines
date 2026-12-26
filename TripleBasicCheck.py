"""Finite arithmetic audits of TripleBasic.md. Python 3.10+, no extra packages."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product, combinations_with_replacement
from math import factorial, prod
from random import Random


def partitions(n, cap):
    if not n:
        yield ()
    for j in range(min(cap, n), 0, -1):
        for tail in partitions(n-j, j):
            yield (j,) + tail


@cache
def parts(n):
    return tuple(t + (0,)*(3-len(t)) for t in partitions(n, n) if len(t) <= 3)


def sign(p):
    return (-1)**sum(a > b for i, a in enumerate(p) for b in p[i+1:])


perms = tuple(permutations(range(3)))


@cache
def powers(cycles):
    """Multiply power sums and the Vandermonde to get Specht characters."""
    co = Counter({p: -sign(p) for p in perms})
    for j in cycles:
        nxt = Counter()
        for t, v in co.items():
            for i in range(3):
                u = list(t)
                u[i] += j
                nxt[tuple(u)] += v
        co = nxt
    return co


@cache
def classes(n):
    return tuple((mu, factorial(n) // prod(j**a * factorial(a)
                                       for j, a in Counter(mu).items()))
                 for mu in partitions(n, n))


@cache
def chars(t):
    x, y, z = t
    return tuple(powers(mu)[x+2, y+1, z] for mu, _ in classes(sum(t)))


@cache
def kron(ts):
    n = sum(ts[0])
    m = sum(a*b*c*w for (a, b, c), (_, w) in zip(zip(*map(chars, ts)), classes(n)))
    assert m >= 0 and m % factorial(n) == 0
    return m // factorial(n)


def det(space, exp):
    return sum(sign(p)*prod(a**exp[j] for a, j in zip(space, p)) for p in perms)


@cache
def schur(t, x):
    a, b, c = t
    num = det(x, (a+2, b+1, c))
    den = det(x, (2, 1, 0))
    assert num % den == 0
    return num // den


def homogeneous(x, n):
    h = [1] + [0]*n
    for a in x:
        for i in range(1, n+1):
            h[i] += a*h[i-1]
    return h[-1]


@cache
def rows(t, k, l):
    """Independent partition search by two horizontal-strip conditions."""
    n = sum(t)
    result = []
    for nu in parts(n+k):
        if not (nu[0] >= t[0] >= nu[1] >= t[1] >= nu[2] >= t[2]):
            continue
        for lam in parts(n+k+2*l):
            if not (nu[0]+l >= lam[0] >= nu[1]+l >= lam[1] >= nu[2]+l >= lam[2]):
                continue
            result.append((t[1]+t[2], nu[1], nu[2], lam[1], lam[2], k, l))
    return tuple(result)


def path(n, data, counts):
    H, A, B, u, v, k, l = zip(*data)
    K, L = sum(k), sum(l)
    R = range(3)
    e = [min(u[i]+v[i]-l[i], H[i]+k[i]) for i in R]
    E = sum(e)
    assert all(H[i] <= A[i]+B[i] <= e[i] <= E-H[i] for i in R)
    early = n < E
    if early:
        cap = n//2+1
        cut = [min(cap+k[i], e[i]) for i in R]
        counts["capped"] += cut != e
        E = sum(cut)
        e = cut
        assert E > n
        if 2*n+K+L == E:
            counts["rectangle"] += 1
            assert n % 3 == 0 and K == L == 0 and u == v == (n//3,)*3
            e[0] -= 1
            E -= 1
        assert E > n and 40*(2*n+K+L-E) >= 1+n+K+L
    p = n-E
    counts["slice" if early else "ray"] += 1
    result = []
    for i in R:
        T = e[i]+l[i]
        a = T-u[i]
        b = u[i]+v[i]-T
        c = k[i]+E-2*e[i]
        J = max(0, b-a if early else b+A[i]-e[i])
        assert min(a, b, c) >= 0 and T >= 2*a+b
        assert max(0, b-a) <= J <= b
        assert p+c >= b-a and a-b+2*J >= 0
        assert -3*(a+b)+(J+a-b)+2*(a+2*b)-J == 0
        assert c+2*T-sum(e)-L == k[i]+2*l[i]-L
        if early:
            assert J <= c
            counts["negative_ratio"] += p+c < 0
        else:
            assert p+c >= J
            assert max(E, E+J-c) == max(E, H[i]+A[i], u[i]+v[i]+A[i]-k[i]-l[i])
        lam = (T+p+c-b, T-a, a+b)
        assert lam == (n+k[i]+2*l[i]-u[i]-v[i], u[i], v[i])
        result.append(lam)
    return result



def check():
    counts = Counter()
    stable = {}
    rng = Random(689)
    x = ((2, 3, 5), (7, 11, 13), (17, 19, 23))
    tens = tuple(map(prod, product(*x)))
    for n in range(11):
        possible = []
        for ts in product(parts(n), repeat=3):
            g = kron(tuple(sorted(ts)))
            tails = tuple(t[1:] for t in ts)
            H = list(map(sum, tails))
            if n >= sum(H):
                assert stable.setdefault(tails, g) == g
            if g:
                assert 2*max(H) <= sum(H)
                possible.append((ts, g))
        # Every coefficient with six auxiliary degrees <= 1 for n <= 3.
        kl_list = product(range(2), repeat=6) if n <= 3 else [(0,)*6]
        for kl in kl_list:
            k, l = kl[:3], kl[3:]
            expected = homogeneous(tens, n)
            for i, (a, b, c) in enumerate(x):
                expected *= homogeneous(x[i], k[i])*homogeneous((a*b, b*c, c*a), l[i])
            actual = 0
            for ts, g in possible:
                families = [rows(*args) for args in zip(ts, k, l)]
                for data in product(*families):
                    lambdas = path(n, data, counts)
                    actual += g*prod(map(schur, lambdas, x))
            assert actual == expected
            counts["coefficient"] += 1
        for _ in range(1600):
            ts, _ = rng.choice(possible)
            data = tuple(rng.choice(rows(t, rng.randrange(5), rng.randrange(5))) for t in ts)
            path(n, data, counts)
    # More extreme dominance and cap tests, without assuming multiplicity.
    for n in range(3, 153, 3):
        rect = (2*n//3, n//3, n//3, n//3, n//3, 0, 0)
        path(n, (rect,)*3, counts)
    for field in [2, 3, 5, 7]:
        # Relative Fourier integral in (10), in the cyclotomic quotient.
        # For v(lambda)=-r, a ball of valuation h tests r <= h.
        for r, m in product(range(1, 5), range(1, 5)):
            mod = field**r
            for shift in [0, 1, mod//field, mod-1]:
                coeff = Counter()
                for h, sig in [(m, 1), (m-1, -1)]:
                    step = min(field**h, mod)
                    for j in range(0, mod, step):
                        d = j-shift
                        coeff[(d+shift) % mod] += Q(sig*step, mod)
                coeff[0] -= int(r == m)
                assert all(coeff[j] == coeff[j % (mod//field)] for j in range(mod))
                counts["Fourier"] += 1
    print(sorted(counts.items()))


if __name__ == "__main__":
    check()
