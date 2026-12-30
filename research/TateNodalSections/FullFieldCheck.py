"""Weighted projective point counts for the full Dwork sextic.

Coefficients are stored as pairs a+b*z, where z^2-z+1=0. The cyclic
six-bin histograms are reduced only after the integer convolutions.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
from MirrorCheck import check, chi, counts, split_test
from SexticCheck import shift, orbit, method, distinct_translates, hodge

Z = (0, 0)
ONE = (1, 0)


def conj(a):
    return (a[0]+a[1], -a[1])


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def mul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]+a[1]*b[1])


def scale(a, c):
    return (a[0]*c, a[1]*c)


def value(h):
    return (h[0]-h[2]-h[3]+h[5], h[1]+h[2]-h[4]-h[5])


def charlog(p):
    g = next(a for a in range(2, p) if len({pow(a, i, p) for i in range(p-1)}) == p-1)
    return {pow(g, i, p): i % 6 for i in range(p-1)}


def sum_only(p, log, b):
    # Sum character weights on nonzero ordered entries summing to zero,
    # then divide by the size of a projective scaling orbit.
    check(sum(b) % 6 == 0)
    table = {(0, 0): 1}
    for x in b:
        step = defaultdict(int)
        for (s, j), w in table.items():
            for a, k in log.items():
                step[(s+a) % p, (j+x*k) % 6] += w
        table = step
    return scale(value([table.get((0, j), 0) for j in range(6)]), F(1, p-1))


def open_sums(p, log, b):
    # The product-one equation determines the last entry uniquely.
    table = {(0, 1, 0): 1}
    for e in b[:-1]:
        step = defaultdict(int)
        for (s, v, j), w in table.items():
            for a, k in log.items():
                step[(s+a) % p, v*a % p, (j+e*k) % 6] += w
        table = step
    hist = [[0]*6 for _ in range(p)]
    for (s, v, j), w in table.items():
        hist[(s+pow(v, -1, p)) % p][(j-b[-1]*log[v]) % 6] += w
    check(sum(map(sum, hist)) == (p-1)**5)
    return list(map(value, hist))


def boundary(p, log, b):
    total = Z
    for mask in range(1, 63):
        J = [i for i in range(6) if (mask >> i) & 1]
        if len({b[j] for j in J}) != 1:
            continue
        new = [(b[i]-b[J[0]]) % 6 for i in range(6) if i not in J]
        total = add(total, sum_only(p, log, new))
    return total


def forced_trace(p, t, b):
    log = charlog(p)
    u = open_sums(p, log, b)
    c = boundary(p, log, b)
    tr = [scale(add(x, c), F(1, p*p)) for x in u]
    fermat = [scale(sum_only(p, log, v), F(1, p*p)) for j in range(6)
              for v in [shift(b, j)] if all(v)]
    # Check the Fermat trace using two independent decompositions.
    a = Z
    d = ONE
    for v in fermat:
        check(mul(v, conj(v)) == ONE, "purity", v)
        a = add(a, v)
        d = mul(d, v)
    check(tr[0] == a, "boundary", b, tr[0], a)
    delta = scale(d, chi(1-t**6, p))
    T = tr[6*t % p]
    if len(fermat) == 2:
        poly = [delta, scale(T, -1), ONE]
        check(mul(delta, conj(T)) == T)
    elif len(fermat) == 3:
        poly = [scale(delta, -1), mul(delta, conj(T)), scale(T, -1), ONE]
    else:
        raise ValueError(b)
    return T, delta, poly, c


def trim(P):
    while P and not P[-1]:
        P.pop()
    return P


def gcd_poly(P, Q):
    P, Q = list(map(F, P)), list(map(F, Q))
    while Q:
        while len(P) >= len(Q):
            c, j = P[-1]/Q[-1], len(P)-len(Q)
            for i in range(len(Q)):
                P[i+j] -= c*Q[i]
            trim(P)
        P, Q = Q, P
    return [x/P[-1] for x in P]


def rational_poly(P):
    if all(v[1] == 0 for v in P):
        return [v[0] for v in P]
    out = [Z]*(2*len(P)-1)
    for i, v in enumerate(P):
        for j, w in enumerate(P):
            out[i+j] = add(out[i+j], mul(v, conj(w)))
    check(all(v[1] == 0 for v in out))
    return [v[0] for v in out]


def quotient_test(b):
    if set(hodge(b)) == {2}:
        return method(b)
    r = "".join(map(str, orbit(b)))
    if r in ("000033", "000024"):
        return method(b)
    if r in ("001122", "000222"):
        size = 3 if r == "001122" else 2
        blocks = [tuple(i for i, v in enumerate(b) if v == x) for x in sorted(set(b))]
        # For 000222 form three pairs, and for 001122 make two triples.
        sets = tuple(zip(*blocks))
        check(all(len(I) == size for I in sets))
        return ("sym3" if size == 3 else "cubic",) + sets
    return None


def test_all_characters(p, t):
    log = charlog(p)
    labels = Counter()
    protected = 0
    for a in product(range(6), repeat=4):
        b = (0,) + a + ((-sum(a)) % 6,)
        labels[orbit(b)] += 1
        test = quotient_test(b)
        if not test:
            continue
        if test[0] == 'sym3':
            # Just permutation groups with distinct entries and no period.
            from itertools import permutations
            perms = set()
            for J, K in product(permutations(test[1]), permutations(test[2])):
                c = list(b)
                for i, j in zip(test[1]+test[2], J+K):
                    c[i] = b[j]
                perms.add(shift(c, -c[0]))
            check(len(perms) == 36)
        elif test[0] == 'cubic':
            distinct_translates(b, ('triple',)+test[1:])  # Same sign parity.
        else:
            distinct_translates(b, test)
        protected += len(hodge(b))
    # Direct affine sum over the six original variables, retaining zeros.
    dist = {(0, 1): 1}
    for _ in range(6):
        step = defaultdict(int)
        for (s, u), count in dist.items():
            for x in range(p):
                step[(s+x**6) % p, u*x % p] += count
        dist = step
    raw = sum(n for (s, u), n in dist.items() if (s-6*t*u) % p == 0)
    check((raw-1) % (p-1) == 0 and sum(dist.values()) == p**6)
    N = (raw-1)//(p-1)
    total = Z
    for b, n in labels.items():
        v = add(open_sums(p, log, b)[6*t % p], boundary(p, log, b))
        total = add(total, scale(v, n))
    check(total == (N, 0), total, N)
    check(protected == 1170 + 60 + 90 + 270 + 80 == 1670, protected)
    print("all 1296 characters recover #X =", N, "surface or cubic sectors =", protected)
    return N


def torsion_orders(P):
    # All n with phi(n)<=6. At degree at most six none else can occur.
    orders = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18)
    # For each n, count roots of exact order n by subtracting the proper
    # divisor counts. The gcd with X^n-1 always counts distinct roots.
    exact = {}
    for n in orders:
        count = len(gcd_poly(P, [-1]+[0]*(n-1)+[1])) - 1
        exact[n] = count - sum(c for d, c in exact.items() if n % d == 0)
    return [n for n in exact if exact[n]]


def show(p, t, verify=False):
    print(f"p={p}, t={t}, sign={chi(1-t**6, p)}")
    for name in ("000015", "000114", "000123", "000255", "000345"):
        b = tuple(map(int, name))
        T, delta, polynomial, c = forced_trace(p, t, b)
        Q = rational_poly(polynomial)
        disc_ok = len(gcd_poly(Q, [i*v for i, v in enumerate(Q)][1:])) == 1
        if verify:
            check(disc_ok and torsion_orders(Q) == ([2] if name == "000015" else []))
            if name == "000015":
                check(T == (F(15,19), 0) and delta == (-1, 0))
        showpair = lambda v: ",".join(map(str, v))
        print(name, "T", showpair(T), "det", showpair(delta), "boundary", showpair(c),
              "torsion orders", torsion_orders(Q), "norm squarefree", disc_ok)


if __name__ == '__main__':
    p, t = 19, 2
    show(p, t, True)
    N = test_all_characters(p, t)
    tr, tr2 = (counts(p, i, [t])[t][1] for i in [1, 2])
    delta = chi(t**6-1, p)
    a = tr-delta
    b = (tr*tr-tr2)/2-delta*a-2
    check((delta, a, b) == (1, F(-297,361), F(-12550,6859)))
    check(split_test(a, b) == 'pass')
    print("invariant block: tr, tr2, det, a, b =", tr, tr2, delta, a, b)
