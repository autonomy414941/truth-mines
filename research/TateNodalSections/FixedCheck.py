"""Exact controls for FixedFibers and Tori. Standard library, no network."""
from collections import Counter, defaultdict, deque
from itertools import product
from math import gcd


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def mul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def root(i):
    return ((1, 0), (0, 1), (-1, 0), (0, -1))[i % 4]


def addmul(row, i, a):
    x, y = row.get(i, (0, 0))
    row[i] = (x+a[0], y+a[1])


def characters(p):
    # Character modulo the subgroup of fourth powers, by explicit cosets.
    subgroup = {pow(i, 4, p) for i in range(1, p)}
    g = next(i for i in range(1, p) if i*i % p not in subgroup)
    table = {t*pow(g, i, p) % p: i for t in subgroup for i in range(4)}
    require(len(table) == p-1 and table[p-1] == 0, 'four cosets')
    return table


def jacobi(p, char):
    # Convolve the six nontrivial character functions under addition.
    # Sum at zero divided by p-1 equals minus the Jacobi sum at one.
    result = Counter()
    for counts in sorted(Counter(tuple(x.count(i) for i in (1, 2, 3))
                                 for x in labels).items()):
        (n1, n2, n3), multiplicity = counts
        row = {0: (1, 0)}
        for k in [1]*n1 + [2]*n2 + [3]*n3:
            nxt = {}
            for t, a in row.items():
                for u, i in char.items():
                    addmul(nxt, (t+u) % p, mul(a, root(k*i)))
            row = nxt
        x, y = row[0]
        require(x % (p-1) == y % (p-1) == 0, 'integral eigenvalue')
        result[x//(p-1), y//(p-1)] += multiplicity
    return result


def point_count(p, quadratic=False):
    # Direct count by addition of fourth-power histograms. For F_(p^2)
    # use coordinate pairs with u^2 a nonsquare and no character input.
    t = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    q = p*p if quadratic else p
    def square(x, y):
        return ((x*x+t*y*y) % p, 2*x*y % p)
    hist = Counter(square(*square(j % p, j//p)) for j in range(q))
    row = {(0, 0): 1}
    for _ in range(6):
        nxt = defaultdict(int)
        for (x, y), a in row.items():
            for (r, s), c in hist.items():
                nxt[(x+r) % p, (y+s) % p] += a*c
        row = nxt
    require(sum(row.values()) == q**6, 'affine total')
    num = row[(0, 0)]-1
    require(num % (q-1) == 0, 'projective orbit')
    return num//(q-1) - sum(q**i for i in range(5))


labels = [x for x in product((1, 2, 3), repeat=6) if sum(x) % 4 == 0]


def fermat():
    require(Counter(map(sum, labels)) == {8: 21, 12: 141, 16: 21},
            'Fermat Hodge numbers')
    for p in (17, 41, 73, 89, 97):
        char = characters(p)
        roots = jacobi(p, char)
        jac = {}
        for x in range(2, p):
            addmul(jac, 0, root(char[x]+char[1-x+p]))
        a, b = mul(jac[0], jac[0])
        require(a*a+b*b == p*p and a*b != 0, 'nontorsion unit ratio')
        require(roots == {(p*p, 0): 141, (p*a, p*b): 21, (p*a, -p*b): 21},
                'Jacobi spectrum')
        tr = point_count(p)
        require(tr == sum(x*n for (x, y), n in roots.items()), 'prime trace')
        tr2 = '-'
        if p in (17, 41):
            tr2 = point_count(p, True)
            require(tr2 == sum((x*x-y*y)*n for (x, y), n in roots.items()),
                    'quadratic trace')
        print('Fermat', p, 'primitive traces', tr, tr2,
              'rank at root 1 after twist', roots[p*p, 0],
              'other root up to conjugation', (p*a, p*abs(b)))
    for p in (3, 7, 11, 19, 23):
        tr, tr2 = point_count(p), point_count(p, True)
        require(tr == -p*p and tr2 == 183*p**4, 'inert control')
        print('Fermat inert', p, 'primitive traces', tr, tr2,
              'all 183 reach 1 after squaring and twisting')


def matchings(L):
    if not L:
        yield ()
        return
    for i in range(1, len(L)):
        for tail in matchings(L[1:i]+L[i+1:]):
            yield ((L[0], L[i]),) + tail


def plane_coeffs(p):
    h = next(x for x in range(2, p) if pow(x, 4, p) == p-1)
    planes = []
    for pairs in matchings(tuple(range(6))):
        for powers in product(range(4), repeat=3):
            planes.append(tuple((i, j, pow(h, 2*k+1, p))
                                for (i, j), k in zip(pairs, powers)))
    return planes


def intersection(A, B, p):
    # Number of independent free coordinates in simultaneous plane equations.
    # Each component is determined by one value, possibly forced to zero.
    links = defaultdict(list)
    for i, j, r in A+B:
        links[j].append((i, r))
        links[i].append((j, pow(r, -1, p)))
    dim, values = 0, {}
    for i in range(6):
        if i in values:
            continue
        values[i], consistent = 1, True
        stack = [i]
        while stack:
            u = stack.pop()
            for v, r in links[u]:
                x = values[u]*r % p
                if v not in values:
                    values[v] = x
                    stack.append(v)
                elif x != values[v]:
                    consistent = False
        dim += int(consistent)
    # dim is one plus the projective dimension, zero for empty.
    return (1-(-3)**dim)//4


def surfaces():
    pairs = list(matchings(tuple(range(6))))
    require(len(pairs) == 15, 'matching count')
    spectrum = Counter()
    for a in product(range(4), repeat=3):
        coeff = {}
        for b in product(range(4), repeat=3):
            dim = b.count(0)
            weight = -(-3)**dim  # Four times the intersection minus the ambient 1.
            x, y = root(sum(i*j for i, j in zip(a, b)))
            addmul(coeff, 0, (x*weight, y*weight))
        spectrum[coeff[0]] += 1
        require((coeff[0] != (0, 0)) == (0 not in a), 'Fourier support')
    seen = {a for a in labels if any(all((a[i]+a[j]) % 4 == 0
                                         for i, j in pairs0) for pairs0 in pairs)}
    require(seen == {a for a in labels if sum(a) == 12}, 'plane characters')
    require(spectrum == {(64, 0): 27, (0, 0): 37}, 'plane Gram eigenvalues')
    for p in (17, 41, 73):
        planes = plane_coeffs(p)
        require(len(set(planes)) == 960, 'plane count')
        ints = Counter(intersection(planes[0], A, p) for A in planes)
        require(set(ints) == {-2, 0, 1, 7} and ints[7] == 1, 'sharp bounds')
        for i, A in enumerate(planes[:64]):
            require(intersection(planes[0], A, p) ==
                    (1-(-3)**sum(x == y for x, y in zip(A, planes[0])))//4,
                    ('same matching', i))
        print('planes', p, 'count', len(planes), 'primitive support', len(seen),
              'intersection histogram', sorted(ints.items()))


def matmul(A, B, p):
    bt = list(zip(*B))
    return [[sum(x*y for x, y in zip(r, c)) % p for c in bt] for r in A]


def combine(A, B, a, p):
    return [[(x+a*y) % p for x, y in zip(r, s)] for r, s in zip(A, B)]


def flat(M):
    return [x for r in M for x in r]


def matrix(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def invert(A, p):
    n = len(A)
    M = [r+[int(i == j) for j in range(n)] for i, r in enumerate(A)]
    for i in range(n):
        pivot = next((j for j in range(i, n) if M[j][i] % p), None)
        if pivot is None:
            return None
        M[i], M[pivot] = M[pivot], M[i]
        a = pow(M[i][i], -1, p)
        M[i] = [a*x % p for x in M[i]]
        for j in range(n):
            if j != i:
                M[j] = [(x-M[j][i]*y) % p for x, y in zip(M[j], M[i])]
    return [row[n:] for row in M]


def independent(r, basis, p):
    r = list(r)
    for j, a in enumerate(r):
        if a % p == 0:
            continue
        if j not in basis:
            k = pow(a, -1, p)
            basis[j] = [x*k % p for x in r]
            return True
        for i in range(j, len(r)):
            r[i] = (r[i]-a*basis[j][i]) % p
    return False


def lie(generators, p):
    basis, queue = {}, deque(generators)
    while queue:
        x = queue.popleft()
        if independent(flat(x), basis, p):
            for y in generators:
                queue.append(combine(matmul(x, y, p), matmul(y, x, p), -1, p))
    fixed = {}
    for g in generators:
        for row in g:
            independent(row, fixed, p)
    return len(basis), len(generators[0])-len(fixed)


def tori():
    # Work in the split form with consecutive paired coordinates.
    for p in (101, 257):
        for n in (4, 6, 8, 10, 12):
            I = matrix(n, lambda i, j: int(i == j))
            J = matrix(n, lambda i, j: int(i ^ 1 == j))
            T = [matrix(n, lambda i, j: int(i == j == 2*a)
                        - int(i == j == 2*a+1)) for a in range(n//2-1)]
            require(lie(T+T, p) == (n//2-1, 2), 'aligned tori')
            for k in range(2, 40):
                def f(i, j):
                    return pow(k, (n*i+j+1)**2 + i, p)
                X = matrix(n, lambda i, j: (f(i ^ 1, j)-f(j, i ^ 1)) % p)
                minus = invert(combine(I, X, -1, p), p)
                if minus is None:
                    continue
                G = matmul(combine(I, X, 1, p), minus, p)
                Gi = invert(G, p)
                require(Gi is not None and
                        matmul(matmul(list(zip(*G)), J, p), G, p) == J,
                        'orthogonal Cayley matrix')
                together = T+[matmul(matmul(G, H, p), Gi, p) for H in T]
                L, F = lie(together, p)
                if L == n*(n-1)//2 and F == 0:
                    break
            else:
                raise ArithmeticError('no full-rank pair')
            print('tori', p, 'dim', n, 'parameter', k,
                  'Lie rank', L, 'aligned rank', n//2-1,
                  'common fixed', F, 'aligned fixed', 2)


def denominators():
    # Example in the diagonal lattice (1,1,7). The lattice embedded in a
    # given quartic is allowed to be commensurable with this coordinate one.
    for ell in (5, 13, 17, 29):
        t = next(i for i in range(1, ell) if (i*i+1) % ell == 0)
        for m in range(1, 11):
            require((1+t*t) % ell**m == 0, 'approximate null pair')
            a, b, c = 1-t*t, 2*t, 1+t*t
            g = gcd(abs(a), b)
            require(c % g == 0 and g in (1, 2), 'primitive reduction')
            norm = (a//g)**2+(b//g)**2
            require(norm == (c//g)**2 and norm % ell**(2*m) == 0,
                    'norm growth')
            t = next(t+i*ell**m for i in range(ell)
                     if (1+(t+i*ell**m)**2) % ell**(m+1) == 0)
        print('unit-line model', ell, 'm', m, 'divisibility at least', 2*m,
              'primitive norm', norm)


if __name__ == '__main__':
    fermat()
    surfaces()
    tori()
    denominators()
