"""The four-plane presentation test, using rational intersection numbers."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product


def check(t, text):
    if not t:
        raise ArithmeticError(text)


G = list(permutations(range(6)))
A = ((0, 1), (2, 3), (4, 5))
B = ((0, 1), (2, 4), (3, 5))


def plane(pairs, s):
    return tuple((i, j, int(r)) for (i, j), r in zip(pairs, s))


def packet(i, j, k):
    if i in '13':
        return ((1, plane(A, i+'35')), (-1, plane(A, i+'53')),
                (1, plane(B, i+'35')), (-1, plane(B, i+'53')))
    return ((-1, plane(A, '5'+j+k)), (-1, plane(A, '3'+j+k)),
            (1, plane(B, '1'+j+k)), (1, plane(B, '7'+j+k)))


def transform(P, g):
    return tuple(sorted((g[i], g[j], r) if g[i] < g[j] else (g[j], g[i], 8-r)
                        for i, j, r in P))


def relabel(X, g):
    return tuple((a, transform(P, g)) for a, P in X)


def element(g):
    f = sum(i == g[i] for i in range(6))
    h = sum(i < g[i] and g[g[i]] == i for i in range(6))
    s = (-1)**sum(g[i] > g[j] for i in range(6) for j in range(i+1, 6))
    return s*(1 + 5*(f-1) + 9*(f*(f-1)//2+h-f))


@lru_cache(maxsize=None)
def basis_id(P):
    # A row per coordinate, encoding phase times free variable.
    out = [None]*6
    for a, (i, j, e) in enumerate(P):
        out[i], out[j] = (a, e), (a, 0)
    return tuple(out)


@lru_cache(maxsize=50000)
def intersection(P, Q):
    # Impose Q on the three free variables of P over the eighth roots.
    phi = basis_id(P)
    edges = [[] for _ in range(3)]
    for i, j, e in Q:
        a, r = phi[i]
        b, s = phi[j]
        c = (s+e-r) % 8
        edges[a].append((b, -c))
        edges[b].append((a, c))
    fixed = {}
    dim = 0
    for i in range(3):
        if i in fixed:
            continue
        fixed[i] = 0
        ok = True
        L = [i]
        while L:
            u = L.pop()
            for v, w in edges[u]:
                t = (fixed[u]+w) % 8
                if v not in fixed:
                    fixed[v] = t
                    L.append(v)
                elif fixed[v] != t:
                    ok = False
        dim += int(ok)
    return (1-(-3)**dim)//4


def pairing(X, Y):
    return sum(a*b*intersection(P, Q) for a, P in X for b, Q in Y)


def certified_gram(Xs):
    # Maintain the inverse of the Gram matrix of selected translates
    # modulo p. Add a translate exactly when the Schur complement is
    # a unit. The selected integer determinant is then nonzero.
    p = 1009
    chosen, ids, inv = [], [], []
    determinant = 1
    for i, X in enumerate(Xs):
        for j, g in enumerate(G):
            if len(chosen) == 67:
                break
            Y = relabel(X, g)
            u = [pairing(Z, Y) % p for Z in chosen]
            v = [sum(a*b for a, b in zip(u, r)) % p for r in inv]
            t = (pairing(Y, Y)-sum(a*b for a, b in zip(u, v))) % p
            if not t:
                continue
            s = pow(t, -1, p)
            determinant = determinant*t % p
            inv = [[(b+s*c*w) % p for b, w in zip(r, v)]+[-s*c % p]
                   for r, c in zip(inv, v)]
            inv.append([(-s*c) % p for c in v]+[s])
            chosen.append(Y)
            ids.append((i, j))
        print('after family', i+1, 'independent translates', len(chosen))
    check(len(chosen) == 67 and determinant, '67 by 67 minor')
    # Direct matrix product certificate, including all integer entries.
    M = [[pairing(x, y) for y in chosen] for x in chosen]
    check(all(sum(c*d for c, d in zip(row, col)) % p == int(i == j)
              for i, row in enumerate(M) for j, col in enumerate(inv)),
          'inverse check')
    print('determinant modulo', p, determinant)
    print('translate indices by family', [[j for k, j in ids if k == i]
                                           for i in range(len(Xs))])


def binary():
    # Check separation of every possible normalized plane column by
    # the binary features used in the argument.
    def match(L):
        if not L:
            yield ()
            return
        for j in range(1, len(L)):
            for rest in match(L[1:j]+L[j+1:]):
                yield ((L[0], L[j]),) + rest
    cols = set()
    for M in match(tuple(range(6))):
        for t in product((1, 3, 5, 7), repeat=3):
            s, u, w = [0]*6, [0]*6, [[0]*6 for _ in range(6)]
            for (i, j), a in zip(M, t):
                s[i] = s[j] = w[i][j] = w[j][i] = 1 if a in (1, 7) else -1
                u[i] = 1 if a in (1, 3) else -1
                u[j] = -u[i]
            col = tuple(s+u+[2*w[i][j]-s[i] for i in range(6)
                              for j in range(6) if i != j])
            check(set(col) == {-1, 1}, 'binary feature')
            cols.add(col)
    check(len(cols) == 960, 'all features distinct')
    print('distinct sign columns', len(cols), 'length', len(next(iter(cols))))


if __name__ == '__main__':
    binary()
    tests = [packet(*s) for s in ('100', '300', '017', '035')]
    weights = [element(g) for g in G]
    check(sum(a*a for a in weights) == 720*(1+25+81), 'character norm')
    for i, x in enumerate(tests):
        check(sum(a for a, _ in x) == 0, 'primitive')
        corr = [pairing(x, relabel(x, g)) for g in G]
        proj = sum(e*c for e, c in zip(weights, corr))
        check(corr[0] > 0 and proj == 0, 'nonzero stationary class')
        print('family', i+1, 'norm', corr[0], 'projector numerator', proj)
    certified_gram(tests)
