"""Certificates for the symmetric quartic fourfold argument, standard library."""
from collections import Counter
from itertools import combinations_with_replacement as multisets
from itertools import permutations, product
from math import factorial


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def rank(rows, p):
    basis = {}
    index = []
    for i, row in enumerate(rows):
        v = [a % p for a in row]
        for j, a in enumerate(v):
            if not a:
                continue
            if j not in basis:
                k = pow(a, -1, p)
                basis[j] = [k*x % p for x in v]
                index.append(i)
                break
            for s, x in enumerate(basis[j]):
                v[s] = (v[s]-a*x) % p
    return len(basis), index


def X(i, r=1):
    return {tuple(r*int(j == i) for j in range(6)): 1}


def orbit(s):
    return {v: 1 for v in sorted(set(permutations(tuple(map(int, s)))))}


def add(*polys):
    f = Counter()
    for g in polys:
        f.update(g)
    return {k: v for k, v in f.items() if v}


def diff(a, b):
    return add(a, {u: -v for u, v in b.items()})


def mul(a, b):
    c = Counter()
    for u, v in a.items():
        for w, z in b.items():
            c[tuple(i+j for i, j in zip(u, w))] += v*z
    return c


W = [w for w in product(range(3), repeat=6) if sum(w) == 6]
pos = {w: i for i, w in enumerate(W)}
dual = [pos[tuple(2-j for j in w)] for w in W]


def project(g):
    # Reduction from higher poles, omitting a common nonzero scalar.
    out = [0]*len(W)
    for u, x in g.items():
        t = tuple(j % 4 for j in u)
        if t not in pos:
            continue
        for j in u:
            while j > 2:
                x *= j-3
                j -= 4
        out[pos[t]] += x
    return out


def words():
    return [[orbit('200000'), orbit('110000')],
            [diff(X(0, 2), X(1, 2)),
             mul(diff(X(0), X(1)), add(*[X(i) for i in range(2, 6)]))],
            [mul(diff(X(0), X(1)), diff(X(2), X(3)))]]


T = [orbit(s) for s in ('220000', '211000', '111100')]


def duality(A, B, socle):
    return tuple(sum(x[i]*y[dual[i] if socle else i] for i in range(len(W)))
                 for x in A for y in B)


def tr(a):
    return a[0], a[2], a[1], a[3]


def times2(a, b):
    e, f, g, h = a
    i, j, k, l = b
    return e*i+f*k, e*j+f*l, g*i+h*k, g*j+h*l


def mm(a, b, *tail):
    t = times2(a, b)
    for y in tail:
        t = times2(t, y)
    return t


def flat(A):
    return [x for c in A for x in c]


def upper_piece(P, tag, exp):
    A = [tuple(project(mul(u, t)) for u in P) for t in T]
    I = range(3)
    E = {(i, j): duality(A[i], A[j], False) for i in I for j in I}
    B = {(i, j): duality(A[i], A[j], True) for i in I for j in I}
    check(all(tr(b) == b for b in B.values()), 'commuting horizontals')

    # Apply [[[bar(N_j),N_i],N_k],N_l] as a functional of the four
    # entries of the unknown adjoint metric on the two-dimensional U.
    def entry(i, j, k, l, S):
        x = mm(E[l, j], tr(S), B[i, k])
        y = mm(B[l, i], S, E[j, k])
        z = mm(B[l, k], S, E[j, i])
        return (x[1]-x[2])-(y[1]-y[2])-(z[1]-z[2])
    four = [tuple(entry(i, j, k, l, tuple(int(a == b) for b in range(4)))
                  for a in range(4)) for i, j, k, l in product(I, repeat=4)]
    # Below are the negative-degree-one blocks of threefold brackets
    # using the full degree-two piece, together with the initial blocks.
    J = 0, 1, -1, 0
    rows = [flat(x) for x in A]
    for i, j, k in product(I, repeat=3):
        v = [0]*(2*len(W))
        for x, y, z in [(i, j, k), (j, i, k), (k, i, j)]:
            M = mm(J, B[y, z])
            for b, c, r in product(range(2), range(2), range(len(W))):
                v[b*len(W)+r] += A[x][c][r]*M[2*c+b]
        rows.append(v)
    for p in (101, 1009):
        r = rank([a for g in A for a in g], p)[0]
        s, is_ = rank(four, p)
        t, it = rank(rows, p)
        check((r, s, t) == (exp, 4, 2*exp), 'negative piece dimensions')
        print('mod', p, tag, 'image', r, 'fourth bracket', s,
              'pivots', is_, 'negative one', t, 'pivots', it)


def last_piece(P):
    rows = [project(mul(P[0], t)) for t in T]
    for i, j in multisets(range(3), 2):
        rows.append(project(mul(mul(P[0], T[i]), T[j])))
    for p in (101, 1009):
        r = rank(rows[:3], p)[0]
        s, ids = rank(rows, p)
        check((r, s) == (3, 5), 'second derivatives needed')
        print('mod', p, 'two-row image', r, 'with second derivatives', s, ids)


def characters():
    # Check multiplicities directly using the permutation characters on
    # points and on two-subsets, without constructing any Specht modules.
    for d in (2, 6, 10):
        mon = [a for a in product(range(3), repeat=6) if sum(a) == d]
        total = [0, 0, 0]
        for g in permutations(range(6)):
            a = sum(i == g[i] for i in range(6))
            b = sum(i < g[i] and g[g[i]] == i for i in range(6))
            mult = sum(all(x[i] == x[g[i]] for i in range(6)) for x in mon)
            for i, k in enumerate((1, a-1, a*(a-1)//2+b-a)):
                total[i] += k*mult
        vals = [x//factorial(6) for x in total]
        check(vals == ([4, 5, 5] if d == 6 else [2, 2, 1]), 'multiplicities')
        print('R', d, 'multiplicities', vals, 'dimension', len(mon),
              'remaining', len(mon)-sum(x*y for x, y in zip(vals, [1, 5, 9])))


# Univariate polynomials in ascending degree over a small prime field.
def trim(x):
    while x and not x[-1]:
        x.pop()
    return x


def plus(p, *polys):
    return trim([sum(f[i] for f in polys if i < len(f)) % p
                 for i in range(max(map(len, polys)))])


def mult(p, *fs):
    z = [1]
    for f in fs:
        if not f:
            return []
        g = [0]*(len(z)+len(f)-1)
        for i, a in enumerate(z):
            for j, b in enumerate(f):
                g[i+j] = (g[i+j]+a*b) % p
        z = trim(g)
    return z


def gcd(p, x, y):
    while y:
        while len(x) >= len(y):
            x = plus(p, x, mult(p, [0]*(len(x)-len(y))+[-x[-1]*pow(y[-1], -1, p)], y))
        x, y = y, x
    return mult(p, x, [pow(x[-1], -1, p)])


def collision(p):
    def Q(a, b=1):
        return a*pow(b, -1, p) % p
    b, c, d, e, S = 2, Q(-7, 48), Q(1, 2), 3, Q(-3, 2)
    result = []
    for j in [1, 2, 3, 4, 5]:
        if j < 4:
            a, h = [0, Q(j-6, j)], [0, 1]
            z = plus(p, [S], mult(p, [-1], plus(p, a, h)))
            v = [a]*j+[h]*(6-j)
        elif j == 4:
            a, h, z = [Q(-S, 3)], [0, 1], [Q(4*S, 3), -1]
            v = [a]*4+[h, z]
        else:
            a, h, z = [0, 1], [-S, -2], [2*S, 1]
            v = [a]*3+[h]*2+[z]
        check(not plus(p, *v), 'centered coordinates')
        s2, s3, s4 = [plus(p, *(mult(p, *([t]*k)) for t in v)) for k in (2, 3, 4)]
        f = plus(p, s4, mult(p, [b], s3), mult(p, [c], s2, s2),
                 mult(p, [d], s2), [e])
        q = plus(p, mult(p, a, h), mult(p, a, z), mult(p, h, z),
                 mult(p, [-c], s2), [-Q(d, 2)])
        check(len(q) == 3 and len(f) == 5, 'leading coefficients preserved')
        common = gcd(p, q, f)
        result.append(common)
        if j in (2, 3):
            diffs = [plus(p, u, mult(p, [-1], w)) for u, w in [(a, h), (a, z), (h, z)]]
            check(gcd(p, q, mult(p, *diffs)) == [1], 'transverse Hessian blocks')
            check(gcd(p, q, [q[1], 2*q[2] % p]) == [1], 'radial Hessian')
    check(result == [[1], [p-1, 1], [2, 0, 1], [1], [1]], 'collision profiles')
    print('mod', p, 'monic gcds in order 15 24 33 411 321', result)


if __name__ == '__main__':
    characters()
    upper_piece(words()[0], 'trivial', 4)
    upper_piece(words()[1], 'standard', 5)
    last_piece(words()[2])
    for prime in (101, 1009):
        collision(prime)
