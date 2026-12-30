#!/usr/bin/env python3
"""Finite linear algebra for the two quartic deformation loci.

Only the ranks for 1 and 3 classes and the support calculations enter the
proof. The rows at 17 test rejection of an unlucky reduction of the minor.
"""
from itertools import product
from math import comb


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


def degree(d):
    return [x for x in product(range(3), repeat=6) if sum(x) == d]


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def dual(x):
    return tuple(2-i for i in x)


def code(x):
    return ''.join(map(str, x))


def vec(s):
    return tuple(map(int, s))


U, T, W = map(degree, (2, 4, 6))
extra = list(map(vec, ('021021', '021012', '020121')))
support = [a for a in W if a.count(2) == 3] + extra + list(map(dual, extra))
wt = {w: i for i, w in enumerate(W)}
table = [[wt.get(plus(t, u)) for t in T] for u in U]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def kernel(rows, n, p):
    # Reduced row echelon form. Keys are pivot coordinates.
    basis = {}
    for row in rows:
        v = [a % p for a in row]
        check(len(v) == n, 'bad input width')
        for i, b in basis.items():
            if v[i]:
                v = [(x-v[i]*y) % p for x, y in zip(v, b)]
        pivot = next((i for i, x in enumerate(v) if x), None)
        if pivot is None:
            continue
        inv = pow(v[pivot], -1, p)
        v = [x*inv % p for x in v]
        for j, b in basis.items():
            if b[pivot]:
                basis[j] = [(x-b[pivot]*y) % p for x, y in zip(b, v)]
        basis[pivot] = v
    check(all(b[j] == (i == j) for i, b in basis.items() for j in basis),
          'pivot submatrix')
    vectors = [[(-basis[i][j]) % p if i in basis else int(i == j)
                for i in range(n)] for j in range(n) if j not in basis]
    check(all(dot(row, x) % p == 0 for x in vectors for row in rows),
          'kernel substitution')
    return vectors


def ranks(p, k):
    # w_i coefficients are integer powers, evaluated modulo p.
    classes = [{w: pow(2, j*i*i+i+1, p) for i, w in enumerate(support)}
               for j in range(1, k+1)]
    rows = [[c.get(dual(plus(t, u)), 0) for t in T]
            for c in classes for u in U]
    tangent = kernel(rows, len(T), p)
    images = []
    for x in tangent:
        for row in table:
            w = [0]*len(W)
            for i, a in enumerate(x):
                if a and row[i] is not None:
                    w[row[i]] += a
            check(all(sum(w[wt[dual(v)]]*a for v, a in c.items()) % p == 0
                      for c in classes), 'pairing with imposed class')
            images.append(w)
    image_codim = len(kernel(images, len(W), p))
    return len(T)-len(tangent), len(W)-image_codim


def monomial_lie():
    # A squarefree t annihilates the whole chosen support iff every
    # term of t times that support vanishes in the truncated ring.
    moves = [t for t in T if t.count(1) == 4 and
             all(max(plus(t, a)) > 2 for a in support)]
    print('squarefree directions', *map(code, moves))
    check(len(moves) == 11, 'common squarefree directions')
    maps = []
    for a, b in product(moves, repeat=2):
        if a == b:
            continue
        edges = [(u, minus(plus(a, u), b)) for u in U
                 if plus(a, u) in wt and minus(plus(a, u), b) in U]
        check(len({x for x, y in edges}) == len(edges) ==
              len({y for x, y in edges}), 'partial permutation')
        maps.append(edges)
    singles = [e[0] for e in maps if len(e) == 1]
    check(all((y, x) in singles for x, y in singles), 'reverse units')
    vertices = {singles[0][0]}
    while True:
        more = {y for x, y in singles if x in vertices} - vertices
        if not more:
            break
        vertices |= more
    check(len(vertices) >= 3, 'need three known vertices')
    print('initial directed units', len(singles), 'connected vertices',
          len(vertices), *sorted(map(code, vertices)))
    # For diagonal matrices supported on known vertices with trace zero,
    # a row e_y - e_x is read modulo the constant row on those vertices.
    # Record precisely the units isolated by these weights.
    stages = []
    while len(vertices) < len(U):
        new = set()
        v = sorted(vertices)

        def weight(x, y):
            h = [int(z == y)-int(z == x) for z in v]
            return tuple(c-h[-1] for c in h[:-1])

        isolated = set()
        for edges in maps:
            w = [weight(x, y) for x, y in edges]
            for (x, y), z in zip(edges, w):
                if any(z) and w.count(z) == 1:
                    isolated.add((x, y))
        for x, y in isolated:
            if x in vertices and y not in vertices and (y, x) in isolated:
                new.add(y)
        check(new, 'weight propagation stalled')
        stages.append(len(new))
        print('additional vertices', *sorted(map(code, new)))
        vertices |= new
    print('propagation', stages, 'total', len(vertices))

    # Column convention, so the last letter acts first. The middle
    # conjugate operator deletes the specified monomial.
    s, t, u, r = map(vec, ('001111', '110011', '110101', '000110'))
    check(all(x in moves for x in (s, t, u)) and r in U, 'bracket inputs')
    letters = {'s': s, 't': t, 'u': u, 'd': tuple(-i for i in s)}
    terms = {'s': 1}
    for c in 'dtu':
        a = {}
        for w, k in terms.items():
            a[w+c] = a.get(w+c, 0)+k
            a[c+w] = a.get(c+w, 0)-k
        terms = a
    survives = []
    for w, k in terms.items():
        x = r
        for c in w[::-1]:
            x = plus(x, letters[c])
            if sum(x) not in (2, 6, 10) or min(x) < 0 or max(x) > 2:
                break
        else:
            survives.append((w, k, code(x)))
    check(survives == [('utds', -1, '220222')], 'unique bracket path')
    print('nonzero word among', len(terms), survives)


def complete_intersections():
    # Independently expand the Chern and Pontryagin classes.
    def coefficient(N, a, b, i):
        return sum(comb(N, i-j-k)*(-a)**j*(-b)**k
                   for j in range(i+1) for k in range(i-j+1))
    for b in range(1, 201):
        euler = 4*b*coefficient(7, 4, b, 4)
        p1, p2 = (coefficient(7, 16, b*b, j) for j in (1, 2))
        sig45 = 4*b*(7*p2-p1*p1)
        new = euler-188
        check(new == 4*(b-1)*(b**4-2*b**3+7*b*b+8*b+47),
              'new rank')
        check(sig45 == 4*b*(1074+45*b*b+6*b**4), 'signature')
        check(sig45 % 45 == 0 and new % 4 == 0, 'integrality')
        sig = sig45//45
        if b >= 3:
            check(new > sig-100 > 0, 'indefinite new pairing')
        if b in (1, 3, 4, 5, 7):
            print('b', b, 'fourth rank', euler-4, 'signature', sig,
                  'new rank', new)


def main():
    check([len(degree(i)) for i in (2, 4, 6, 8, 10)] ==
          [21, 90, 141, 90, 21], 'Jacobian dimensions')
    check(len(set(support)) == len(support) == 26 and
          set(support) == set(map(dual, support)), 'real support')
    for p in (11, 17, 101):
        for k in (1, 2, 3):
            result = ranks(p, k)
            expected = (60, 136) if (p, k) == (17, 3) else (21*k, 141-k)
            check(result == expected, 'rank verification')
            tag = ['(control)'] if (p, k) == (17, 3) else []
            print('mod', p, 'classes', k, 'constraint and image ranks',
                  *result, *tag)
    monomial_lie()
    complete_intersections()


if __name__ == '__main__':
    main()
