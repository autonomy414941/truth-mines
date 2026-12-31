"""Exact intersection, support, and first-order tests for PlaneCost."""
from collections import Counter
from itertools import permutations, product
from math import factorial
from fractions import Fraction


def check(t, label):
    if not t:
        raise ArithmeticError(label)


def matchings(items):
    if not items:
        yield ()
        return
    for j in range(1, len(items)):
        for tail in matchings(items[1:j]+items[j+1:]):
            yield ((items[0], items[j]),) + tail


def graph_counts(n, a):
    # Matchings equivalent by permuting the entries of each block have
    # the same count. Keep the block order. Do not quotient the labels.
    graphs = Counter()
    for pairs in matchings(tuple(range(2*n*a))):
        graph = tuple(sorted((i//n, j//n) for i, j in pairs))
        graphs[graph] += 1
    return graphs


def overlap(graph, n, a):
    # Independent enumeration of all compatible edge labels by recursion.
    # Each block has every nonzero label exactly once.
    full = set(range(1, n+1))
    left = [set(full) for _ in range(2*a)]
    def branch(k):
        if k == len(graph):
            return 1
        i, j = graph[k]
        total = 0
        for x in tuple(sorted(left[i])):
            y = n+1-x
            if y not in left[j] or (i == j and x == y):
                continue
            left[i].remove(x)
            left[j].remove(y)
            total += branch(k+1)
            left[i].add(x)
            left[j].add(y)
        return total
    return branch(0)


def support_tests():
    for n, a in [(3, 1), (3, 2), (5, 1), (7, 1)]:
        graphs = graph_counts(n, a)
        hist = Counter()
        for G, size in graphs.items():
            hist[overlap(G, n, a)] += size
        expected = factorial(n)**a
        check(max(hist) == expected, 'maximal overlap')
        check(sum(hist.values()) == factorial(2*n*a)//(2**(n*a)*factorial(n*a)),
              'matching count')
        check(sum(k*v for k, v in hist.items()) ==
              expected**2 * factorial(2*a)**((n-1)//2) *
              (factorial(2*a)//(2**a*factorial(a))), 'two-sided double count')
        check(hist[expected] >= factorial(n)**a, 'attaining plane count')
        print('d', n+1, 'a', a, 'target', expected**2,
              'overlap by number of matchings', sorted(hist.items()),
              'minimum planes', expected)
    for n in range(3, 102, 2):
        L = 1
        for t in range((n+1)//2):
            check(L*L*factorial(n-2*t) <= factorial(n), 'star inequality')
            L *= n-1-2*t


def gauss(rows, p):
    # Return a basis for the simultaneous linear equations' kernel.
    n = len(rows[0])
    rows = [list(r) for r in rows]
    lead = []
    for j in range(n):
        t = len(lead)
        h = next((i for i in range(t, len(rows)) if rows[i][j] % p), None)
        if h is None:
            continue
        rows[t], rows[h] = rows[h], rows[t]
        k = pow(rows[t][j], -1, p)
        rows[t] = [x*k % p for x in rows[t]]
        for i, row in enumerate(rows):
            if i != t:
                rows[i] = [(x-row[j]*y) % p for x, y in zip(row, rows[t])]
        lead.append(j)
    kernel = []
    for j in range(n):
        if j in lead:
            continue
        v = [int(t == j) for t in range(n)]
        for i, k in enumerate(lead):
            v[k] = -rows[i][j] % p
        kernel.append(v)
    return kernel


def plane_matrix(P):
    return [[int(h == i)-r*int(h == j) for h in range(6)] for i, j, r in P]


def intersection(P, T, p):
    k = len(gauss(plane_matrix(P)+plane_matrix(T), p))
    return (1-(-3)**k)//4


def quadric(P, zeta, p):
    E, H = [1]*3+[0]*3, [0]*3+[1]*3
    T = gauss(plane_matrix(P)+[E, H], p)

    def f(x):
        return sum(x[i]*x[j]-zeta*zeta*x[i+3]*x[j+3]
                   for i in range(3) for j in range(i)) % p
    if len(T) == 1:
        return int(f(T[0]) == 0)
    check(len(T) == 2, 'linear cut')
    # On a line a nonzero quadratic contributes length two. If the
    # whole line lies in the quadric the excess line has degree -1.
    vanishes = not any(f(x) for x in T+[list(map(sum, zip(*T)))])
    return -1 if vanishes else 2


def quartic():
    for p in (17, 41, 73, 89):
        roots = [i for i in range(p) if pow(i, 4, p) == p-1]
        rho = roots[0]
        aligned = [tuple((j, 3+s[j], rho) for j in range(3))
                   for s in permutations(range(3))]
        count = Counter()
        for pairs in matchings(tuple(range(6))):
            for phases in product(roots, repeat=3):
                P = tuple((i, j, r) for (i, j), r in zip(pairs, phases))
                q = quadric(P, rho, p)
                total = sum(intersection(P, A, p) for A in aligned)
                check(q+total == 2, 'Chow pairing')
                count[q] += 1
        check(sum(count.values()) == 960, 'plane total')
        c2 = sum(intersection(P, T, p) for P in aligned for T in aligned)
        check(c2 == 18 and sum(quadric(P, rho, p) for P in aligned) == -6,
              'cycle self intersections')
        print('quartic prime', p, 'Q.P', sorted(count.items()),
              'Chow tests', sum(count.values()), 'six-plane square', c2)


def normal_bundle(n, a):
    d, m = n+1, n*a
    poly = [1]
    t = ([1, 1]+list(range(2, n)))*a
    for j in t:
        poly = [x+j*y for x, y in zip(poly+[0], [0]+poly)]
    delta = poly[m]
    self_int = delta*sum(poly[i]*(-d)**(m-1-i) for i in range(m))
    check(delta == factorial(n-1)**a, 'degree')
    check(d*self_int-delta**2 == -(-1)**m*factorial(n)**(2*a),
          'primitive norm')
    # Hook formula via actual rectangular diagram.
    specht = factorial(2*m)
    for i in range(2*a):
        for j in range(n):
            specht //= (i+j+1)
    check(specht > 0, 'representation dimension')
    if a <= 2 and n <= 7:
        print('degree', d, 'r', m-1, 'Z degree', delta, 'norm',
              Fraction(d*self_int-delta**2, d), 'Specht', specht)


def precision():
    for d, m, p in [(4, 3, 17), (4, 6, 41), (6, 5, 13), (8, 7, 17), (10, 9, 41)]:
        z = next(i for i in range(p) if pow(i, d, p) == p-1)
        for a in range(1, 7):
            modulus = p**(a+1)
            z = next(z+j*p**a for j in range(p) if pow(z+j*p**a, d, modulus) == modulus-1)
            pure = d*pow(z, d-1, modulus) % modulus
            mixed = d*(d-1)//2*pow(1+z, d, modulus) % modulus
            check(pure % p != 0 and mixed % p != 0, 'nonzero derivative')
            check((p**a*mixed) % p**a == 0 and (p**a*mixed) % modulus != 0,
                  'first obstruction')
        # Matrix of the chart derivative and perturbation in the m^2
        # pure/tangent coordinates followed by one mixed coordinate.
        cols = [[pure*int(i == j) for i in range(m*m)]+[0] for j in range(m*m)]
        cols.append([(1 if i//m == i % m else d)*pow(1+z, d, p)
                     for i in range(m*m)]+[mixed])
        check(not gauss(cols, p), 'full mixed minor')
        print('contact d', d, 'm', m, 'p', p, 'orders 1..6',
              'rank jumps', m*m, m*m+1)


if __name__ == '__main__':
    support_tests()
    quartic()
    for n in range(3, 20, 2):
        for a in range(1, 9):
            normal_bundle(n, a)
    precision()
