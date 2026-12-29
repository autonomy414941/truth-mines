"""Finite checks for the two node resolutions and their restriction maps.

All numerical Chow ranks below use the independence hypotheses in Section 4.
These calculations do not test rational equivalence or the Hodge conjecture.
"""

from fractions import Fraction
from itertools import product


def check(b, tag):
    if not b:
        raise ArithmeticError(tag)


def charts(q):
    # Entries t, b, a, z of the matrix in row-major order.
    line = [(1, u) for u in range(q)] + [(0, 1)]
    nodes = {m for m in product(range(q), repeat=4)
             if (m[0]*m[3]-m[1]*m[2]) % q == 0}
    zero = (0,)*4
    check(len(nodes) == 1+(q-1)*(q+1)**2, q)
    columns = set()
    rows = set()
    for m in nodes:
        t, b, a, z = m
        for x, y in line:
            if (t*y-a*x) % q == (b*y-z*x) % q == 0:
                columns.add((m, (x, y)))
            if (t*y-b*x) % q == (a*y-z*x) % q == 0:
                rows.add((m, (x, y)))

    # Two affine charts of R+ over the node, and their transposes for R-.
    pairs = set()
    for t, b, u in product(range(q), repeat=3):
        pairs.add(((t, b, t*u % q, b*u % q), (1, u)))
    for a, w, v in product(range(q), repeat=3):
        d = (1, pow(v, -1, q)) if v else (0, 1)
        pairs.add(((a*v % q, v*w % q, a, w), d))
    check(pairs == columns, (q, "column"))
    transpose = {((t, a, b, z), d) for (t, b, a, z), d in pairs}
    check(transpose == rows, (q, "row"))
    check(sum(m == zero for m, _ in pairs) == q+1, q)
    check(len(pairs) == q*q*(q+1), q)

    # Exceptional directions at D after blowing up the extra base coordinate.
    # In the g chart all node points occur. At g=0 use the projective quadric.
    quadric = set()
    for col, row in product(line, repeat=2):
        m = tuple(x*y % q for x in col for y in row)
        check((m, col) in pairs and (m, row) in rows, (q, m))
        check(m[next(k for k, x in enumerate(m) if x)] == 1, m)
        quadric.add(m)
    check(len(quadric) == (q+1)**2, (q, "Segre"))
    exceptional_y = len(nodes)+len(quadric)
    exceptional_r = (1+q)*(1+q+q*q)  # P^2 bundle on the old P^1
    check(exceptional_y-1+(q+1) == exceptional_r, q)
    return len(nodes)


def rank(columns):
    basis = {}
    for col in columns:
        v = list(map(Fraction, col))
        for i in sorted(basis):
            if v[i]:
                v = [a-v[i]*b for a, b in zip(v, basis[i])]
        i = next((k for k, a in enumerate(v) if a), None)
        if i is not None:
            basis[i] = [a/v[i] for a in v]
    return len(basis)


def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def dimensions(p, m):
    d = min(3, p)
    a = multiply([1]+[1+m]*(d-1)+[1], [1]*(p-d+1))
    w = multiply(a, [1, 2, 1])
    r = [w[0]] + [w[i+1]+2*v for i, v in enumerate(a)] + [w[-1]]
    check(r == r[::-1] and r == multiply(a, [1, 4, 1]), (p, m))
    check(a[p-1] == 1+m+int(p > 3), (p, m, a))

    # On the overlap, v=1/u, a=u*t. The local generators of the
    # exceptional ideal transform by u. For O(E) take the dual, and
    # for the second exceptional divisor use its one transverse point.
    degrees = (-1, 1)
    restriction = [1]+[(-1)**(d-2)]*m
    columns = []
    for degree in degrees:
        for j, x in enumerate(restriction):
            columns.append(tuple(degree*x*int(i == j) for i in range(m+1)))
        if p > 3:
            columns.append((0,)*(m+1))  # no top projective power
    check(len(columns)+w[p] == r[p], (p, m, r))
    check(all(x == -y for c, e in zip(columns, columns[a[p-1]:])
              for x, y in zip(c, e)), (p, m))
    ordinary_degrees = [(d+1)*x[0]+sum(x[1:]) for x in columns]
    check(ordinary_degrees[0] == -(d+1), p)
    check(ordinary_degrees[1] == (-1 if p == 2 else 1), p)
    # Project to degree zero by subtracting a multiple of the first class.
    projected = [tuple(ordinary_degrees[0]*x-b*y for x, y in zip(c, columns[0]))
                 for b, c in zip(ordinary_degrees, columns)]
    check(rank(projected) == m, (p, m, "degree zero"))
    target = r[p]-rank((x,) for x in ordinary_degrees)
    compatible = r[p]-rank(columns)
    check(target-compatible == m, (p, m, target, compatible))
    # Extra blowup of a line in a fourfold adds t(1+t)^2.
    if p == 2:
        check(multiply([0, 1, 1], [1, 1])[2] == 2, p)


if __name__ == "__main__":
    count = sum(charts(q) for q in (2, 3, 5, 7, 11, 13))
    cases = list(product(range(2, 27), range(1, 16)))
    for args in cases:
        dimensions(*args)
    print(f"{count} node points, {len(cases)} restriction matrices passed")
