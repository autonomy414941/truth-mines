"""om_cnf.py R N OUT.cnf [--simplex] [--order] [--old-symmetry] [--canonical-test] [--boundary=B] [--lemma]

Writes a CNF that is satisfiable exactly when some uniform oriented matroid of rank R on N
elements has no complete cell (with --simplex: some such matroid that has a simplicial tope).

Variables
  chi[B]    the sign of the basis B (an R-subset)
  u[S, p]   the circuit on the (R+1)-subset S is p or -p (p: a sign pattern on S, first sign +)
  w[Z, q]   the cocircuit that vanishes on the (R-1)-subset Z is q or -q on the other elements
  t[X]      the sign vector X (taken up to a global sign) is a tope
Clauses
  three-term Grassmann-Pluecker relations on chi
  u and w agree with chi:  circuit(s_i) = (-1)^i chi(S - s_i),
                           cocircuit(e) = (-1)^(number of z in Z above e) chi(Z + e)
  every S has a pattern, every Z has a pattern
  u[S, p] -> not t[X]  and  w[Z, q] -> t[X]   for the X that extend the pattern
  not t[X] -> some u[S, X|S];   t[X] -> some w[Z, X|rest]
  no complete cell: for every X, X or one of its N neighbours is not a tope
  --canonical-test (N = 2R-1, with --simplex, instead of "no complete cell"): the R-1 elements
             outside the simplex meet in a vertex q; neither of the two cells at q that lie on the
             simplex's side of those elements is complete. Unsatisfiable means: one of them is.
  --boundary=b (with --simplex) the cell that meets the simplex only in the vertex where the
             simplex's elements other than b meet is bounded by all elements except b. A
             mutation at the simplex then makes that cell complete. If a matroid with a complete
             cell can be changed by one mutation into one without, the latter has such a
             simplex and such a b.
  --lemma   (N = 2R, with --simplex) adds that statement for the matroid with one element h
             outside the simplex deleted, for every such h
  --simplex: the all-plus vector is a tope whose neighbours across 0..R-1 are topes and whose
             other neighbours are not (a simplex bounded by the first R elements)
  --order   (with --simplex) the numbering of the elements is fixed further. In a realization the
             simplex is the positive orthant: the rows are the identity and a positive matrix A.
             The first R elements are numbered by increasing A[1][b] / A[0][b], and the elements
             from R+2 on by increasing A[h][1] / A[h][0]. This fixes the signs of the bases
             {0..R-1}, {0..R-1} - b + h, {0..R-1} - {b, b'} + {R, R+1} and
             {2..R-1} + {h, h'} with h, h' >= R+2. The program reads these signs off random
             matrices of this form and stops if two matrices disagree. In an oriented matroid
             without a realization the same numbering exists: the two orders are those of the
             rank 2 minors on these elements.
  --old-symmetry: chi[{0..R-3, i, j}] is + for all i < j (the first R-2 elements contracted
             give points on a line, numbered in their order; not to be combined with --simplex)
"""
import itertools
import sys


def det(m):
    m = [row[:] for row in m]
    n, sign, prev = len(m), 1, 1
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            m[p], m[c] = m[c], m[p]
            sign = -sign
        for i in range(c + 1, n):
            for j in range(c + 1, n):
                m[i][j] = (m[i][j] * m[c][c] - m[i][c] * m[c][j]) // prev
        prev = m[c][c]
    return sign * m[n - 1][n - 1]


def ordered_signs(r, n):
    """The signs of the bases fixed by --order, read off random matrices in the normal form."""
    import random
    from fractions import Fraction
    rng = random.Random(1)
    first = tuple(range(r))
    wanted = [first]
    wanted += [tuple(sorted(set(first) - {b} | {h})) for b in range(r) for h in range(r, n)]
    wanted += [tuple(sorted(set(first) - {b, c} | {r, r + 1})) for b, c in itertools.combinations(range(r), 2)]
    wanted += [tuple(sorted(set(first) - {0, 1} | {h, k})) for h, k in itertools.combinations(range(r + 2, n), 2)]
    found = {}
    for _ in range(100):
        a = [[rng.randint(1, 10 ** 6) for _ in range(r)] for _ in range(n - r)]
        cols = sorted(range(r), key=lambda b: Fraction(a[1][b], a[0][b]))
        a = [[row[b] for b in cols] for row in a]
        a = a[:2] + sorted(a[2:], key=lambda row: Fraction(row[1], row[0]))
        rows = [[int(i == j) for j in range(r)] for i in range(r)] + a
        for b in wanted:
            d = det([rows[e] for e in b])
            assert d != 0
            assert found.setdefault(b, d > 0) == (d > 0), b
    return {b: (1 if positive else -1) for b, positive in found.items()}


def main():
    r, n, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    simplex = "--simplex" in sys.argv
    old = "--old-symmetry" in sys.argv
    full = (1 << n) - 1
    count = [0]
    clauses = []
    add = clauses.append

    def new():
        count[0] += 1
        return count[0]

    chi = {b: new() for b in itertools.combinations(range(n), r)}
    tvar = {}

    def t(x):
        if not x & 1:
            x ^= full
        if x not in tvar:
            tvar[x] = new()
        return tvar[x]

    for x in range(1, 1 << n, 2):
        t(x)

    def basis(*parts):
        return tuple(sorted(itertools.chain(*parts)))

    # Grassmann-Pluecker: the three products do not all have the same sign
    for a in itertools.combinations(range(n), r - 2):
        rest = [e for e in range(n) if e not in a]
        for p, q, s, v in itertools.combinations(rest, 4):
            pairs = [(chi[basis(a, (p, q))], chi[basis(a, (s, v))], 0),
                     (chi[basis(a, (p, s))], chi[basis(a, (q, v))], 1),
                     (chi[basis(a, (p, v))], chi[basis(a, (q, s))], 0)]
            # product i is positive when x_i xor y_i xor flip_i is false
            for target in (0, 1):
                for bits in itertools.product((0, 1), repeat=3):
                    # forbid: every product has parity `target`; choose the first sign of each pair freely
                    clause = []
                    for (x, y, flip), bx in zip(pairs, bits):
                        by = bx ^ flip ^ target
                        clause += [-x if bx else x, -y if by else y]
                    add(clause)

    def pattern_vars(members, signs_of, extend_positive):
        # members: the support, in increasing order; signs_of(i): (chi variable, flip) of the i-th sign
        k = len(members)
        others = [e for e in range(n) if e not in members]
        fills = [sum(((f >> i) & 1) << others[i] for i in range(len(others))) for f in range(1 << len(others))]
        table = {}
        x0, f0 = signs_of(0)
        for bits in range(1 << (k - 1)):
            v = new()
            pat = 1 << members[0]
            for i in range(1, k):
                plus = (bits >> (i - 1)) & 1
                if plus:
                    pat |= 1 << members[i]
                xi, fi = signs_of(i)
                # sign_i * sign_0 is + exactly when plus: (xi xor fi) == (x0 xor f0) iff plus
                same = plus ^ fi ^ f0 ^ 1  # 1: xi and x0 differ
                if same:
                    add([-v, xi, x0])
                    add([-v, -xi, -x0])
                else:
                    add([-v, xi, -x0])
                    add([-v, -xi, x0])
            for f in fills:
                add([-v, t(pat | f)] if extend_positive else [-v, -t(pat | f)])
            table[pat] = v
        add(list(table.values()))
        return table

    mask_bits = lambda s: sum(1 << e for e in s)
    circ = {}
    for s in itertools.combinations(range(n), r + 1):
        circ[s] = pattern_vars(s, lambda i, s=s: (chi[s[:i] + s[i + 1:]], i & 1), False)
    cocirc = {}
    for z in itertools.combinations(range(n), r - 1):
        sup = tuple(e for e in range(n) if e not in z)
        cocirc[sup] = pattern_vars(sup, lambda i, z=z, sup=sup: (chi[basis(z, (sup[i],))], sum(1 for y in z if y > sup[i]) & 1), True)

    def restrict(x, s):
        m = mask_bits(s)
        p = x & m
        if not p >> s[0] & 1:
            p ^= m
        return p

    canonical = "--canonical-test" in sys.argv
    for x in range(1, 1 << n, 2):
        add([t(x)] + [tab[restrict(x, s)] for s, tab in circ.items()])
        add([-t(x)] + [tab[restrict(x, s)] for s, tab in cocirc.items()])
        if not canonical:
            add([-t(x)] + [-t(x ^ (1 << e)) for e in range(n)])
    first = tuple(range(r))
    high = sum(1 << e for e in range(r, n))
    if canonical:
        # N = 2R-1: the other R-1 elements meet in a vertex; neither cell at that vertex that lies
        # on the simplex's side of them is complete
        assert simplex and n == 2 * r - 1
        for pat, v in cocirc[first].items():
            for x in (pat | high, (pat ^ mask_bits(first)) | high):
                add([-v, -t(x)] + [-t(x ^ (1 << e)) for e in range(n)])
    for arg in sys.argv:
        if arg.startswith("--boundary="):
            # the cell opposite the simplex at the vertex where the elements other than b meet
            # is bounded by every element except b
            b = int(arg.split("=")[1])
            assert simplex and 0 <= b < r
            z = full ^ mask_bits(first) ^ (1 << b)
            add([t(z)])
            for e in range(n):
                add([t(z ^ (1 << e))] if e != b else [-t(z ^ (1 << e))])
    if "--lemma" in sys.argv:
        # N = 2R: after deleting an element h outside the simplex, one of the two cells of the
        # canonical test is complete (proved by the --canonical-test formula on 2R-1 elements)
        assert simplex and n == 2 * r
        for h in range(r, n):
            sup = first + (h,)
            for pat, v in cocirc[sup].items():
                picks = []
                for q in (pat & mask_bits(first), (pat & mask_bits(first)) ^ mask_bits(first)):
                    c = new()
                    picks.append(c)
                    x = q | (high & ~(1 << h))
                    for y in [x] + [x ^ (1 << e) for e in range(n) if e != h]:
                        add([-c, t(y), t(y | 1 << h)])
                add([-v] + picks)
    if simplex:
        add([t(full)])
        for e in range(n):
            add([t(full ^ (1 << e))] if e < r else [-t(full ^ (1 << e))])
    if "--order" in sys.argv:
        assert simplex and n - r >= 2
        for b, sign in ordered_signs(r, n).items():
            add([chi[b] if sign > 0 else -chi[b]])
    if old:
        for i, j in itertools.combinations(range(r - 2, n), 2):
            add([chi[tuple(range(r - 2)) + (i, j)]])
    with open(out, "w") as h:
        h.write("p cnf %d %d\n" % (count[0], len(clauses)))
        for c in clauses:
            h.write(" ".join(map(str, c)) + " 0\n")
    print("rank %d elements %d: variables %d clauses %d" % (r, n, count[0], len(clauses)))


main()
