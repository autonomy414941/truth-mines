"""Second writer of the facet-path CNF, written from the specification alone.

It shares no code with encode_path.py and must produce the same file byte for byte.

Specification (d, n, k, path P_0 .. P_k of sorted d-sets):
  Variables: chi(B) for the (d+1)-subsets B of {0..n-1}, then fac(T) for the d-subsets T, then
  reach(j, T) for j = 0..k-1 and d-subsets T; subsets in lexicographic order, numbered from 1.
  The literal of an ordered tuple s of distinct points is sgn(s) * chi(sorted s), where sgn(s)
  is the sign of the permutation that sorts s.
  Clauses, in this order:
  1. for each (d-1)-subset S, for each 4-subset a<b<c<e of the other points, for t = +1, -1,
     for (s1, s2, s3) in {-1,+1}^3 in lexicographic order: the clause excluding
       chi(S,a,b) = s1, chi(S,c,e) = t*s1, chi(S,a,c) = s2, chi(S,b,e) = -t*s2,
       chi(S,a,e) = s3, chi(S,b,c) = t*s3,
     literals in the order listed (the three terms chi(Sab)chi(Sce), -chi(Sac)chi(Sbe),
     chi(Sae)chi(Sbc) all equal to t);
  2. for each d-subset T: (not y_1 or ... or not y_m or fac(T)) and (y_1 or ... or y_m or fac(T)),
     where y_i is the literal of (T, x_i) for the points x_1 < ... < x_m outside T;
  3. for each path facet P (in path order) with y_i as in 2: (y_i or not y_{i+1}) and
     (not y_i or y_{i+1}) for i = 1..m-1;
  4. (y_1) for P_0;
  5. (reach(0, P_0));
  6. for j = 0..k-2, for each d-subset T: (not reach(j,T) or reach(j+1,T)), then for each a in T
     ascending and each b outside T ascending, with T' = T - a + b:
     (not reach(j,T) or not fac(T') or reach(j+1,T'));
  7. (not reach(k-1, P_k)).
  With the optional argument ridges, then also, in this order (no new variables):
  8. for each d-subset T with y_i as in 2: (not fac(T) or y_i or not y_{i+1}) and then
     (not fac(T) or not y_i or y_{i+1}) for i = 1..m-1;
  9. for each d-subset P, for each a in P ascending:
     (not fac(P) or fac(P - a + w_1) or ... or fac(P - a + w_r)), where w_1 < ... < w_r are
     the points outside P;
  10. for each (d-1)-subset R, for each 3-subset w1 < w2 < w3 of the points outside R:
     (not fac(R + w1) or not fac(R + w2) or not fac(R + w3)).
  The header p cnf <nvar> <clauses> counts every clause written.

Usage: encode_path_second.py d n k "<path>" out.cnf [ridges]
"""
import math
import sys


def lex_subsets(n, size, start=0, prefix=()):
    if size == 0:
        yield prefix
        return
    for x in range(start, n - size + 1):
        yield from lex_subsets(n, size - 1, x + 1, prefix + (x,))


def lex_rank(subset, n):
    """0-based rank of a sorted subset among subsets of its size in lexicographic order."""
    size = len(subset)
    rank = 0
    prev = -1
    for i, x in enumerate(subset):
        for y in range(prev + 1, x):
            rank += math.comb(n - 1 - y, size - 1 - i)
        prev = x
    return rank


class Writer:
    def __init__(self, d, n, k):
        self.d, self.n, self.k = d, n, k
        self.n_chi = math.comb(n, d + 1)
        self.n_fac = math.comb(n, d)

    def chi(self, subset):
        return 1 + lex_rank(subset, self.n)

    def fac(self, T):
        return 1 + self.n_chi + lex_rank(T, self.n)

    def reach(self, j, T):
        return 1 + self.n_chi + self.n_fac * (1 + j) + lex_rank(T, self.n)

    def literal_extend(self, base, extra):
        """Literal of the tuple base + extra, base sorted, extra a tuple of points."""
        sign = 1
        for i, x in enumerate(extra):
            later = sum(1 for y in base if y > x) + sum(1 for y in extra[:i] if y > x)
            if later % 2:
                sign = -sign
        return sign * self.chi(tuple(sorted(base + extra)))

    def side(self, T):
        return [self.literal_extend(T, (x,)) for x in range(self.n) if x not in T]


def clauses(d, n, k, path):
    w = Writer(d, n, k)
    signs = (-1, 1)
    for S in lex_subsets(n, d - 1):
        others = [x for x in range(n) if x not in S]
        for quad in lex_subsets(len(others), 4):
            a, b, c, e = (others[i] for i in quad)
            names = [(a, b), (c, e), (a, c), (b, e), (a, e), (b, c)]
            lits = [w.literal_extend(S, p) for p in names]
            for t in (1, -1):
                for x in [(p, q, r, s, u, v) for p in signs for q in signs for r in signs
                          for s in signs for u in signs for v in signs]:
                    if x[0] * x[1] == t and -x[2] * x[3] == t and x[4] * x[5] == t:
                        yield [(-l if val == 1 else l) for l, val in zip(lits, x)]
    for T in lex_subsets(n, d):
        ys = w.side(T)
        yield [-y for y in ys] + [w.fac(T)]
        yield ys + [w.fac(T)]
    for P in path:
        ys = w.side(P)
        for i in range(len(ys) - 1):
            yield [ys[i], -ys[i + 1]]
            yield [-ys[i], ys[i + 1]]
    yield [w.side(path[0])[0]]
    yield [w.reach(0, path[0])]
    for j in range(k - 1):
        for T in lex_subsets(n, d):
            yield [-w.reach(j, T), w.reach(j + 1, T)]
            for a in T:
                for b in range(n):
                    if b in T:
                        continue
                    T2 = tuple(sorted([x for x in T if x != a] + [b]))
                    yield [-w.reach(j, T), -w.fac(T2), w.reach(j + 1, T2)]
    yield [-w.reach(k - 1, path[-1])]


def ridge_clauses(d, n, k):
    """Clauses 8-10: facets are supporting, and every ridge of a facet lies in exactly two."""
    w = Writer(d, n, k)
    for T in lex_subsets(n, d):
        ys = w.side(T)
        for i in range(len(ys) - 1):
            yield [-w.fac(T), ys[i], -ys[i + 1]]
            yield [-w.fac(T), -ys[i], ys[i + 1]]
    for P in lex_subsets(n, d):
        outside = [x for x in range(n) if x not in P]
        for a in P:
            rest = [x for x in P if x != a]
            yield [-w.fac(P)] + [w.fac(tuple(sorted(rest + [b]))) for b in outside]
    for R in lex_subsets(n, d - 1):
        outside = [x for x in range(n) if x not in R]
        for triple in lex_subsets(len(outside), 3):
            yield [-w.fac(tuple(sorted(R + (outside[i],)))) for i in triple]


def main():
    if len(sys.argv) not in (6, 7) or (len(sys.argv) == 7 and sys.argv[6] != "ridges"):
        sys.exit('usage: encode_path_second.py d n k "<path>" out.cnf [ridges]')
    d, n, k = map(int, sys.argv[1:4])
    path = [tuple(sorted(int(x) for x in F.split(","))) for F in sys.argv[4].split()]
    nvar = math.comb(n, d + 1) + math.comb(n, d) * (k + 1)
    body = [" ".join(map(str, c)) + " 0\n" for c in clauses(d, n, k, path)]
    if len(sys.argv) == 7:
        body += [" ".join(map(str, c)) + " 0\n" for c in ridge_clauses(d, n, k)]
    with open(sys.argv[5], "w") as f:
        f.write(f"p cnf {nvar} {len(body)}\n")
        f.writelines(body)


if __name__ == "__main__":
    main()
