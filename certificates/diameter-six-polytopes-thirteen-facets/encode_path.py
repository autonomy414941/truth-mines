"""CNF for: a uniform chirotope of rank d+1 on the points 0..n-1 in which the given facet path
P_0 .. P_k consists of facets and the facet distance from P_0 to P_k is at least k (so the path
is a shortest path).

Variables, in this order:
  chi(B)      for each (d+1)-subset B (sorted): true iff chi(B) = +;
  fac(T)      for each d-subset T: forced true when every chi(T, x), x not in T, has one sign;
  reach(j, T) for j = 0..k-1: forced true when T is a facet within distance j of P_0.

With the argument "ridges", clauses that hold in every simplicial polytope are added:
  fac(T) -> every point outside T on the same side of T, so fac(T) means exactly "T is a facet";
  fac(P) -> for each a in P, some fac(P - a + w) with w outside P (a ridge lies in a second facet);
  no three of fac(R + w1), fac(R + w2), fac(R + w3) for a (d-1)-set R (nor in a third).

Usage: encode_path.py d n k "<path>" out.cnf [ridges]
<path> is a line of enumerate_paths.py output: k+1 facets as comma lists separated by spaces.
"""
import itertools
import sys


def parity(seq):
    inv = 0
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                inv += 1
    return -1 if inv % 2 else 1


def build(d, n, k, path, ridges=False):
    r = d + 1
    nvar = 0
    chi = {}
    for B in itertools.combinations(range(n), r):
        nvar += 1
        chi[B] = nvar

    def lit(seq):
        return parity(seq) * chi[tuple(sorted(seq))]

    clauses = []
    for sigma in itertools.combinations(range(n), r - 2):
        rest = [x for x in range(n) if x not in sigma]
        for a, b, c, e in itertools.combinations(rest, 4):
            pairs = [(lit(sigma + (a, b)), lit(sigma + (c, e)), 1),
                     (lit(sigma + (a, c)), lit(sigma + (b, e)), -1),
                     (lit(sigma + (a, e)), lit(sigma + (b, c)), 1)]
            for t in (1, -1):
                for bits in itertools.product((0, 1), repeat=3):
                    clause = []
                    for (u, v, s), bit in zip(pairs, bits):
                        uval = 1 if bit else -1
                        vval = uval * t * s
                        clause.append(-u if uval == 1 else u)
                        clause.append(-v if vval == 1 else v)
                    clauses.append(clause)
    dsets = list(itertools.combinations(range(n), d))
    fac = {}
    for T in dsets:
        nvar += 1
        fac[T] = nvar

    def side_lits(T):
        return [lit(T + (x,)) for x in range(n) if x not in T]

    for T in dsets:
        ls = side_lits(T)
        clauses.append([-l for l in ls] + [fac[T]])
        clauses.append(list(ls) + [fac[T]])
    for F in path:
        ls = side_lits(F)
        for i in range(len(ls) - 1):
            clauses.append([ls[i], -ls[i + 1]])
            clauses.append([-ls[i], ls[i + 1]])
    # orientation: the first facet has every other point on the positive side
    clauses.append([side_lits(path[0])[0]])
    reach = {}
    for j in range(k):
        for T in dsets:
            nvar += 1
            reach[j, T] = nvar
    clauses.append([reach[0, path[0]]])
    for j in range(k - 1):
        for T in dsets:
            clauses.append([-reach[j, T], reach[j + 1, T]])
            Ts = set(T)
            for a in T:
                for b in range(n):
                    if b in Ts:
                        continue
                    T2 = tuple(sorted((Ts - {a}) | {b}))
                    clauses.append([-reach[j, T], -fac[T2], reach[j + 1, T2]])
    clauses.append([-reach[k - 1, path[-1]]])
    if ridges:
        for T in dsets:
            ls = side_lits(T)
            for i in range(len(ls) - 1):
                clauses.append([-fac[T], ls[i], -ls[i + 1]])
                clauses.append([-fac[T], -ls[i], ls[i + 1]])
        for P in dsets:
            outside = [w for w in range(n) if w not in P]
            for a in P:
                R = [x for x in P if x != a]
                clauses.append([-fac[P]] + [fac[tuple(sorted(R + [w]))] for w in outside])
        for R in itertools.combinations(range(n), d - 1):
            outside = [w for w in range(n) if w not in R]
            for trio in itertools.combinations(outside, 3):
                clauses.append([-fac[tuple(sorted(R + (w,)))] for w in trio])
    return nvar, clauses


def parse_path(text):
    return [tuple(sorted(int(x) for x in F.split(","))) for F in text.split()]


def main():
    d, n, k = map(int, sys.argv[1:4])
    path = parse_path(sys.argv[4])
    if len(path) != k + 1:
        raise SystemExit("path length does not match k")
    extra = sys.argv[6:]
    if extra not in ([], ["ridges"]):
        raise SystemExit("the only optional argument is: ridges")
    nvar, clauses = build(d, n, k, path, ridges=extra == ["ridges"])
    with open(sys.argv[5], "w") as f:
        f.write(f"p cnf {nvar} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


if __name__ == "__main__":
    main()
