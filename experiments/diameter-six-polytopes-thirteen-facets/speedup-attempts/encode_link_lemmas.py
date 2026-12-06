"""Prototype: the path CNF of encode_path.py plus link-diameter lemmas (timing and soundness tests).

For a face sigma of a simplicial d-polytope with s vertices, the facets containing sigma form the
link of sigma, the boundary of a simplicial (d - s)-polytope whose vertices are the points w with
sigma + {w} in some facet. Two facets T1, T2 with T1 & T2 = sigma lie in that link, and a path in the
link is a path in the polytope, so dist(T1, T2) <= Delta(d - s, number of link vertices). The link
holds every point of (T1 | T2) - sigma, 2(d - s) of them, so the count is 2(d - s) + e where e is the
number of link vertices outside T1 | T2.

Added clauses (all satisfied by the assignment that a real polytope with the path as a geodesic
gives: fac = the facets, reach(j, T) = [dist(P_0, T) <= j], lv(sigma, w) = [sigma + {w} is a face]):
  exact facets   fac(T) -> every point off T on one side;
  lv             fac(U) -> lv(sigma, w) for U containing sigma + {w}, for the (sigma, w) used below;
  from P_0       fac(T), at most e of W = V - (P_0 | T) in link(P_0 & T)  ->  reach(b, T);
  to P_k         reach(k - 1 - b, T), fac(T), at most e of W' = V - (T | P_k) in link(T & P_k)  -> false;
with b = DELTA[d - s][2(d - s) + e] a published upper bound. "At most e of W" is written as one
clause per subset A of W with |A| = |W| - e: some w in A is a link vertex, or the conclusion holds.

Usage: encode_link_lemmas.py d n k "<path>" out.cnf
"""
import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import encode_path

# DELTA[d][n]: proved upper bounds for the maximum diameter of a d-polytope with n facets.
DELTA = {
    1: {2: 1},
    2: {v: v // 2 for v in range(3, 30)},
    3: {v: 2 * v // 3 - 1 for v in range(4, 30)},
    4: {8: 4, 9: 5, 10: 5, 11: 6, 12: 7},
    5: {10: 5, 11: 6, 12: 7},
    6: {12: 6},
}


def build(d, n, k, path):
    nvar, clauses = encode_path.build(d, n, k, path)
    r = d + 1
    chi = {}
    for i, B in enumerate(itertools.combinations(range(n), r)):
        chi[B] = i + 1
    n_chi = len(chi)
    dsets = list(itertools.combinations(range(n), d))
    index = {T: i for i, T in enumerate(dsets)}
    n_fac = len(dsets)

    def fac(T):
        return n_chi + index[T] + 1

    def reach(j, T):
        return n_chi + n_fac * (1 + j) + index[T] + 1

    def lit(seq):
        return encode_path.parity(seq) * chi[tuple(sorted(seq))]

    out = []
    for T in dsets:
        ls = [lit(T + (x,)) for x in range(n) if x not in T]
        for a, b in zip(ls, ls[1:]):
            out.append([-fac(T), a, -b])
            out.append([-fac(T), -a, b])
    lv = {}

    def lvar(sigma, w):
        nonlocal nvar
        key = (sigma, w)
        if key not in lv:
            nvar += 1
            lv[key] = nvar
        return lv[key]

    first, last = set(path[0]), set(path[-1])
    everything = set(range(n))
    for end, at_start in ((first, True), (last, False)):
        for T in dsets:
            Ts = set(T)
            sigma = tuple(sorted(Ts & end))
            s = len(sigma)
            if s == 0 or s == d:
                continue
            dim = d - s
            W = sorted(everything - Ts - end)
            for e in range(len(W) + 1):
                b = DELTA.get(dim, {}).get(2 * dim + e)
                if b is None:
                    continue
                for A in itertools.combinations(W, len(W) - e):
                    links = [lvar(sigma, w) for w in A]
                    if at_start:
                        if b <= k - 1:
                            out.append([-fac(T)] + links + [reach(b, T)])
                    else:
                        j = k - 1 - b
                        if j >= 0:
                            out.append([-reach(j, T), -fac(T)] + links)
    for (sigma, w), v in lv.items():
        need = set(sigma) | {w}
        for U in dsets:
            if need <= set(U):
                out.append([-fac(U), v])
    return nvar, clauses + out, lv


def main():
    d, n, k = map(int, sys.argv[1:4])
    path = encode_path.parse_path(sys.argv[4])
    nvar, clauses, _ = build(d, n, k, path)
    with open(sys.argv[5], "w") as f:
        f.write(f"p cnf {nvar} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


if __name__ == "__main__":
    main()
