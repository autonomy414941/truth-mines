"""CNF whose models are the uniform acyclic rank-4 chirotopes admitted by a polyhedral immersion of a triangulated
surface (Python standard library only).

Usage: immersion_cnf.py LIST INDEX OUT.cnf
LIST is one of Lutz's files (manifold_lex_d2_..._#k=[[1,2,3],...]); INDEX picks the k-th entry.

A vertex map psi: V -> R^3 in general position (no four points on a plane) gives the chirotope
chi(a, b, c, d) = sign det[1 psi(a); 1 psi(b); 1 psi(c); 1 psi(d)]. The simplex-wise linear map is an immersion
(locally injective) exactly when, for every vertex v, any two triangles vab and vcd of its star with {a, b} and
{c, d} disjoint meet only in v; in general position this fails exactly when the segment ab crosses the triangle
vcd or the segment cd crosses vab, and a crossing is decided by five chirotope signs. An immersion can be perturbed
into general position, so if this CNF is unsatisfiable the triangulation has no polyhedral immersion in R^3.
Variables: one per sorted 4-subset (true means +). Clauses: the three-term Grassmann-Pluecker relations, which make
an alternating uniform sign map a chirotope; acyclicity (no circuit with all signs equal), which every point
configuration has; and the forbidden crossings.
"""
import itertools
import re
import sys


def parse(text, index):
    entries = re.findall(r"manifold_lex_\S+_#(\d+)=(\[[\[\]0-9,\s]*\])", text)
    for k, body in entries:
        if int(k) == index:
            return [tuple(int(x) - 1 for x in t) for t in re.findall(r"\[(\d+),(\d+),(\d+)\]", body)]
    raise SystemExit(f"entry {index} not found")


class Signs:
    def __init__(self, n):
        self.n = n
        self.var = {T: i + 1 for i, T in enumerate(itertools.combinations(range(n), 4))}

    def lit(self, t):
        """Literal that is true when chi(t) = +, for a tuple t of four distinct elements in any order."""
        order = sorted(range(4), key=lambda i: t[i])
        parity = 1
        for i, j in itertools.combinations(range(4), 2):
            if order[i] > order[j]:
                parity = -parity
        v = self.var[tuple(sorted(t))]
        return v if parity > 0 else -v


def forbid(clauses, lits, values):
    """Clause excluding the assignment lits[i] = values[i] (values are +1 / -1 for true / false)."""
    clauses.append([-l if s > 0 else l for l, s in zip(lits, values)])


def cnf(triangles):
    n = 1 + max(max(t) for t in triangles)
    S = Signs(n)
    clauses = []
    # three-term Grassmann-Pluecker: the three products are never all equal
    for e, f in itertools.combinations(range(n), 2):
        for a, b, c, d in itertools.combinations([x for x in range(n) if x not in (e, f)], 4):
            pairs = [((e, f, a, b), (e, f, c, d), 1), ((e, f, a, c), (e, f, b, d), -1), ((e, f, a, d), (e, f, b, c), 1)]
            lits = [S.lit(t) for p in pairs for t in p[:2]]
            for vals in itertools.product((1, -1), repeat=6):
                prods = [vals[2 * i] * vals[2 * i + 1] * pairs[i][2] for i in range(3)]
                if len(set(prods)) == 1:
                    forbid(clauses, lits, vals)
    # acyclic: the circuit of five points never has all signs equal
    for X in itertools.combinations(range(n), 5):
        lits = [S.lit(X[:i] + X[i + 1:]) for i in range(5)]
        for common in (1, -1):
            forbid(clauses, lits, [common * (-1) ** i for i in range(5)])
    # immersion: in the star of v, the segment ab never crosses the triangle vcd when {a,b}, {c,d} are disjoint
    tri = [tuple(t) for t in triangles]
    for v in range(n):
        star = [tuple(x for x in t if x != v) for t in tri if v in t]
        for (a, b), (c, d) in itertools.permutations(star, 2):
            if {a, b} & {c, d}:
                continue
            p, q, x, y, z = a, b, v, c, d
            lits = [S.lit((p, x, y, z)), S.lit((q, x, y, z)), S.lit((p, q, x, y)), S.lit((p, q, y, z)),
                    S.lit((p, q, z, x))]
            for side in (1, -1):
                for common in (1, -1):
                    forbid(clauses, lits, [side, -side, common, common, common])
    return len(S.var), clauses


def main():
    triangles = parse(open(sys.argv[1]).read(), int(sys.argv[2]))
    nvars, clauses = cnf(triangles)
    with open(sys.argv[3], "w") as out:
        out.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            out.write(" ".join(map(str, c)) + " 0\n")


if __name__ == "__main__":
    main()
