"""Test the tagged output of trees.c and core_leaves.c exactly with PARI.

Reads lines "<tag> <coefficients> | <graph>", where the graph is a parent
array (trees.c) or a core in graph6 with its leaf counts (core_leaves.c).
A line tagged NOT_SUNLIKE is a graph that is not sunlike although its
polynomial is x^a (x+2)^b (x^2+3x+1)^c, which has only real roots: a
counterexample to Oboudi's conjecture. A line tagged OTHER carries a
polynomial of another form; if it has only real roots, the graph on the
line is a counterexample. Exits non-zero if any counterexample is found.

    python3 real_roots_tagged.py trees-18.txt core-r6-M3.txt
"""
import sys

import cypari2

pari = cypari2.Pari()


def real_rooted(coeffs):
    f = pari.Pol(list(reversed(coeffs)))
    squarefree = f / pari.gcd(f, f.deriv())
    return int(pari.polsturm(f)) == int(squarefree.poldegree())


def main():
    counterexamples = 0
    for path in sys.argv[1:]:
        tested = 0
        with open(path) as fh:
            for line in fh:
                head, graph = line.split(" | ")
                tag, *coeffs = head.split()
                coeffs = [int(c) for c in coeffs]
                if tag == "NOT_SUNLIKE" or (tag == "OTHER" and real_rooted(coeffs)):
                    counterexamples += 1
                    print("COUNTEREXAMPLE", path, tag, coeffs, "graph", graph.strip())
                tested += tag == "OTHER"
        print(f"{path}: other distinct polynomials tested {tested}", flush=True)
    print("counterexamples", counterexamples)
    if counterexamples:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
