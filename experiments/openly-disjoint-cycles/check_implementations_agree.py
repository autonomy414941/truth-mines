"""Compare two implementations of the digraphs D(b, l).

`two_sided_digraphs.py` and `independent_check.py` were written separately; the second one was
written by another model from `statement.md` alone. Both number the vertices by stage, side,
then heads, chain and joints, so their arc lists can be compared directly.

For every admissible (b, l) with degree at most --max-degree the script checks that both
implementations produce the same number of vertices and the same multiset of arcs. For the
digraphs with at most --exact-up-to vertices it also checks that the two maximum-flow programs
compute the same number c(D). The exit code is 1 when a comparison fails.

Usage: check_implementations_agree.py [--max-degree N] [--exact-up-to N]
"""
import argparse
import sys
from collections import Counter

import independent_check as other
import openly_disjoint_cycles as odc
import two_sided_digraphs as family


def compare(b, l, exact_up_to):
    """The differences between the two implementations for D(b, l); empty when they agree."""
    par = family.parameters(b, l)
    order = family.vertices(par)
    number = {v: n for n, v in enumerate(order)}
    mine = Counter((number[u], number[w]) for u, w in family.arcs(par))
    count, arc_list = other.build_digraph(b, l, par.k, par.p)
    theirs = Counter(arc_list)
    problems = []
    if count != len(order):
        problems.append(f"{len(order)} and {count} vertices")
    if mine != theirs:
        problems.append(f"{sum(((mine - theirs) + (theirs - mine)).values())} arcs differ")
    if not problems and par.vertices <= exact_up_to:
        first = odc.largest_count(family.digraph(par))
        second = other.cycle_count(count, arc_list)
        if first != second:
            problems.append(f"c(D) is {first} and {second}")
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--max-degree", type=int, default=40)
    parser.add_argument("--exact-up-to", type=int, default=160)
    args = parser.parse_args()
    failed = False
    pairs = family.admissible(args.max_degree)
    for b, l in pairs:
        for problem in compare(b, l, args.exact_up_to):
            print(f"FAILED b={b} l={l}: {problem}")
            failed = True
    if failed:
        sys.exit(1)
    print(f"{len(pairs)} digraphs compared, the implementations agree")


if __name__ == "__main__":
    main()
