"""Check the digraphs D(b, l): simple, r-regular, and a small separator for every vertex.

For every admissible (b, l) with degree at most --max-degree the script checks that

  * the arc list has no loop and no repeated arc, and every vertex has in- and out-degree r;
  * for every vertex v the set separator(v) avoids v, has at most max(r - l + 2b, 2b*ceil(l/2b))
    vertices, and meets every cycle through v.

For digraphs with at most --exact-up-to vertices it also computes c(D) by maximum flow.
The exit code is 1 when a check fails.

Usage: verify_two_sided_digraphs.py [--max-degree N] [--exact-up-to N]
"""
import argparse
import sys

import openly_disjoint_cycles as odc
import two_sided_digraphs as family


def check(b, l, exact_up_to):
    par = family.parameters(b, l)
    order = family.vertices(par)
    arc_list = family.arcs(par)
    problems = odc.degree_defects(order, arc_list, par.r)
    if len(order) != par.vertices:
        problems.append(f"{len(order)} vertices, expected {par.vertices}")
    out = family.digraph(par)
    largest_separator = 0
    for v in order:
        separator = family.separator(par, v)
        largest_separator = max(largest_separator, len(separator))
        if len(separator) > par.bound:
            problems.append(f"separator of {v} has {len(separator)} vertices")
        if not odc.meets_every_cycle(out, v, separator):
            problems.append(f"separator of {v} misses a cycle through it")
    exact = odc.largest_count(out) if par.vertices <= exact_up_to else None
    if exact is not None and exact > par.bound:
        problems.append(f"maximum flow finds {exact} openly disjoint cycles")
    return par, largest_separator, exact, problems


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--max-degree", type=int, default=30)
    parser.add_argument("--exact-up-to", type=int, default=200)
    args = parser.parse_args()
    failed = False
    print("b\tl\tr\tvertices\tbound\tlargest_separator\texact_c\tbound_over_r")
    for b, l in family.admissible(args.max_degree):
        par, largest_separator, exact, problems = check(b, l, args.exact_up_to)
        shown = "-" if exact is None else str(exact)
        print(f"{b}\t{l}\t{par.r}\t{par.vertices}\t{par.bound}\t{largest_separator}\t{shown}"
              f"\t{par.bound / par.r:.4f}")
        for problem in problems[:5]:
            print(f"FAILED b={b} l={l}: {problem}")
        failed = failed or bool(problems)
    if failed:
        sys.exit(1)
    print("all checks passed")


if __name__ == "__main__":
    main()
