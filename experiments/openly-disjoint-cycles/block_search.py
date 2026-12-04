"""Write a SAT instance that asks for a block with fewer than r openly disjoint cycles.

A block for (m, r, beta) is a digraph on m inner vertices and beta joints. Its arcs go from
inner vertices to inner vertices and to joints. Every inner vertex has out-degree r and
in-degree at most r, and every joint has in-degree r. An inner vertex with in-degree below r is
deficient. The test digraph is the block together with an arc from every joint to every
deficient vertex. The instance is satisfiable exactly when some block has, for every inner
vertex v, a set of at most r - 1 other vertices that meets every cycle through v in the test
digraph.

Options:

    --sym       the block has an automorphism that maps inner vertex u to u + m/2 modulo m
                (m even) and swaps the joints in pairs; one joint stays fixed when beta is odd
    --free      a joint may have any in-degree from 1 to r
    --target T  the sets have at most T vertices instead of r - 1

The output is in DIMACS format. With --decode FILE the script reads the output of a SAT solver
for the same instance and prints the block that it found.

Usage: block_search.py M R BETA [--sym] [--free] [--target T] > instance.cnf
       block_search.py M R BETA [--sym] [--free] [--target T] --decode SOLVER_OUTPUT
"""
import argparse
import sys
from collections import namedtuple

import openly_disjoint_cycles as odc

# arc[u][w] is the variable of the arc u -> w, or 0. deficient[u] says that inner vertex u is
# deficient. For a checked vertex v, chosen[v][u] says that u is in the set of v, and
# reached[v][u] that v reaches u without passing through that set.
Variables = namedtuple("Variables", "arc deficient reached chosen")


class Cnf:
    """Clauses over numbered variables, with sequential-counter cardinality constraints."""

    def __init__(self):
        self.count = 0
        self.clauses = []

    def new(self):
        self.count += 1
        return self.count

    def add(self, *literals):
        self.clauses.append(literals)

    def at_most(self, literals, k, guard=()):
        """At most k of the literals are true, unless a literal of guard is true."""
        size = len(literals)
        if k >= size:
            return
        if k < 0:
            self.add(*guard)
            return
        if k == 0:
            for literal in literals:
                self.add(-literal, *guard)
            return
        s = [[self.new() for _ in range(k)] for _ in range(size - 1)]
        self.add(-literals[0], s[0][0], *guard)
        for j in range(1, k):
            self.add(-s[0][j], *guard)
        for i in range(1, size - 1):
            self.add(-literals[i], s[i][0], *guard)
            self.add(-s[i - 1][0], s[i][0], *guard)
            for j in range(1, k):
                self.add(-literals[i], -s[i - 1][j - 1], s[i][j], *guard)
                self.add(-s[i - 1][j], s[i][j], *guard)
            self.add(-literals[i], -s[i - 1][k - 1], *guard)
        self.add(-literals[size - 1], -s[size - 2][k - 1], *guard)

    def at_least(self, literals, k, guard=()):
        """At least k of the literals are true, unless a literal of guard is true."""
        self.at_most([-literal for literal in literals], len(literals) - k, guard)


def image(m, beta, u):
    """The image of vertex u under the automorphism that --sym asks for."""
    if u < m:
        return (u + m // 2) % m
    joint = u - m
    half = beta // 2
    if joint < 2 * half:
        return m + (joint + half) % (2 * half)
    return u


def build(m, r, beta, sym=False, target=None, free=False):
    """The instance and its variables."""
    if sym and m % 2:
        raise ValueError("--sym needs an even number of inner vertices")
    cnf = Cnf()
    inner = list(range(m))
    joints = list(range(m, m + beta))
    n = m + beta
    arc = [[0] * n for _ in range(n)]
    for u in inner:
        for w in inner + joints:
            if u != w and not arc[u][w]:
                arc[u][w] = cnf.new()
                if sym:
                    arc[image(m, beta, u)][image(m, beta, w)] = arc[u][w]
    deficient = [0] * m
    for u in inner:
        if not deficient[u]:
            deficient[u] = cnf.new()
            if sym:
                deficient[image(m, beta, u)] = deficient[u]
    checked = [u for u in inner if not sym or u < m // 2]
    for u in checked:
        leaving = [arc[u][w] for w in inner + joints if w != u]
        cnf.at_most(leaving, r)
        cnf.at_least(leaving, r)
        entering = [arc[w][u] for w in inner if w != u]
        cnf.at_most(entering, r)
        cnf.at_least(entering, r, guard=(deficient[u],))
    for joint in joints:
        if sym and image(m, beta, joint) < joint:
            continue
        entering = [arc[u][joint] for u in inner]
        cnf.at_most(entering, r)
        if free:
            cnf.add(*entering)
        else:
            cnf.at_least(entering, r)
    all_reached = {}
    all_chosen = {}
    for v in checked:
        others = [u for u in range(n) if u != v]
        reached = all_reached[v] = {u: cnf.new() for u in others}
        chosen = all_chosen[v] = {u: cnf.new() for u in others}
        cnf.at_most([chosen[u] for u in others], r - 1 if target is None else target)
        for u in others:
            cnf.add(-reached[u], -chosen[u])
            cnf.add(-arc[v][u], reached[u], chosen[u])
            if u < m:
                cnf.add(-reached[u], -arc[u][v])
                for w in others:
                    if w != u:
                        cnf.add(-reached[u], -arc[u][w], reached[w], chosen[w])
            else:
                cnf.add(-reached[u], -deficient[v])
                for w in inner:
                    if w != v:
                        cnf.add(-reached[u], -deficient[w], reached[w], chosen[w])
    return cnf, Variables(arc, deficient, all_reached, all_chosen)


def dimacs(cnf):
    lines = [f"p cnf {cnf.count} {len(cnf.clauses)}"]
    lines.extend(" ".join(map(str, clause)) + " 0" for clause in cnf.clauses)
    return "\n".join(lines) + "\n"


def true_variables(solver_output):
    """The variables that the model in the text of a solver output sets to true.

    Raises ValueError when the output does not report a satisfying assignment.
    """
    lines = solver_output.splitlines()
    if "s SATISFIABLE" not in lines:
        raise ValueError("the solver output has no line 's SATISFIABLE'")
    values = [line for line in lines if line.startswith("v ")]
    if not values:
        raise ValueError("the solver output has no line with values")
    true = set()
    for line in values:
        true.update(int(token) for token in line.split()[1:] if int(token) > 0)
    return true


def block_from_model(m, beta, arc, true):
    """The block of a model: inner vertex -> set of out-neighbours."""
    n = m + beta
    return {u: {w for w in range(n) if arc[u][w] and arc[u][w] in true} for u in range(m)}


def test_digraph(block, m, r, beta):
    """The block with an arc from every joint to every deficient vertex."""
    in_degree = dict.fromkeys(range(m), 0)
    for u in block:
        for w in block[u]:
            if w < m:
                in_degree[w] += 1
    test = {u: set(targets) for u, targets in block.items()}
    for joint in range(m, m + beta):
        test[joint] = {u for u in range(m) if in_degree[u] < r}
    return test


def describe(block, m, r, beta):
    """A text that lists the block and the largest count of cycles in its test digraph."""
    test = test_digraph(block, m, r, beta)
    largest = max(odc.cycles_through(test, v) for v in range(m))
    lines = [f"largest number of openly disjoint cycles through an inner vertex: {largest}"]
    lines.extend(f"{u} -> {' '.join(map(str, sorted(block[u])))}" for u in sorted(block))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("m", type=int)
    parser.add_argument("r", type=int)
    parser.add_argument("beta", type=int)
    parser.add_argument("--sym", action="store_true")
    parser.add_argument("--free", action="store_true")
    parser.add_argument("--target", type=int)
    parser.add_argument("--decode")
    args = parser.parse_args()
    cnf, variables = build(args.m, args.r, args.beta, args.sym, args.target, args.free)
    if args.decode is None:
        sys.stdout.write(dimacs(cnf))
        return
    with open(args.decode, encoding="utf-8") as handle:
        try:
            true = true_variables(handle.read())
        except ValueError as error:
            sys.exit(str(error))
    block = block_from_model(args.m, args.beta, variables.arc, true)
    sys.stdout.write(describe(block, args.m, args.r, args.beta))


if __name__ == "__main__":
    main()
