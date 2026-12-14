"""Check the graph meaning of each clause in an exchange search DIMACS file."""

import argparse
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path


class FixedCycle:
    def __init__(self, order):
        self.order = order
        self.vertices = range(order)
        self.chords = [None] + [
            (a, b)
            for a, b in combinations(self.vertices, 2)
            if b - a not in (1, order - 1)
        ]
        self.ids = {edge: i for i, edge in enumerate(self.chords) if i}

    def regularity(self):
        clauses = Counter()
        for v in self.vertices:
            incident = [edge for edge, ends in enumerate(self.chords[1:], 1) if v in ends]
            clauses.update(combinations(incident, len(incident) - 1))
            clauses.update(combinations(sorted(-edge for edge in incident), 3))
        return clauses

    def support(self, cycle):
        edges = zip(cycle, cycle[1:] + cycle[:1])
        return tuple(sorted(
            -self.ids[tuple(sorted((a, b)))]
            for a, b in edges
            if (a - b) % self.order not in (1, self.order - 1)
        ))

    def is_exchange(self, clause):
        # If r[v] marks a removed cycle edge v--(v+1), then the two
        # removed-edge indicators at v must sum to its new chord degree.
        degree = [0] * self.order
        neighbours = [[] for _ in self.vertices]
        for literal in clause:
            a, b = self.chords[-literal]
            degree[a] += 1
            degree[b] += 1
            neighbours[a].append(b)
            neighbours[b].append(a)
        for last in (0, 1):
            previous = last
            removed = []
            for d in degree:
                previous = d - previous
                if previous not in (0, 1):
                    break
                removed.append(previous)
            if len(removed) != self.order or previous != last:
                continue
            # The surviving cycle edges and chords form a 2-factor. Follow
            # its component at 0 and check whether it spans the graph.
            former, vertex = -1, 0
            visited = 0
            while True:
                visited += 1
                left = (vertex - 1) % self.order
                right = (vertex + 1) % self.order
                if not removed[left] and former != left:
                    former, vertex = vertex, left
                elif not removed[vertex] and former != right:
                    former, vertex = vertex, right
                else:
                    step = next(w for w in neighbours[vertex] if w != former)
                    former, vertex = vertex, step
                if vertex == 0:
                    break
            if visited == self.order:
                return True
        return False


def brute_short_clauses(fixed, bound):
    """Generate the minimal exclusions directly from vertex permutations."""
    supports = set()
    for tail in permutations(range(1, fixed.order)):
        if tail[0] < tail[-1]:
            support = fixed.support((0,) + tail)
            if 0 < len(support) <= bound:
                supports.add(support)
    minimal = set()
    for support in sorted(supports, key=len):
        if not any(
            term in minimal
            for k in range(2, len(support))
            for term in combinations(support, k)
        ):
            minimal.add(support)
    return minimal


def witness_clauses(fixed, walk, mode):
    if sorted(walk) != list(fixed.vertices):
        raise ValueError(f"bad witness {walk}")
    if mode == "single":
        return {fixed.support(walk)}
    return {
        fixed.support(tuple((step * v + shift) % fixed.order for v in walk))
        for step in (-1, 1)
        for shift in fixed.vertices
    }


def verify(prefix, order, preload, mode, brute, required=()):
    fixed = FixedCycle(order)
    if len(set(required)) != len(required) or any(
        not 1 <= chord < len(fixed.chords) for chord in required
    ):
        raise ValueError("invalid or duplicate required chord ID")
    expected = fixed.regularity()
    layers = Counter()
    num_written = 0
    num_witnesses = 0
    seen_short = set() if brute else None
    previous = (0, ())

    def track_short(clause):
        nonlocal previous
        key = (len(clause), tuple(-literal for literal in reversed(clause)))
        if key <= previous:
            raise ValueError(f"unordered or repeated preloaded clause {clause}")
        previous = key
        if not 2 <= len(clause) <= preload or clause[-1] >= 0 or not fixed.is_exchange(clause):
            raise ValueError(f"clause does not exclude a certified exchange {clause}")
        layers[len(clause)] += 1
        if seen_short is not None:
            seen_short.add(clause)

    with Path(f"{prefix}.cnf").open() as cnf, Path(f"{prefix}.witnesses").open() as witnesses:
        header = cnf.readline().split()
        if len(header) != 4 or header[:2] != ["p", "cnf"]:
            raise ValueError("bad DIMACS header")
        variables, clauses = map(int, header[2:])
        if variables != len(fixed.ids):
            raise ValueError("wrong variable count")

        def read_clause():
            nonlocal num_written
            literals = tuple(map(int, cnf.readline().split()))
            num_written += 1
            if (
                len(literals) < 2
                or literals[-1] != 0
                or any(not 1 <= abs(x) <= variables for x in literals[:-1])
                or len(set(literals)) != len(literals)
            ):
                raise ValueError(f"bad DIMACS clause {num_written}")
            return tuple(sorted(literals[:-1]))

        for _ in range(expected.total()):
            clause = read_clause()
            if expected[clause] == 0:
                raise ValueError(f"unexpected regularity clause {clause}")
            expected[clause] -= 1

        for chord in sorted(required):
            if read_clause() != (chord,):
                raise ValueError(f"missing required chord {chord}")

        # The generator writes the preloaded clauses in increasing length.
        # Read the dynamic suffix using its logged cycles and their images.
        started_dynamic = False
        for raw in witnesses:
            walk = tuple(map(int, raw.split()))
            images = witness_clauses(fixed, walk, mode)
            if len(next(iter(images))) <= preload:
                raise ValueError(f"unexpected witness support for {walk}")
            if not started_dynamic:
                started_dynamic = True
                while num_written < clauses:
                    first = read_clause()
                    if len(first) > preload:
                        break
                    track_short(first)
                else:
                    raise ValueError("no clauses for the first witness")
            else:
                first = read_clause()
            actual = {first}
            for _ in range(len(images) - 1):
                actual.add(read_clause())
            if actual != images:
                raise ValueError(f"wrong exclusions for witness {walk}")
            num_witnesses += 1

        if not started_dynamic:
            while num_written < clauses:
                track_short(read_clause())
        if num_written != clauses or any(line.strip() for line in cnf):
            raise ValueError("wrong clause count or trailing clauses")
    if brute and (seen_short != brute_short_clauses(fixed, preload) or sum(layers.values()) != len(seen_short)):
        raise ValueError("preloaded clauses differ from direct cycle enumeration")
    counts = ", ".join(f"{size}: {layers[size]}" for size in sorted(layers))
    print(f"Verified {clauses:,} clauses, {num_witnesses:,} logged witnesses. Preload [{counts}]")


def profile_candidate(fixed, literals):
    """Count undirected Hamiltonian cycles by how many chords they use."""
    if len(set(literals)) != fixed.order or any(not 1 <= i < len(fixed.chords) for i in literals):
        raise ValueError("bad chord set")
    neighbours = [{(v - 1) % fixed.order, (v + 1) % fixed.order} for v in fixed.vertices]
    for literal in literals:
        a, b = fixed.chords[literal]
        neighbours[a].add(b)
        neighbours[b].add(a)
    if any(len(nbrs) != 4 for nbrs in neighbours):
        raise ValueError("candidate graph is not 4-regular")

    full = (1 << fixed.order) - 1
    counts = Counter()

    def visit(first, v, used, chord_count):
        if used == full:
            if first < v and 0 in neighbours[v]:
                counts[chord_count + ((0, v) in fixed.ids)] += 1
            return
        for w in neighbours[v]:
            bit = 1 << w
            if used & bit == 0:
                chord = (min(v, w), max(v, w)) in fixed.ids
                visit(first, w, used | bit, chord_count + chord)

    for w in neighbours[0]:
        visit(w, w, 1 | (1 << w), (0, w) in fixed.ids)
    return dict(sorted(counts.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("order", type=int, choices=range(5, 23))
    parser.add_argument("preload", type=int, choices=range(7))
    parser.add_argument("mode", choices=("single", "orbit"))
    parser.add_argument("--brute", action="store_true", help="also enumerate all cycles, up to order ten")
    parser.add_argument("--profile", action="store_true", help="also count all cycles in the first SAT candidate")
    parser.add_argument("--require", type=int, nargs="+", default=(), metavar="CHORD_ID")
    parser.add_argument("--anchor", type=int, choices=(3, 4), help="check chord IDs against the listed cases for this cycle length")
    args = parser.parse_args()
    if args.brute and args.order > 10:
        parser.error("--brute is limited to order ten")
    if bool(args.require) != (args.anchor is not None):
        parser.error("--anchor and --require must be used together")
    if args.anchor is not None:
        from anchor_cases import anchor_cases

        case = (args.anchor, tuple(sorted(args.require)))
        if case not in anchor_cases(args.order):
            parser.error("required chords do not match a listed case of the specified cycle length")
    verify(args.prefix, args.order, args.preload, args.mode, args.brute, args.require)
    if args.profile:
        with Path(f"{args.prefix}.log").open() as log:
            model = next((line for line in log if line.startswith("first_candidate ")), None)
        if model is None:
            parser.error("the run log has no first SAT candidate")
        chosen = list(map(int, model.split()[1:]))
        if not set(args.require).issubset(chosen):
            raise ValueError("first candidate omits a required chord")
        profile = profile_candidate(FixedCycle(args.order), chosen)
        if profile[0] != 1 or any(0 < k <= args.preload for k in profile):
            raise ValueError(f"candidate violates preloaded exchanges {profile}")
        print(f"First candidate, chords used and cycle counts {profile}")


if __name__ == "__main__":
    main()
