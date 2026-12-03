"""Replay the lattice injections and check a strict supersolution with integers."""
import argparse
import gzip
import json
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEN = 10**12
STEPS = ((0, -1), (0, 1), (-1, 0), (1, 0))


def require(test, message):
    if not test:
        raise ValueError(message)


def point(coords):
    require(len(coords) == 2 and all(type(x) is int for x in coords), "invalid lattice point")
    return tuple(coords)


def sites(points):
    result = frozenset(map(point, points))
    require(len(result) == len(points), "duplicate lattice point")
    return result


def boundary(group):
    return {(x+dx, y+dy) for x, y in group for dx, dy in STEPS} - group


def connected(group):
    if not group:
        return False
    seen = {min(group)}
    queue = list(seen)
    for point in queue:
        more = (boundary({point}) & group) - seen
        seen.update(more)
        queue.extend(more)
    return seen == group


def turn(point, orientation):
    x, y = point
    if orientation & 1:
        x, y = y, x
    return (-x if orientation & 2 else x, -y if orientation & 4 else y)


def placement(shape, banned, group, known_empty):
    anchor = min(shape)
    for orientation in range(8):
        x, y = turn(anchor, orientation)
        for u, v in sorted(group):
            dx, dy = u-x, v-y

            def image(point):
                a, b = turn(point, orientation)
                return a+dx, b+dy

            if ({image(p) for p in shape} == group
                    and all(image(p) in known_empty for p in banned)):
                return orientation, dx, dy
    raise ValueError("child geometry has no valid isometry")


def split_groups(occupied, empty, node):
    block = sites(node.get("block", []))
    groups = [sites(g) for g in node["groups"]]
    assignments = [(point(p), i) for p, i in node["assign"]]
    require(block <= occupied and groups and all(map(connected, groups)), "invalid groups")
    require(sum(map(len, groups)) == len(occupied-block) and
            set().union(*groups) == occupied-block, "groups do not partition remaining sites")
    require(len(dict(assignments)) == len(assignments), "ambiguous assignment")
    for p, i in assignments:
        require(type(i) is int and 0 <= i < len(groups) and p in boundary(groups[i]) - occupied - empty,
                "assigned site cannot be attached to its group")
    reachable = set().union(*(boundary(g) for g in groups))
    require(boundary(block) <= occupied | empty | reachable, "unseeded block exit")
    return block, [(g, empty | (occupied-g) | {p for p, j in assignments if i != j})
                   for i, g in enumerate(groups)]


def compile_rules(patterns, trees, catalogue):
    indexes = {}
    candidates = {}
    for name, entries in catalogue.items():
        universe = set().union(*(ex for ex, _ in entries))
        indexes[name] = {p: 1 << j for j, p in enumerate(sorted(universe))}
        candidates[name] = sorted((weight, sum(indexes[name][p] for p in ex))
                                  for ex, weight in entries)

    @lru_cache(maxsize=None)
    def child(source, target, group, empty):
        occupied, banned = patterns[target]
        t, dx, dy = placement(occupied, banned, group, empty)
        fixed, inherited = 0, []
        for point, bit in indexes[target].items():
            x, y = turn(point, t)
            p = x+dx, y+dy
            if p in empty:
                fixed |= bit
            elif p in indexes[source]:
                inherited.append((indexes[source][p], bit))
        return target, fixed, tuple(inherited)

    def walk(source, occupied, empty, node, used, degree):
        rule = node["rule"]
        if rule == "split":
            p = point(node["at"])
            require(p not in occupied | empty, "split already decided")
            yield from walk(source, occupied, empty | {p}, node["empty"], used, degree)
            yield from walk(source, occupied | {p}, empty, node["full"],
                            used | indexes[source].get(p, 0), degree)
        elif rule == "closed":
            require(boundary(occupied) <= empty, "unblocked exit in closed rule")
            yield used, degree + len(occupied), ()
        elif rule == "relax":
            yield used, degree, (child(source, node["to"], occupied, empty),)
        elif rule == "peel":
            block = sites(node["block"])
            rest = occupied-block
            require(block <= occupied and connected(rest), "invalid peel remainder")
            require(boundary(block) <= occupied | empty | boundary(rest), "unseeded peel exit")
            yield from walk(source, rest, empty | block, node["then"], used, degree+len(block))
        else:
            require(rule == "cut", "unknown rule")
            block, parts = split_groups(occupied, empty, node)
            targets = node["parts"]
            require(len(targets) == len(parts), "missing child")
            yield used, degree+len(block), tuple(child(source, k, *part)
                                                 for k, part in zip(targets, parts))

    rules = {k: list(walk(k, *patterns[k], trees[k], 0, 0)) for k in catalogue}
    return indexes, candidates, rules


def run(grammar_path, weights_path, rate, corrupt=False):
    numerator, denominator = rate
    require(numerator > denominator > 0, "invalid growth bound")
    with gzip.open(grammar_path, "rt") as stream:
        data = json.load(stream)
    patterns = {k: (sites(v["occ"]), sites(v["forb"])) for k,v in data["patterns"].items()}
    require(all(o and not o & f for o,f in patterns.values()), "invalid masks")
    root = data["goal"]
    shape, excluded = patterns[root]
    require(shape == {(0,0)} and all(p < (0,0) for p in excluded), "invalid root injection")
    entries = defaultdict(list)
    with gzip.open(weights_path, "rt") as stream:
        for line in stream:
            key, weight, *coords = line.split()
            require(len(coords) % 2 == 0, "odd coordinates")
            extra = sites(list(zip(map(int, coords[::2]), map(int, coords[1::2]))))
            o, f = patterns[key]
            require(not extra & (o|f) and int(weight)>0, "invalid refinement")
            entries[key].append((extra, int(weight)))
    require(set(entries) == set(patterns) == set(data["derivations"]), "missing base")
    for row in entries.values():
        masks = {extra for extra,_ in row}
        require(len(masks) == len(row) and frozenset() in masks, "missing or duplicate state")
    if corrupt:
        entries[root] = [(mask, 1 if not mask else w) for mask,w in entries[root]]

    indexes, candidates, rules = compile_rules(patterns, data["derivations"], entries)

    @lru_cache(maxsize=500000)
    def weight(key, fixed):
        for value, mask in candidates[key]:
            if mask & fixed == mask:
                return value
        raise ValueError("child has no valid weight")

    def factor(record, excluded_mask):
        key, fixed, incoming = record
        for src, dst in incoming:
            if excluded_mask & src:
                fixed |= dst
        return weight(key, fixed)

    degrees = [(degree, len(factors)) for row in rules.values() for _,degree,factors in row]
    max_degree = max(d for d,_ in degrees)
    arity = max(a for _,a in degrees)
    scale = numerator**max_degree * DEN**max(arity,1)
    coefficients = {(d,a): scale // (numerator**d * DEN**a) * denominator**d
                    for d,a in set(degrees)}
    count, terms = 0,0
    min_gap = None
    for k,row in entries.items():
        for extra, w in row:
            mask = sum(indexes[k][p] for p in extra)
            total = 0
            for occupied, degree, children in rules[k]:
                if occupied & mask:
                    continue
                terms += 1
                total += coefficients[degree, len(children)] * prod(factor(ch, mask) for ch in children)
            gap = (scale // DEN)*w-total
            require(gap>0, f"supersolution inequality at {k} {sorted(extra)}")
            min_gap = gap if min_gap is None else min(min_gap, gap)
            count += 1
    print(f"{count} strict inequalities, {terms} monomials, minimum slack {min_gap}/{scale}")
    print(f"Root weight {dict(entries[root])[frozenset()]}/{DEN}. Lambda < {numerator}/{denominator}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grammar", type=Path, default=HERE/"grammar.json.gz")
    parser.add_argument("--weights", type=Path, default=HERE/"weights.tsv.gz")
    parser.add_argument("--bound", nargs=2, type=int)
    parser.add_argument("--corrupt-root", action="store_true")
    args = parser.parse_args()
    with gzip.open(args.grammar,"rt") as stream:
        z = Fraction(json.load(stream)["zeta"])
        rate = (z.denominator, z.numerator)
    run(args.grammar, args.weights, args.bound or rate, args.corrupt_root)
