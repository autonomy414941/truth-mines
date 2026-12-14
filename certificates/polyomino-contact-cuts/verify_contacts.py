"""Replay a square-lattice cut certificate using exact integer arithmetic."""
import argparse
from array import array
from functools import lru_cache
from math import gcd
from pathlib import Path
import gzip
import json
import lzma
import struct
import sys

HERE = Path(__file__).resolve().parent
UNIT = 10**12
PITCH = 64
CENTER = 32
STEPS = ((0, -1), (0, 1), (-1, 0), (1, 0))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def point(coords):
    require(len(coords) == 2 and all(type(x) is int for x in coords), "invalid lattice point")
    return tuple(coords)


def sites(points):
    result = frozenset(map(point, points))
    require(len(result) == len(points), "duplicate lattice point")
    return result


def boundary(group):
    return {(x + dx, y + dy) for x, y in group for dx, dy in STEPS} - group


def connected(group):
    if not group:
        return False
    seen = {min(group)}
    queue = list(seen)
    for pt in queue:
        more = (boundary({pt}) & group) - seen
        seen.update(more)
        queue.extend(more)
    return seen == group


def turn(pt, orientation):
    x, y = pt
    if orientation & 1:
        x, y = y, x
    return (-x if orientation & 2 else x, -y if orientation & 4 else y)


def split_groups(occupied, empty, node):
    block = sites(node.get("block", []))
    groups = [sites(g) for g in node["groups"]]
    assignments = [(point(p), i) for p, i in node["assign"]]
    require(block <= occupied and groups and all(map(connected, groups)), "invalid groups")
    require(
        sum(map(len, groups)) == len(occupied - block) and set().union(*groups) == occupied - block,
        "groups do not partition remaining sites",
    )
    require(len(dict(assignments)) == len(assignments), "ambiguous assignment")
    for p, i in assignments:
        require(
            type(i) is int and 0 <= i < len(groups) and p in boundary(groups[i]) - occupied - empty,
            "assigned site cannot be attached to its group",
        )
    reachable = set().union(*(boundary(g) for g in groups))
    require(boundary(block) <= occupied | empty | reachable, "unseeded block exit")
    return block, [
        (g, empty | (occupied - g) | {p for p, j in assignments if i != j})
        for i, g in enumerate(groups)
    ]


def mask(points):
    value = 0
    for x, y in points:
        require(-CENTER <= x < CENTER and -CENTER <= y < CENTER, "coordinate outside encoding")
        value |= 1 << ((x + CENTER) * PITCH + y + CENTER)
    return value


def canonical(points):
    x, y = min(points)
    return tuple(sorted((u - x, v - y) for u, v in points)), x, y


def translate(bits, offset):
    return bits >> offset if offset >= 0 else bits << -offset


def compile_tree(occupied, empty, node, used=0, degree=0):
    op = node["rule"]
    if op == "split":
        site = point(node["at"])
        require(site not in occupied | empty, "branch tests a decided cell")
        yield from compile_tree(occupied, empty | {site}, node["empty"], used, degree)
        yield from compile_tree(occupied | {site}, empty, node["full"], used | mask([site]), degree)
    elif op == "closed":
        require(boundary(occupied) <= empty, "terminal footprint has a free neighbour")
        yield used, degree + len(occupied), ()
    elif op == "relax":
        yield used, degree, ((occupied, empty, frozenset()),)
    elif op == "peel":
        block = sites(node["block"])
        rest = occupied - block
        require(block <= occupied and connected(rest), "invalid peel footprint")
        require(boundary(block) <= occupied | empty | boundary(rest), "uncovered peel exit")
        yield from compile_tree(rest, empty | block, node["then"], used, degree + len(block))
    else:
        require(op == "cut", "unrecognized rule")
        block, parts = split_groups(occupied, empty, node)
        assigned = [set() for _ in parts]
        for site, i in node["assign"]:
            assigned[i].add(point(site))
        yield used, degree + len(block), tuple(
            (o, f, frozenset(assigned[i])) for i, (o, f) in enumerate(parts)
        )


def load_states(states_path, patterns, root):
    names, extras, values = [], [], []
    intern = {}
    with gzip.open(states_path, "rt") as stream:
        for line in stream:
            name, weight, *coords = line.split()
            source = iter(map(int, coords))
            extra = sites(list(zip(source, source, strict=True)))
            occupied, forbidden = patterns[name]
            require(not extra & (occupied | forbidden) and int(weight) > 0, "invalid state")
            names.append(name)
            extras.append(intern.setdefault(extra, extra))
            values.append(int(weight))
    require(names and names[0] == root and not extras[0], "incorrect root state")
    return names, extras, values


def load_policy(placements_path):
    packed = array("I")
    require(packed.itemsize == 4, "four-byte unsigned integers required")
    with lzma.open(placements_path, "rb") as stream:
        packed.frombytes(stream.read())
    if sys.byteorder != "little":
        packed.byteswap()
    return packed


def rejected(operation, message):
    try:
        operation()
    except ValueError as error:
        require(str(error) == message, f"unexpected diagnostic: {error}")
    else:
        raise ValueError(f"negative control accepted: {message}")


def run(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grammar", type=Path, default=HERE / "grammar.json.gz")
    parser.add_argument("--states", type=Path, default=HERE / "states.tsv.gz")
    parser.add_argument("--placements", type=Path, default=HERE / "placements.xz")
    parser.add_argument("--contacts", type=Path, default=HERE / "contacts.xz")
    parser.add_argument("--rate", type=Path, default=HERE / "rate.txt")
    args = parser.parse_args(argv)

    with gzip.open(args.grammar, "rt") as stream:
        grammar = json.load(stream)
    patterns = {k: (sites(v["occ"]), sites(v["forb"])) for k, v in grammar["patterns"].items()}
    root = grammar["goal"]
    require(all(o and not o & f for o, f in patterns.values()), "invalid base pattern")
    require(
        patterns[root][0] == {(0, 0)} and all(p < (0, 0) for p in patterns[root][1]),
        "root excludes an admissible polyomino",
    )
    names, extras, weights = load_states(args.states, patterns, root)
    policy = load_policy(args.placements)
    with lzma.open(args.contacts, "rb") as source:
        contacts = source.read()
    probe = struct.Struct("<bbII")
    occupied_sizes = {k: len(o) for k, (o, _) in patterns.items()}
    shapes = {}
    limits = {}
    for name, e in zip(names, extras):
        if e:
            xs, ys = zip(*e)
            lo, hi = min(*xs, *ys), max(*xs, *ys)
            low, high = limits.get(name, (0, 0))
            limits[name] = min(low, lo), max(high, hi)

    @lru_cache(maxsize=None)
    def frame(group):
        shape, x, y = canonical(group)
        return shapes.setdefault(shape, len(shapes)), x, y

    @lru_cache(maxsize=None)
    def factor(name, group, forbidden, assigned):
        shape, x, y = frame(group)
        low, high = limits.get(name, (0, 0))
        require(
            low - max(x, y) >= -CENTER and high - min(x, y) < CENTER,
            "inherited bit translation would cross a coordinate boundary",
        )
        descriptor = (
            shape,
            mask((u - x, v - y) for u, v in forbidden),
            x * PITCH + y,
            x,
            y,
            group,
            group | assigned,
        )
        descriptors.append(descriptor)
        return len(descriptors) - 1

    descriptors = []
    rules = {}
    degrees = set()
    for k in set(names):
        row = []
        for used, d, parts in compile_tree(*patterns[k], grammar["derivations"][k]):
            excess = d + sum(len(o) for o, _, _ in parts) - occupied_sizes[k]
            require(excess >= 0 and len(parts) <= 3, "invalid area or arity")
            key = excess, len(parts)
            degrees.add(key)
            row.append((used, key, tuple(factor(k, *p) for p in parts)))
        rules[k] = row

    del grammar

    @lru_cache(maxsize=None)
    def orientation(name, t):
        occupied, forbidden = patterns[name]
        shape, x, y = frame(frozenset(turn(p, t) for p in occupied))
        fixed = mask((u - x, v - y) for u, v in map(lambda p: turn(p, t), forbidden))
        return shape, x, y, fixed

    @lru_cache(maxsize=None)
    def placed(code):
        i, t = divmod(code, 8)
        require(i < len(names), "placement index outside catalogue")
        shape, x, y, fixed = orientation(names[i], t)
        extra = mask((u - x, v - y) for u, v in map(lambda p: turn(p, t), extras[i]))
        return shape, fixed | extra, weights[i]

    numerator, denominator = map(int, args.rate.read_text().split())
    require(numerator > denominator > 0, "invalid growth rate")
    scale = numerator ** max(e for e, a in degrees) * UNIT**3
    factors = {(e, a): scale // (numerator**e * UNIT**a) * denominator**e for e, a in degrees}

    @lru_cache(maxsize=None)
    def extensions(first, second, x, y):
        _, _, _, ax, ay, group, _ = descriptors[first]
        _, _, _, bx, by, _, seeds = descriptors[second]
        pivot = (x, y)
        require(pivot not in group, "contact test inside its occupied footprint")
        star = ({pivot} | boundary({pivot})) - seeds
        return mask([(x - ax, y - ay)]), mask((u - bx, v - by) for u, v in star)

    def placement_weight(code, identity, available):
        shape, banned, weight = placed(code)
        if identity != shape:
            raise ValueError("occupied footprints disagree")
        if banned & ~available:
            raise ValueError("placement adds an unavailable ban")
        return weight

    def row(i, cursor, offset, parent_weight):
        empty = mask(extras[i])
        total = terms = coupled = layers = 0
        for used, key, children in rules[names[i]]:
            if used & empty:
                continue
            require(offset < len(contacts), "truncated contact stream")
            pair = contacts[offset]
            offset += 1
            term = factors[key]
            if pair:
                values, available = [], []
            for child in children:
                desc = descriptors[child]
                shape = desc[0]
                known = desc[1] | translate(empty, desc[2])
                require(cursor < len(policy), "truncated placement stream")
                weight = placement_weight(policy[cursor], shape, known)
                cursor += 1
                if pair:
                    values.append(weight)
                    available.append(known)
                else:
                    term *= weight
            if pair:
                left, right = divmod(pair - 1, 3)
                require(left != right and max(left, right) < len(children), "invalid contact pair")
                count = contacts[offset]
                offset += 1
                require(1 <= count <= 3, "invalid contact test count")
                previous = subtotal = accumulated = 0
                a, b = values[left], values[right]
                first, second = children[left], children[right]
                for _ in range(count):
                    x, y, acode, bcode = probe.unpack_from(contacts, offset)
                    offset += probe.size
                    forbid, star = extensions(first, second, x, y)
                    accumulated |= forbid
                    a0 = placement_weight(acode, descriptors[first][0], available[left] | accumulated)
                    b0 = placement_weight(bcode, descriptors[second][0], available[right] | star)
                    current = max(previous, min(b, b0))
                    subtotal += (current - previous) * a
                    previous = current
                    a = min(a, a0)
                term *= subtotal + (b - previous) * a
                if len(children) == 3:
                    term *= values[3 - left - right]
                coupled += 1
                layers += count
            total += term
            terms += 1
        gap = parent_weight * (scale // UNIT) - total
        require(gap > 0, "strict majorant inequality failed")
        return cursor, offset, terms, coupled, layers, gap

    cursor = offset = count = coupled = layers = 0
    minimum = None
    first_contact_row = None
    for i, value in enumerate(weights):
        start_cursor, start_offset = cursor, offset
        cursor, offset, n, pairs, probes, gap = row(i, cursor, offset, value)
        if pairs and first_contact_row is None:
            first_contact_row = i, start_cursor, start_offset
        count += n
        coupled += pairs
        layers += probes
        minimum = gap if minimum is None else min(minimum, gap)
    require(cursor == len(policy) and offset == len(contacts), "unused proof records")
    rejected(lambda: row(0, 0, 0, 1), "strict majorant inequality failed")
    first = next(children[0] for _, _, children in rules[root] if children)
    identity, known, *_ = descriptors[first]
    original = policy[0]
    bad = next(
        code
        for code in range(8 * len(names))
        if placed(code)[0] == identity and placed(code)[1] & ~known
    )
    try:
        policy[0] = bad
        rejected(lambda: row(0, 0, 0, weights[0]), "placement adds an unavailable ban")
    finally:
        policy[0] = original
    # Before the first contact every term consumes just its single zero tag.
    require(first_contact_row is not None, "no contact witness")
    index, start_cursor, start_offset = first_contact_row
    position = next(p for p in range(start_offset, len(contacts)) if contacts[p])
    # A distant test cannot justify either local restriction in this record.
    contacts = contacts[: position + 2] + struct.pack("<bb", 18, 18) + contacts[position + 4 :]
    rejected(
        lambda: row(index, start_cursor, start_offset, weights[index]),
        "placement adds an unavailable ban",
    )
    print(f"{coupled} contact terms, {layers} pivot tests and {2 * layers} restricted placements")
    g = gcd(minimum, scale)
    print(f"{len(names)} strict rows, {count} monomials, {cursor} direct lattice placements")
    print(f"Minimum normalized slack {minimum // g}/{scale // g}")
    print(f"Lambda < {numerator}/{denominator}. Negative controls passed.")


if __name__ == "__main__":
    run()
