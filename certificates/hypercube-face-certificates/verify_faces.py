"""Replay the face inequalities with integer arithmetic in Python's standard library."""

from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(x):
    require(type(x) is int, "expected integer")
    return x


def layer_key(b):
    """Parse a JSON object key naming a three-face layer in canonical decimal form."""
    require(type(b) is str and b.isascii() and b.isdigit() and str(int(b)) == b
            and int(b) < 256, "bad layer mask")
    return int(b)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def neighbors(dimension):
    return [sum(1 << (v ^ (1 << j)) for j in range(dimension))
            for v in range(1 << dimension)]


def components(mask, neighborhood):
    parts = []
    remaining = mask
    while remaining:
        frontier = remaining & -remaining
        part = frontier
        while frontier:
            adjacent = 0
            for v in vertices(frontier):
                adjacent |= neighborhood[v]
            frontier = adjacent & mask & ~part
            part |= frontier
        parts.append(part)
        remaining ^= part
    return parts


def linear_forest(mask, neighborhood):
    degrees = [(mask & neighborhood[v]).bit_count() for v in vertices(mask)]
    if any(d > 2 for d in degrees):
        return False
    return sum(degrees) == 2 * (len(degrees) - len(components(mask, neighborhood)))


def isometries(d):
    for order in permutations(range(d)):
        permutation = [sum(1 << order[j] for j in vertices(v)) for v in range(1 << d)]
        for translation in range(1 << d):
            yield tuple(v ^ translation for v in permutation)


def move(mask, permutation):
    return sum(1 << permutation[v] for v in vertices(mask))


def extract_table(order, byte_count):
    # Bits indexed by order become consecutive bits of the compressed mask.
    return [[sum(1 << i for i, v in enumerate(order)
                 if v // 8 == block and byte & (1 << (v % 8)))
             for byte in range(256)] for block in range(byte_count)]


def sections(d, codimension):
    """Each block lists all its parallel subfaces in the same coordinate frame."""
    for fixed in combinations(range(d), codimension):
        free = [j for j in range(d) if j not in fixed]
        block = []
        for h in range(1 << codimension):
            base = sum(1 << fixed[j] for j in vertices(h))
            order = [base + sum(1 << free[j] for j in vertices(i))
                     for i in range(1 << len(free))]
            block.append(extract_table(order, (1 << d) // 8))
        yield block


def project(mask, tables):
    octets = (mask & 255, mask >> 8 & 255, mask >> 16 & 255, mask >> 24)
    return [[t[0][octets[0]] | t[1][octets[1]] | t[2][octets[2]] | t[3][octets[3]]
             for t in block] for block in tables]


class FourFaces:
    def __init__(self):
        self.group = list(isometries(4))
        self.neighbors = neighbors(4)
        self.parts = {}
        self.saturated = {}
        self.representative = {}
        self.transports = {}
        self.reps = []
        for mask in range(65536):
            if mask in self.representative or not linear_forest(mask, self.neighbors):
                continue
            self.reps.append(mask)
            for p in self.group:
                image = move(mask, p)
                self.representative[image] = mask
                self.transports.setdefault(image, []).append(p)
        for mask in self.representative:
            self.parts[mask] = components(mask, self.neighbors)
            self.saturated[mask] = sum(1 << v for v in vertices(mask)
                                       if (mask & self.neighbors[v]).bit_count() == 2)
        self.inverse = {}
        for p in self.group:
            self.inverse[p] = ([sum(1 << p.index(v) for v in vertices(b)) for b in range(256)],
                               [sum(1 << p.index(v + 8) for v in vertices(b)) for b in range(256)])

    def descriptor(self, a, b):
        # Express contacts in the frame of the canonical base. A component in
        # the opposite layer can meet at most two vertical edges in a forest.
        inv_low, inv_high = self.inverse[self.transports[a][0]]
        contact = a & b
        pairs = []
        for part in self.parts[b]:
            span = part & contact
            if span.bit_count() >= 2:
                require(span.bit_count() == 2, "component has more than two contacts")
                pairs.append(inv_low[span & 255] | inv_high[span >> 8])
        return (self.representative[a], inv_low[contact & 255] | inv_high[contact >> 8],
                tuple(sorted(pairs)))

    def least_partner(self, base, other):
        low, high = other & 255, other >> 8
        return min(self.inverse[p][0][low] | self.inverse[p][1][high]
                   for p in self.transports[base])

    def split_is_smaller(self, base, other, a, b):
        first = self.representative[base]
        return first < a or (first == a and self.least_partner(base, other) < b)

    def representatives(self, facets):
        five_neighbors = neighbors(5)
        for a in self.reps:
            for b, b_rep in self.representative.items():
                if b_rep < a or self.saturated[a] & b or self.saturated[b] & a:
                    continue
                if self.least_partner(a, b) < b or self.split_is_smaller(b, a, a, b):
                    continue
                mask = a | (b << 16)
                if not linear_forest(mask, five_neighbors):
                    continue
                faces = project(mask, facets)
                if any(self.split_is_smaller(x, y, a, b) or self.split_is_smaller(y, x, a, b)
                       for x, y in faces[:-1]):
                    continue
                yield mask, faces


class Weights:
    """Expand orbit representatives to labelled rooted vertices and component subsets."""

    def __init__(self, faces, data, dimension):
        self.dimension = dimension
        self.faces = faces
        rooted = {}
        for row in data["root"]:
            a, v, w = map(integer, row)
            require(a in faces.reps and 0 <= v < 16 and a & (1 << v), "invalid rooted face")
            for p in faces.transports[a]:
                key = a, p[v]
                require(rooted.setdefault(key, w) == w, "inconsistent root weights")
        self.roots = {a: [(v, rooted.get((a, v), 0)) for v in vertices(a)]
                      for a in faces.reps}
        self.endpoint = [max(w for a, pairs in self.roots.items() for v, w in pairs
                             if (faces.neighbors[v] & a).bit_count() == d) for d in (0, 1)]
        subsets = {}
        for row in data["cut"]:
            a, s, w = map(integer, row)
            require(a in faces.reps and w <= 0, "invalid forest rank multiplier")
            parts = [part for part in faces.parts[a] if part & s]
            require(len(parts) >= 2 and sum(parts) == s, "invalid component union")
            for p in faces.transports[a]:
                key = a, move(s, p)
                entry = len(parts) - 1, w
                require(subsets.setdefault(key, entry) == entry, "inconsistent rank weights")
        self.cuts = {}
        for (a, s), (rank, w) in subsets.items():
            self.cuts.setdefault(a, []).append((s, rank, w))

        # Conditional positive squares. Index a labelled layer by the orbit of (base, layer).
        small_group = list(isometries(3))
        self.types = {}
        self.squares = {}
        for a, sparse, multiplier in data["mom"]:
            require(0 <= integer(a) < 256 and min(move(a, p) for p in small_group) == a,
                    "noncanonical square base")
            require(integer(multiplier) >= 0, "negative square multiplier")
            require(isinstance(sparse, dict), "square coefficients must be an object")
            h = {layer_key(b): integer(value) for b, value in sparse.items()}
            self.squares.setdefault(a, []).append((multiplier, h))
        for a in self.squares:
            for b in range(256):
                if (a, b) in self.types:
                    continue
                for p in small_group:
                    key = move(a, p), move(b, p)
                    self.types[key] = a, b
        for a, squares in self.squares.items():
            for _, h in squares:
                require(all(self.types.get((a, b)) == (a, b) for b in h),
                        "noncanonical square coefficient")

    @lru_cache(maxsize=None)
    def side(self, a, overlap, pairs):
        normal = self.dimension - 4
        value = sum(w * (normal * ((overlap >> v) & 1) + (a & self.faces.neighbors[v]).bit_count() - 2)
                    for v, w in self.roots[a])
        for s, rank, w in self.cuts.get(a, ()):
            links = sum(pair & s == pair for pair in pairs)
            value += w * (normal * links - rank)
        return value

    @lru_cache(maxsize=None)
    def kernel(self, a, b, c):
        total = 0
        for multiplier, h in self.squares[a]:
            x, y = h.get(b, 0), h.get(c, 0)
            total += multiplier * (x*x + 2*(self.dimension - 4)*x*y + y*y)
        return total

    def moment(self, a, b, c):
        t = self.types.get((a, b))
        if t is None:
            return 0
        base, left = t
        right = self.types[a, c][1]
        return self.kernel(base, min(left, right), max(left, right))

    def score(self, mask, sides, three_faces):
        value = DENOMINATOR * mask.bit_count()
        value += sum(self.side(*side) for side in sides)
        if not self.squares:
            return MOMENT_SCALE * value
        moment = sum(self.moment(block[i], block[i ^ 1], block[i ^ 2])
                     for block in three_faces for i in range(4))
        return MOMENT_SCALE * value + moment


DENOMINATOR = 1_000_000
MOMENT_SCALE = 200


def bound(top, endpoint, endpoint_count, n):
    # For a global endpoint lying in a 4-face, its incident direction is in
    # that face with probability 4/n. There are ten facets per sampled 5-face.
    correction = 5 * endpoint_count * ((n-4)*endpoint[0] + 4*endpoint[1])
    return (n * (1 << (n-5)) * top + MOMENT_SCALE * correction,
            n * MOMENT_SCALE * DENOMINATOR)


def check_witness(steps, length, cycle):
    if len(steps) != length or any(c not in "012345678" for c in steps):
        return False
    path = [0]
    for c in steps:
        path.append(path[-1] ^ (1 << int(c)))
    if cycle:
        if path.pop() != path[0]:
            return False
    if len(set(path)) != len(path):
        return False
    return all(((x ^ path[j]).bit_count() == 1) ==
               (j == i + 1 or (cycle and i == 0 and j == len(path) - 1))
               for i, x in enumerate(path) for j in range(i+1, len(path)))


def verify_witness_average(steps, cycle, weights, faces, facets, ridges):
    """Independently slice the recorded nine-cube witness in every orientation."""
    point = 0
    occupied = {point}
    for step in steps:
        point ^= 1 << int(step)
        occupied.add(point)
    count = total_score = total_vertices = 0
    for axes in combinations(range(9), 5):
        fixed = [j for j in range(9) if j not in axes]
        layers = [0] * 16
        for v in occupied:
            inside = sum(((v >> j) & 1) << i for i, j in enumerate(axes))
            outside = sum(((v >> j) & 1) << i for i, j in enumerate(fixed))
            layers[outside] |= 1 << inside
        for mask in layers:
            sides = [faces.descriptor(base, other) for a, b in project(mask, facets)
                     for base, other in ((a, b), (b, a))]
            total_score += weights.score(mask, sides, project(mask, ridges))
            total_vertices += mask.bit_count()
            count += 1
    require(total_vertices * 16 == len(occupied) * count, "witness sampling density")
    ep = 0 if cycle else 2
    numerator, denominator = bound(total_score, [cap * count for cap in weights.endpoint], ep, 9)
    require(numerator >= denominator * len(occupied) * count, "witness violates averaging bound")


def test_invalid_weights(faces):
    cases = (("cut", [6, 6, 1], "invalid forest rank multiplier"),
             ("mom", [0, {}, -1], "negative square multiplier"),
             ("root", [6, 1, True], "expected integer"),
             ("cut", [6, 6, False], "expected integer"),
             ("root", [6, 1, 1.0], "expected integer"),
             ("mom", [0, {}, float("inf")], "expected integer"),
             ("mom", [0, {"0": True}, 1], "expected integer"),
             ("mom", [0, {"01": 1}, 1], "bad layer mask"))
    for field, row, message in cases:
        invalid = {"root": [], "cut": [], "mom": []}
        invalid[field] = [row]
        try:
            Weights(faces, invalid, 9)
        except ValueError as error:
            require(str(error) == message, f"unexpected invalid-weight control failure: {error}")
        else:
            raise ValueError(f"invalid {field} row accepted: {row!r}")


def check(weights_path=None, witnesses_path=None):
    folder = Path(__file__).resolve().parent
    w_file = Path(witnesses_path) if witnesses_path is not None else folder / "lower-witnesses.json"
    cert_file = Path(weights_path) if weights_path is not None else folder / "weights.json"
    witnesses = json.loads(w_file.read_text(encoding="utf-8"))
    for name, length in (("coil", 192), ("snake", 191)):
        require(check_witness(witnesses[name], length, name == "coil"), "invalid lower witness")
        broken = witnesses[name][0] + witnesses[name][0] + witnesses[name][2:]
        require(not check_witness(broken, length, name == "coil"), "repeated step accepted")
    data = json.loads(cert_file.read_text(encoding="utf-8"), parse_float=reject_float,
                      parse_constant=reject_float)
    faces = FourFaces()
    certificates = {(n, name): Weights(faces, data[str(n)][name], n)
                    for n in TARGETS for name in ("coil", "snake")}
    facets = list(sections(5, 1))
    ridges = list(sections(5, 2))
    test_invalid_weights(faces)
    for name in ("coil", "snake"):
        verify_witness_average(witnesses[name], name == "coil", certificates[9, name],
                               faces, facets, ridges)
    maxima = dict.fromkeys(certificates, -1)
    count = 0
    for mask, four_faces in faces.representatives(facets):
        sides = [faces.descriptor(base, other) for a, b in four_faces
                 for base, other in ((a, b), (b, a))]
        three_faces = project(mask, ridges)
        for key, weights in certificates.items():
            maxima[key] = max(maxima[key], weights.score(mask, sides, three_faces))
        count += 1
    require(count == 20594, "incomplete five-face census")
    require(len(faces.representative) == 14911 and len(faces.reps) == 102, "four-face census")
    print("Five-face linear forest orbits:", count)
    for (n, name), weights in certificates.items():
        ep = 2 if name == "snake" else 0
        num, den = bound(maxima[n, name], weights.endpoint, ep, n)
        edges = num//den - 1 if ep else 2*(num//(2*den))
        print(n, name, "maximum score", maxima[n, name], "endpoint caps", weights.endpoint,
              "vertex bound", f"{num}/{den}", "edge bound", edges)
        target = TARGETS[n][ep // 2]
        require(16 * (n - 3) <= target and edges <= target, "certificate misses target")
        # Without weights a 5-face checkerboard alone attains sixteen vertices.
        control_num, control_den = bound(16*MOMENT_SCALE*DENOMINATOR, [0, 0], ep, n)
        require(control_num//control_den - 1 > target, "zero-weight control missed")

    require(linear_forest(139, neighbors(3)), "legal path rejected")
    require(not linear_forest(15, neighbors(3)), "square accepted")
    require(not linear_forest(23, neighbors(3)), "claw accepted")
    checkerboard = sum(1 << v for v in range(32) if v.bit_count() % 2 == 0)
    require(linear_forest(checkerboard, neighbors(5)), "checkerboard control")
    print("Both lower witnesses and negative controls passed.")


def reject_float(value):
    raise ValueError(f"noninteger certificate coefficient: {value}")


TARGETS = {9: (222, 225), 10: (452, 456), 11: (912, 917),
           12: (1838, 1844), 13: (3698, 3706)}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Verify hypercube five-face linear-forest certificates.")
    parser.add_argument("--weights", help="path to weights.json")
    parser.add_argument("--witnesses", help="path to lower-witnesses.json")
    args = parser.parse_args()
    check(weights_path=args.weights, witnesses_path=args.witnesses)
