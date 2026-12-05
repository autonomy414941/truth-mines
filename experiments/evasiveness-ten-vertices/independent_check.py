"""Independently verify the ten-vertex graph-complex certificates."""

import json
import os
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from math import isqrt


N = 10
VERTICES = tuple(range(N))
EDGES = tuple(combinations(VERTICES, 2))
EDGE_INDEX = {edge: index for index, edge in enumerate(EDGES)}
COMPLETE = (1 << len(EDGES)) - 1
DIGITS = "0123456789"


class CheckError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckError(message)


def array(value, label, length=None):
    require(isinstance(value, list), f"{label} must be an array")
    if length is not None:
        require(len(value) == length, f"{label} must have {length} entries")
    return value


def obj(value, label):
    require(isinstance(value, dict), f"{label} must be an object")
    return value


def index(value, limit, label):
    require(type(value) is int and 0 <= value < limit, f"invalid {label}: {value!r}")
    return value


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bitmask(indices):
    mask = 0
    for i in indices:
        mask |= 1 << i
    return mask


def graph(text):
    require(isinstance(text, str), "graph representative must be a string")
    mask = 0
    for edge in text.split():
        require(len(edge) == 2 and all(c in DIGITS for c in edge) and edge[0] < edge[1],
                f"invalid edge token: {edge!r}")
        a, b = map(int, edge)
        bit = 1 << EDGE_INDEX[a, b]
        require(not mask & bit, f"duplicate edge token: {edge!r}")
        mask |= bit
    return mask


def permutation(text):
    require(isinstance(text, str) and len(text) == N and set(text) == set(DIGITS),
            f"invalid permutation: {text!r}")
    return tuple(map(int, text))


def permutations_in(value, label):
    return tuple(permutation(text) for text in array(value, label))


def edge_action(perm, i):
    a, b = EDGES[i]
    return EDGE_INDEX[tuple(sorted((perm[a], perm[b])))]


@lru_cache(maxsize=4096)
def edge_images(perm):
    return tuple(edge_action(perm, i) for i in range(len(EDGES)))


def relabel(mask, perm):
    images = edge_images(perm)
    return bitmask(images[i] for i in bits(mask))


def circulant(*steps):
    return bitmask(i for i, (a, b) in enumerate(EDGES)
                   if (b - a) % N in steps or (a - b) % N in steps)


TWO_K5 = circulant(2, 4)
K55 = circulant(1, 3, 5)


def adjacency(*masks):
    matrix = [[0] * N for _ in VERTICES]
    for color, mask in enumerate(masks, 1):
        for i in bits(mask):
            a, b = EDGES[i]
            matrix[a][b] = matrix[b][a] = color
    return matrix


def vertex_profiles(matrix):
    return [tuple(sorted(row)) for row in matrix]


def isomorphisms(source, target):
    source_profiles = vertex_profiles(source)
    target_profiles = vertex_profiles(target)
    domains = [[v for v in VERTICES if target_profiles[v] == profile]
               for profile in source_profiles]
    order = sorted(VERTICES, key=lambda v: len(domains[v]))
    mapping = [-1] * N

    def visit(depth, used):
        if depth == N:
            yield tuple(mapping)
            return
        u = order[depth]
        for v in domains[u]:
            if used & (1 << v):
                continue
            if all(source[u][w] == target[v][mapping[w]] for w in order[:depth]):
                mapping[u] = v
                yield from visit(depth + 1, used | (1 << v))

    yield from visit(0, 0)


class Classes:
    def __init__(self, entries):
        self.representatives = [graph(text) for text in array(entries, "classes")]
        self.by_profile = defaultdict(list)
        for i, mask in enumerate(self.representatives):
            matrix = adjacency(mask)
            bucket = self.by_profile[tuple(sorted(vertex_profiles(matrix)))]
            for j, other in bucket:
                require(next(isomorphisms(matrix, other), None) is None,
                        f"classes {j} and {i} have isomorphic representatives")
            bucket.append((i, matrix))
        self.empty = self.find(0)
        self.complete = self.find(COMPLETE)

    def find(self, mask):
        matrix = adjacency(mask)
        profile = tuple(sorted(vertex_profiles(matrix)))
        for i, other in self.by_profile.get(profile, ()):
            if next(isomorphisms(matrix, other), None) is not None:
                return i
        raise CheckError(f"missing class for graph with edges {[EDGES[i] for i in bits(mask)]}")

    def class_index(self, value):
        return index(value, len(self.representatives), "class index")

    def match(self, term, mask, label):
        class_number, perm = array(term, label, 2)
        class_number = self.class_index(class_number)
        image = relabel(mask, permutation(perm))
        require(image == self.representatives[class_number], f"{label} has an incorrect image")
        return class_number


def compose(left, right):
    return tuple(left[v] for v in right)


def inverse(perm):
    result = [0] * N
    for i, v in enumerate(perm):
        result[v] = i
    return tuple(result)


@lru_cache(maxsize=128)
def generated(generators):
    group = {VERTICES}
    pending = [VERTICES]
    for current in pending:
        for generator in generators:
            product = compose(generator, current)
            if product not in group:
                group.add(product)
                pending.append(product)
    return frozenset(group)


def normalises(perm, generators, subgroup):
    inv = inverse(perm)
    return all(compose(perm, compose(g, inv)) in subgroup for g in generators)


def prime(value):
    return (type(value) is int and value >= 2
            and all(value % d for d in range(2, isqrt(value) + 1)))


def power_of_prime(order, p):
    if not prime(p):
        return False
    while order % p == 0:
        order //= p
    return order == 1


def pair_orbits(generators):
    images = [edge_images(perm) for perm in generators]
    unseen = set(range(len(EDGES)))
    orbits = []
    for i in range(len(EDGES)):
        if i not in unseen:
            continue
        unseen.remove(i)
        orbit = [i]
        for point in orbit:
            for image in images:
                other = image[point]
                if other in unseen:
                    unseen.remove(other)
                    orbit.append(other)
        # Disjoint orbits sort lexicographically by their least edge.
        orbits.append(bitmask(orbit))
    return tuple(orbits)


def check_rule(raw, generators, members, label):
    rule = obj(raw, label)
    modulus, p = rule["q"], rule["prime"]
    require(type(modulus) is int and (modulus == 0 or prime(modulus)),
            f"{label} has an invalid modulus")
    normal_generators = permutations_in(rule["normal"], f"{label} normal")
    element = permutation(rule["element"])
    normal = generated(normal_generators)
    if type(p) is int and p == 1:
        require(len(normal) == 1, f"{label} requires a trivial N")
    else:
        require(power_of_prime(len(normal), p), f"{label} has the wrong order for N")
    require(normalises(element, normal_generators, normal),
            f"{label} element does not normalise N")

    extension_generators = normal_generators + (element,)
    extension = generated(extension_generators)
    if modulus == 0:
        require(all(normalises(g, normal_generators, normal) for g in generators),
                f"{label} some group generator does not normalise N")
        require(all(g in extension for g in generators),
                f"{label} some group generator does not lie in the extension")
    else:
        subgroup = permutations_in(rule["subgroup"], f"{label} subgroup")
        require(all(normalises(g, normal_generators, normal) for g in subgroup),
                f"{label} some subgroup generator does not normalise N")
        require(all(g in extension for g in subgroup),
                f"{label} some subgroup generator does not lie in H")
        require(all(normalises(g, extension_generators, extension) for g in generators),
                f"{label} some group generator does not normalise H")
        require(extension <= members, f"{label} H is not contained in G")
        require(power_of_prime(len(members) // len(extension), modulus),
                f"{label} has the wrong index for H")
    return modulus


@dataclass
class Group:
    order: int
    orbits: tuple
    moduli: frozenset


def check_group(raw, number):
    label = f"group {number}"
    group = obj(raw, label)
    generators = permutations_in(group["generators"], f"{label} generators")
    members = generated(generators)
    moduli = frozenset(check_rule(rule, generators, members, f"{label} rule {i}")
                       for i, rule in enumerate(array(group["rules"], f"{label} rules")))
    if 0 in moduli:
        moduli = frozenset((0,))
    return Group(len(members), pair_orbits(generators), moduli)


@dataclass
class State:
    group: Group
    base: int
    free: tuple

    def graph_of(self, mask):
        edges = self.base
        for i in bits(mask):
            edges |= self.free[i]
        return edges


def check_state(raw, groups, label):
    group = groups[index(raw["group"], len(groups), f"{label} group index")]
    state, edge = raw["state"], raw["edge"]
    if state == "root":
        require(edge is None, f"{label} root must have a null edge")
        return State(group, 0, group.orbits)
    require(state in ("link", "deletion"), f"{label} has an invalid state")
    a, b = array(edge, f"{label} edge", 2)
    a = index(a, N, f"{label} edge endpoint")
    b = index(b, N, f"{label} edge endpoint")
    require(a < b, f"{label} edge endpoints must be increasing")
    removed = 1 << EDGE_INDEX[a, b]
    require(removed in group.orbits, f"{label} edge is not fixed by its group")
    return State(group, removed if state == "link" else 0,
                 tuple(orbit for orbit in group.orbits if orbit != removed))


def check_equation(raw, groups, classes, number):
    label = f"equation {number}"
    equation = obj(raw, label)
    state = check_state(equation, groups, label)
    terms = array(equation["terms"], f"{label} terms", 1 << len(state.free))
    coefficients = Counter()
    for s, term in enumerate(terms):
        c = classes.match(term, state.graph_of(s), f"{label} term {s}")
        coefficients[c] += (-1) ** s.bit_count()
    return [LinearEquation.from_coefficients(coefficients, q) for q in state.group.moduli]


def boundary(mask):
    return {mask ^ (1 << i): (-1) ** j for j, i in enumerate(bits(mask))}


def masks_of_size(n, k):
    return (bitmask(indices) for indices in combinations(range(n), k))


def rank(columns, p):
    pivots = {}
    for column in columns:
        vector = {i: a % p for i, a in column.items() if a % p}
        while vector:
            pivot = min(vector)
            value = vector[pivot]
            if pivot not in pivots:
                scale = pow(value, -1, p)
                pivots[pivot] = {i: a * scale % p for i, a in vector.items()}
                break
            for i, a in pivots[pivot].items():
                remainder = (vector.get(i, 0) - value * a) % p
                if remainder:
                    vector[i] = remainder
                else:
                    vector.pop(i, None)
    return len(pivots)


def homology_terms(raw, size, state, classes, label):
    masks, class_numbers = set(), set()
    for i, term in enumerate(array(raw, label)):
        term_label = f"{label} term {i}"
        mask, class_number, perm = array(term, term_label, 3)
        mask = index(mask, 1 << len(state.free), f"{term_label} mask")
        require(mask.bit_count() == size, f"{term_label} has the wrong size")
        class_numbers.add(classes.match([class_number, perm], state.graph_of(mask), term_label))
        masks.add(mask)
    return masks, class_numbers


def check_homology(raw, groups, classes, number):
    label = f"homology entry {number}"
    entry = obj(raw, label)
    state = check_state(entry, groups, label)
    p = entry["prime"]
    require(state.group.order > 1 and power_of_prime(state.group.order, p),
            f"{label} has the wrong prime or group order")
    k = index(entry["size"], len(state.free) + 1, f"{label} size")
    inside, inside_classes = homology_terms(entry["inside"], k, state, classes,
                                            f"{label} inside")
    outside, outside_classes = homology_terms(entry["outside"], k + 1, state, classes,
                                               f"{label} outside")
    boundaries = [boundary(mask) for mask in masks_of_size(len(state.free), k + 1)
                  if mask not in outside]
    cycles = len(inside) - rank((boundary(mask) for mask in inside), p)
    # Allowed boundaries are cycles. Those supported inside form the kernel
    # of projection onto the coordinates outside the inside support.
    projection = ({i: a for i, a in column.items() if i not in inside}
                  for column in boundaries)
    supported_boundaries = rank(boundaries, p) - rank(projection, p)
    require(cycles > supported_boundaries,
            f"{label} has no claimed witness (cycles {cycles}, boundaries {supported_boundaries})")
    if state.base:
        inside_classes.add(classes.find(state.base))
    return bitmask(outside_classes), bitmask(inside_classes)


def check_cover(raw, classes, number):
    label = f"cover {number}"
    big, small, perm = array(raw, label, 3)
    big = classes.class_index(big)
    small = classes.class_index(small)
    require(not relabel(classes.representatives[small], permutation(perm))
            & ~classes.representatives[big], f"{label} is not a subgraph witness")
    return 1 << small, 1 << big


def check_values(raw, classes, label):
    result = []
    for i, entry in enumerate(array(raw, label)):
        c, value = array(entry, f"{label} entry {i}", 2)
        result.append((classes.class_index(c), index(value, 2, f"{label} value")))
    return result


@dataclass
class LinearEquation:
    target: int
    modulus: int
    groups: tuple
    variables: int

    @classmethod
    def from_coefficients(cls, coefficients, modulus):
        weights = defaultdict(lambda: [0, 0])
        target = 0
        for variable, coefficient in coefficients.items():
            if modulus:
                coefficient %= modulus
                if 2 * coefficient > modulus:
                    coefficient -= modulus
            if coefficient > 0:
                weights[coefficient][0] |= 1 << variable
            elif coefficient < 0:
                weight = -coefficient
                weights[weight][1] |= 1 << variable
                target += weight
        # A negative term -w*x is w*(1-x) - w.
        groups = tuple((weight, positive, negative)
                       for weight, (positive, negative) in weights.items())
        variables = 0
        for _, pos, neg in groups:
            variables |= pos | neg
        return cls(target, modulus, groups, variables)

    def feasible(self, low, high):
        if self.modulus:
            return low + (self.target - low) % self.modulus <= high
        return low <= self.target <= high

    def propagate(self, ones, zeros, unknown):
        low = 0
        high = 0
        for weight, pos, neg in self.groups:
            low += weight * ((pos & ones).bit_count() + (neg & zeros).bit_count())
            high += weight * ((pos & ~zeros).bit_count() + (neg & ~ones).bit_count())
        if not self.feasible(low, high):
            return None
        add_ones, add_zeros = 0, 0
        if self.variables & unknown:
            for weight, pos, neg in self.groups:
                if not self.feasible(low + weight, high):
                    add_ones |= neg & unknown
                    add_zeros |= pos & unknown
                if not self.feasible(low, high - weight):
                    add_ones |= pos & unknown
                    add_zeros |= neg & unknown
        return add_ones, add_zeros


class System:
    def __init__(self, count, fixed, clauses, equations):
        self.all_variables = (1 << count) - 1
        self.fixed = fixed
        self.clauses = [(pos, neg) for pos, neg in clauses if not pos & neg]
        self.equations = equations
        score = [0.0] * count
        supports = [pos | neg for pos, neg in self.clauses]
        supports.extend(equation.variables for equation in self.equations)
        for support in supports:
            for i in bits(support):
                score[i] += 1 / support.bit_count()
        self.branch_order = [1 << i for i in sorted(range(count), key=score.__getitem__,
                                                    reverse=True)]

    def propagate(self, ones, zeros):
        while not ones & zeros:
            unknown = self.all_variables & ~(ones | zeros)
            add_ones, add_zeros = 0, 0
            for pos, neg in self.clauses:
                if pos & ones or neg & zeros:
                    continue
                choices = (pos | neg) & unknown
                if not choices:
                    return None
                if not choices & (choices - 1):
                    add_ones |= pos & choices
                    add_zeros |= neg & choices
            for equation in self.equations:
                forced = equation.propagate(ones, zeros, unknown)
                if forced is None:
                    return None
                pos, neg = forced
                add_ones |= pos
                add_zeros |= neg
            if not (add_ones | add_zeros):
                return ones, zeros
            ones |= add_ones
            zeros |= add_zeros
        return None

    def solutions(self, extra=()):
        fixed = self.fixed + list(extra)
        ones = bitmask(i for i, value in fixed if value == 1)
        zeros = bitmask(i for i, value in fixed if value == 0)

        def visit(ones, zeros):
            assignment = self.propagate(ones, zeros)
            if assignment is None:
                return
            ones, zeros = assignment
            unknown = self.all_variables & ~(ones | zeros)
            if not unknown:
                yield ones
                return
            choice = next(bit for bit in self.branch_order if bit & unknown)
            yield from visit(ones | choice, zeros)
            yield from visit(ones, zeros | choice)

        yield from visit(ones, zeros)


def check_certificate(raw, kind):
    certificate = obj(raw, "certificate")
    require(type(certificate["n"]) is int and certificate["n"] == N, "n must be 10")
    classes = Classes(certificate["classes"])
    groups = [check_group(group, i)
              for i, group in enumerate(array(certificate["groups"], "groups"))]
    equation_entries = array(certificate["equations"], "equations")
    equations = [equation for i, entry in enumerate(equation_entries)
                 for equation in check_equation(entry, groups, classes, i)]
    covers = [check_cover(cover, classes, i)
              for i, cover in enumerate(array(certificate["covers"], "covers"))]
    clauses = [check_homology(entry, groups, classes, i)
               for i, entry in enumerate(array(certificate.get("homology", []), "homology"))]
    assumptions = check_values(certificate.get("assume", []), classes, "assume")
    forced = check_values(certificate.get("forced", []), classes, "forced")
    fixed = [(classes.empty, 1), (classes.complete, 0)] + assumptions
    system = System(len(classes.representatives), fixed, covers + clauses, equations)

    if kind in ("level-one-ten", "two-k5-core"):
        require(not assumptions and not clauses,
                "this certificate must have no assumed values and no homology entries")

    if kind == "two-k5-core":
        require(len(equation_entries) == 4 and len(covers) == 7,
                f"expected 4 equations and 7 covers, got {len(equation_entries)} and {len(covers)}")
        orders = sorted(groups[entry["group"]].order for entry in equation_entries)
        require(orders == [56, 80, 100, 192],
                f"expected equations of groups of order 56, 80, 100 and 192, got {orders}")
        expected = [(classes.find(TWO_K5), 1), (classes.find(K55), 0)]
        require(sorted(forced) == sorted(expected), "forced claims must be 2K5=1 and K5,5=0")

    for c, value in forced:
        require(next(system.solutions([(c, 1 - value)]), None) is None,
                f"class {c} can take {1 - value}, contradicting the forced value {value}")

    if kind == "level-one-ten":
        count = 0
        always_one, always_zero = system.all_variables, system.all_variables
        for solution in system.solutions():
            count += 1
            always_one &= solution
            always_zero &= system.all_variables ^ solution
        ones, zeros = always_one.bit_count(), always_zero.bit_count()
        require((count, ones, zeros) == (650, 61, 61),
                f"expected 650 solutions and 61/61 constant classes, got {count} and {ones}/{zeros}")
        require(always_one & (1 << classes.find(TWO_K5)), "2K5 is not always 1")
        require(always_zero & (1 << classes.find(K55)), "K5,5 is not always 0")
        return (f"{count} solutions, {ones + zeros} constant classes "
                f"({ones} ones, {zeros} zeros), 2K5=1 and K5,5=0")

    if kind == "two-k5-core":
        return "4 equations, 7 covers, both opposite values infeasible for 2K5=1 and K5,5=0"

    expected_assumptions = {
        "refutation-g13-face": [(circulant(1, 3), 1)],
        "refutation-column-c": [(circulant(1, 3), 0), (circulant(1, 2), 0)],
        "refutation-column-c-star": [(circulant(1, 2, 5), 1), (circulant(2, 4, 5), 1)],
    }
    expected = [(classes.find(mask), value) for mask, value in expected_assumptions[kind]]
    require(sorted(assumptions) == sorted(expected), "unexpected assumed classes or values")
    require(next(system.solutions(), None) is None, "expected no solutions, found a solution")
    return f"0 solutions with {len(assumptions)} verified assumptions"


def from_cycles(*cycles):
    result = list(VERTICES)
    for cycle in cycles:
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            result[a] = b
    return tuple(result)


def check_gamma():
    generators = (
        from_cycles((1, 3, 5, 7, 9), (2, 4, 6, 8, 0)),
        from_cycles((1, 2, 9, 8), (3, 6, 7, 4), (5, 0)),
    )
    order = len(generated(generators))
    require(order == 20, f"Gamma has order {order}, expected 20")
    orbits = pair_orbits(generators)
    sizes = sorted(orbit.bit_count() for orbit in orbits)
    require(sizes == [5, 10, 10, 20], f"Gamma has incorrect pair orbit sizes: {sizes}")
    require(circulant(1, 3) in orbits, "G_1,3 is not a Gamma orbit")
    require(circulant(5) in orbits, "G_5 is not a Gamma orbit")
    for step in (2, 4):
        mask = circulant(step)
        require(any(mask & orbit not in (0, orbit) for orbit in orbits),
                f"G_{step} is a union of Gamma orbits")

    colored = adjacency(circulant(2), circulant(5))
    count = 0
    for perm in isomorphisms(colored, colored):
        count += 1
        require(relabel(circulant(1), perm) == circulant(1),
                f"joint automorphism does not preserve G_1: {perm}")
    require(count == 20, f"expected 20 joint automorphisms of G_2 and G_5, got {count}")


def main():
    folder = os.path.dirname(__file__)
    kinds = ("level-one-ten", "two-k5-core", "refutation-g13-face",
             "refutation-column-c", "refutation-column-c-star")
    for kind in kinds:
        filename = f"{kind}.json"
        try:
            with open(os.path.join(folder, filename), encoding="utf-8") as stream:
                certificate = json.load(stream)
            summary = check_certificate(certificate, kind)
        except (CheckError, OSError, ValueError, KeyError) as error:
            print(f"FAIL: {filename}: {error}")
            return 1
        print(f"{filename}: {summary}")
    try:
        check_gamma()
    except CheckError as error:
        print(f"FAIL: {error}")
        return 1
    print("OK: five certificates and all Gamma checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
