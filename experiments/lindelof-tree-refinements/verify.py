"""Exact finite incidence checks accompanying the infinite topological proofs."""

from itertools import combinations, product


def require(statement, message):
    if not statement:
        raise ArithmeticError(message)


def cone(word, labels):
    return frozenset(label for label in labels if label.startswith(word))


def verify_tree_geometry():
    labels = tuple("".join(bits) for bits in product("01", repeat=8))
    levels_checked = 0
    for stems in product(("", "00", "1"), repeat=3):
        root, left, right = stems
        parents = (root + "0" + left, root + "1" + right)
        leaves = tuple(parent + letter for parent in parents for letter in "01")
        first = frozenset.union(*(cone(parent, labels) for parent in parents))
        second = frozenset.union(*(cone(leaf, labels) for leaf in leaves))
        components = tuple(cone(leaf, labels) for leaf in leaves)
        require(first & second == frozenset.union(*components), "nested cone incidence")
        require(all(components) and sum(map(len, components)) == len(second),
                "distinct full cones partition the intersection")
        for positions in product((0, 1), repeat=4):
            transversal = {sorted(part)[pos] for part, pos in zip(components, positions)}
            require(all(len(transversal & part) == 1 for part in components),
                    "a cone isolates each selected label")
        levels_checked += 1

    shell_profiles = 0
    for length in range(3, 8):
        for disagreements in combinations(range(8), length):
            cuts = (0,) + tuple(pos + 1 for pos in disagreements)
            siblings = tuple(cone("0" * pos + "1", labels) for pos in disagreements)
            for index, sibling in enumerate(siblings):
                shell = cone("0" * cuts[index], labels) - cone("0" * cuts[index + 1], labels)
                require(sibling and sibling <= shell, "disagreement cut protects whole sibling")
            shell_profiles += 1

    require(cone("01", labels) & cone("0", labels), "control: comparable cones overlap")
    bad_shell = cone("0", labels) - cone("00", labels)
    require(not any(cone("0" * pos + "1", labels) <= bad_shell for pos in (0, 2, 5)),
            "control: arbitrary cuts can miss every chosen sibling")
    return levels_checked, shell_profiles


def verify_compatibility_complexes(vertices=4):
    """Boolean signatures stand for infinite pattern cells of an independent family."""
    patterns = range(1 << vertices)
    singleton_faces = {0, *(1 << i for i in range(vertices))}
    optional = sorted(set(patterns) - singleton_faces)
    positive = {mask: frozenset(word for word in patterns if word & mask == mask)
                for mask in patterns}
    checked = 0
    for faces_code in range(1 << len(optional)):
        faces = singleton_faces | {mask for i, mask in enumerate(optional) if faces_code >> i & 1}
        if any(mask ^ (1 << i) not in faces for mask in faces
               for i in range(vertices) if mask >> i & 1):
            continue
        common = set(patterns)
        for nonface in set(patterns) - faces:
            common.difference_update(positive[nonface])
        realized = {mask for mask in patterns if common & positive[mask]}
        require(realized == faces, "filter compatibility must recover every face")
        checked += 1
    require(checked == 114, "four-vertex labeled simplicial-complex count")
    triangle_boundary = {word for word in range(8) if word != 7}
    require(all(triangle_boundary & positive[pair] for pair in (3, 5, 6))
            and not triangle_boundary & positive[7], "control: pairwise tests miss triple conflict")
    return checked


def verify_crown():
    order = 7
    edges = {(i, j) for i in range(order) for j in range(order) if i != j}
    positive = [{edge for edge in edges if edge[0] == i} for i in range(order)]
    negative = [{edge for edge in edges if edge[1] == j} for j in range(order)]
    for i, j in product(range(order), repeat=2):
        require(bool(positive[i] & negative[j]) == (i != j), "crown incidence")
        if i != j:
            require(positive[j].isdisjoint(negative[j]) and positive[i] != positive[j],
                    "a diagonal separator distinguishes different indices")
    colliding = positive.copy()
    colliding[0] = colliding[1]
    require(colliding[0].isdisjoint(negative[1]), "control: a repeated witness loses an edge")
    return order ** 2


def verify_tagged_intersections():
    fiber_size = 4
    shell_count = 4
    tags = (0, 1, 2, 3)

    def lifted(cut, subset):
        return ({("fiber", point) for point in subset}
                | {("shell", i) for i in range(cut, shell_count) if tags[i] in subset})

    sub = [frozenset(i for i in range(fiber_size) if mask >> i & 1)
           for mask in range(1 << fiber_size)]
    neighborhoods = list(product(range(shell_count + 1), sub))
    for (a, u), (b, v) in product(neighborhoods, repeat=2):
        require(lifted(a, u) & lifted(b, v) == lifted(max(a, b), u & v),
                "exact tagged intersection")
    for tag in tags:
        require(lifted(tag + 1, {tag}) == {("fiber", tag)}, "cut past the point's only tag")
    require(lifted(0, {1}) != {("fiber", 1)}, "control: failing to cut can leave a shell")
    return len(neighborhoods) ** 2


if __name__ == "__main__":
    trees, profiles = verify_tree_geometry()
    complexes = verify_compatibility_complexes()
    tagged = verify_tagged_intersections()
    crown = verify_crown()
    print(f"PASS: {trees} tree diagrams, {profiles} ladder profiles, "
          f"{complexes} labeled complexes, {tagged} tagged intersections, {crown} crown incidences, negative controls")
