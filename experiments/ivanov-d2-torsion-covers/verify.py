"""Check the permutation witness and Ivanov's integral vertex chain over Z."""

from collections import Counter
from itertools import product


IDENTITY = (1, 0, 0, 1)
X = (1, 0, 0, 2)
Y = (2, 0, 0, 2)
B = (0, 1, 2, 1)
UNIPOTENT = (1, 1, 0, 1)
# Uppercase letters denote inverses.
RELATOR = "uuhUHUhuuHHUHUh"
# The group-ring coefficient of the relator disk in Lemma 3.1.
CHAIN = (
    ("", 1),
    ("huHuh", -1),
    ("huHuhu", -1),
    ("uHu", -1),
    ("hhu", -1),
    ("uhuhh", -1),
    ("huHH", -1),
    ("uHH", -1),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return ((a * e + b * g) % 3, (a * f + b * h) % 3,
            (c * e + d * g) % 3, (c * f + d * h) % 3)


def inverse(matrix):
    a, b, c, d = matrix
    determinant = (a * d - b * c) % 3
    require(determinant != 0, "matrix must be invertible")
    # A nonzero element of F_3 is its own inverse.
    return tuple(determinant * entry % 3 for entry in (d, -b, -c, a))


def elements():
    return sorted((a, b, c, d) for a, b, c, d in product(range(3), repeat=4)
                  if (a * d - b * c) % 3)


def orbit(start, generators):
    seen = {start}
    queue = [start]
    for point in queue:
        for move in generators:
            target = move(point)
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def verify_involutions(group):
    require(len(group) == 48, "wrong group order")
    involutions = {g for g in group if g != IDENTITY and multiply(g, g) == IDENTITY}
    reflections = {multiply(multiply(g, X), inverse(g)) for g in group}
    require(len(reflections) == 12 and Y not in reflections, "wrong reflection class")
    require(involutions == reflections | {Y}, "unclassified involution")
    require(all(multiply(g, Y) == multiply(Y, g) for g in group),
            "the central involution is not central")


def coset_action(group, subgroup):
    require(IDENTITY in subgroup and all(multiply(a, b) in subgroup
                                        for a in subgroup for b in subgroup),
            "invalid subgroup")
    representatives = []
    index = {}
    for g in group:
        if g not in index:
            coset_index = len(representatives)
            representatives.append(g)
            for d in subgroup:
                gd = multiply(g, d)
                require(gd not in index, "cosets overlap")
                index[gd] = coset_index
    require(len(index) == len(group), "cosets do not cover the group")

    def permutation(matrix):
        return tuple(index[multiply(matrix, g)] for g in representatives)

    return permutation, index[IDENTITY]


def pairs(permutation):
    require(all(i != j and permutation[j] == i for i, j in enumerate(permutation)),
            "edge element is not a fixed-point-free involution")
    return [(i, j) for i, j in enumerate(permutation) if i < j]


def verify_action(act, group, base, stable_letter):
    domain = range(16)
    require(sorted(stable_letter) == list(domain), "invalid stable-letter permutation")
    x, y, b = act(X), act(Y), act(B)
    require(len(pairs(x)) == len(pairs(y)) == 8, "wrong number of edge orbits")
    require(all(stable_letter[y[i]] == x[stable_letter[i]] for i in domain),
            "stable-letter relation fails")
    require(orbit(base, [lambda i: b[i], lambda i: x[i]]) == set(domain),
            "vertex group is not transitive")
    require({g for g in group if act(g)[base] == base} ==
            {IDENTITY, UNIPOTENT, multiply(UNIPOTENT, UNIPOTENT)}, "wrong stabilizer")


def trace_word(word, start=IDENTITY):
    """Trace the word in the Cayley graph, with positive oriented h and u edges."""
    matrices = {"h": B, "u": X}
    coefficients = Counter()
    point = start
    for letter in word:
        generator = letter.lower()
        matrix = matrices[generator]
        if letter.islower():
            coefficients[point, generator] += 1
            point = multiply(point, matrix)
        else:
            point = multiply(point, inverse(matrix))
            coefficients[point, generator] -= 1
    return point, coefficients


def verify_boundary(chain):
    target_end, target = trace_word("h" * 6)
    require(target_end == IDENTITY and len(target) == 6, "wrong target loop")
    boundary = Counter()
    for word, weight in chain:
        face_start, _ = trace_word(word)
        face_end, edges = trace_word(RELATOR, face_start)
        require(face_end == face_start, "relator does not close")
        for edge, coefficient in edges.items():
            boundary[edge] += weight * coefficient
    require(boundary == target, "integral chain has the wrong boundary")


def rejects(operation, message):
    try:
        operation()
    except ValueError as exc:
        require(str(exc) == message, f"negative control failed for the wrong reason: {exc}")
    else:
        raise ValueError(f"negative control was accepted: {message}")


def main():
    group = elements()
    verify_involutions(group)
    b3 = multiply(multiply(B, B), B)
    require(b3 == Y and B != Y, "wrong image of h^3")
    require(orbit(IDENTITY, [lambda g: multiply(g, B), lambda g: multiply(g, X)])
            == set(group), "h and u do not generate the vertex quotient")
    subgroup = {IDENTITY, UNIPOTENT, multiply(UNIPOTENT, UNIPOTENT)}
    require(len(subgroup) == 3, "wrong unipotent subgroup order")
    act, base = coset_action(group, subgroup)
    stable_letter = [-1] * 16
    for (i, j), (k, l) in zip(pairs(act(Y)), pairs(act(X)), strict=True):
        stable_letter[i] = k
        stable_letter[j] = l
    verify_action(act, group, base, stable_letter)
    verify_boundary(CHAIN)

    broken = [stable_letter[1], stable_letter[0], *stable_letter[2:]]
    rejects(lambda: verify_action(act, group, base, broken), "stable-letter relation fails")
    even_action, _ = coset_action(group, {IDENTITY, X})
    rejects(lambda: pairs(even_action(X)), "edge element is not a fixed-point-free involution")
    rejects(lambda: verify_boundary(CHAIN[1:]), "integral chain has the wrong boundary")
    print("Verified the 16-sheeted action, eight edge orbits, and the integral h^6 boundary.")
    print("Rejected all three negative controls.")


if __name__ == "__main__":
    main()
