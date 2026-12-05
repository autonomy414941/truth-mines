"""Check the integral witnesses by elimination on binary parity checks."""

from collections import Counter
from itertools import combinations, permutations


def require(condition, context):
    if not condition:
        raise ValueError(context)


def subsets(vertices):
    ordered = sorted(vertices)
    return [frozenset(s) for k in range(len(ordered) + 1)
            for s in combinations(ordered, k)]


def facets(faces):
    return [f for f in faces if not any(f < e for e in faces)]


def components(vertices, faces):
    unseen = set(vertices)
    parts = []
    while unseen:
        part = {unseen.pop()}
        while True:
            added = {j for j in unseen if any({i, j} in faces for i in part)}
            if not added:
                break
            part.update(added)
            unseen.difference_update(added)
        parts.append(frozenset(part))
    return parts


def basis(words):
    pivots = {}
    for x in words:
        while x:
            bit = x.bit_length()
            if bit not in pivots:
                pivots[bit] = x
                break
            x ^= pivots[bit]
    return list(pivots.values())


def local_relations(forms, face):
    """An ambient parity word is a relation if its linear form vanishes."""
    pivots = {}
    relations = []
    for vertex in sorted(face):
        for position, form in enumerate(forms[vertex]):
            word = 1 << (2 * vertex + position)
            while form and form.bit_length() in pivots:
                old_form, old_word = pivots[form.bit_length()]
                form ^= old_form
                word ^= old_word
            if form:
                pivots[form.bit_length()] = (form, word)
            else:
                relations.append(word)
    return relations


def profiles(forms, faces, sets):
    checks = basis(word for face in facets(faces)
                   for word in local_relations(forms, face))
    source, fitted = {}, {}
    for s in sets:
        source[s] = len(basis(form for i in s for form in forms[i]))
        mask = sum(3 << (2 * i) for i in s)
        outside_rank = len(basis(word & ~mask for word in checks))
        fitted[s] = 2 * len(s) - len(checks) + outside_rank
    return source, fitted


def boundary(vertices, puncture):
    return {s for s in subsets(vertices) if s != vertices
            and (puncture is None or s != vertices - {puncture})}


def witnesses(vertices, faces):
    eligible = sorted(i for i in vertices if vertices - {i} not in faces)
    for u, v in combinations(eligible, 2):
        if {u, v} in faces:
            quotient = {frozenset(u if i == v else i for i in s)
                        for s in faces}
            result = witnesses(vertices - {v}, quotient)
            for source in result:
                source[v] = source[u]
            return result
    require(len(eligible) <= 1, "terminal co-singletons")
    puncture = eligible[0] if eligible else None
    require(faces == boundary(vertices, puncture), "terminal face set")
    ordinary = sorted(vertices - set(eligible))
    if len(vertices) == 3:
        # Put the exceptional opposite vertex in the middle of a path.
        i, j, k = sorted(vertices) if puncture is None else (
            ordinary[0], puncture, ordinary[1])
        return ({i: (1, 2), j: (2, 4), k: (4, 1)},
                {i: (4, 1), j: (4, 2), k: (4, 3)})
    u, v = ordinary[:2]
    old = vertices - {v}
    result = witnesses(old, boundary(old, puncture))
    for source in result:
        first_free = max(form.bit_length() for pair in source.values()
                         for form in pair)
        pad = (1 << first_free, 2 << first_free)
        source[v] = tuple(a ^ b for a, b in zip(pad, source[u]))
        source[u] = pad
    return result


def check_pivot(vertices, faces, a):
    active_faces = {s & a for s in faces}
    branches = witnesses(a, active_faces)
    sets = subsets(vertices)
    values = []
    for branch in branches:
        branch.update({i: (0, 0) for i in vertices - a})
        values.append(profiles(branch, faces, sets))
    (input_l, out_l), (input_r, out_r) = values
    require(input_l == input_r, "input profiles")
    gap = {s: out_r[s] - out_l[s] for s in sets}
    require(all(gap[s] == 0 for s in faces), "prescribed faces")
    atoms = {}
    for s in reversed(sets[1:]):
        cumulant = sum((-1) ** (len(j) + 1) * gap[j]
                       for j in subsets(s) if j)
        atoms[s] = cumulant - sum(x for t, x in atoms.items() if s < t)
    require(abs(atoms[a]) == 1, "primitive diagonal pivot")
    for s, value in atoms.items():
        require(not value or (s <= a and len(components(s, faces)) == 1),
                "atom support outside the triangular connected coordinates")
    for s in sets:
        require(gap[s] == sum(x for t, x in atoms.items() if s & t),
                "atom inversion")
    return gap


def covering_complexes(vertices):
    sets = subsets(vertices)
    choices = [s for s in sets if len(s) >= 2]
    families = [{s for s in sets if len(s) < 2}]
    for face in choices:
        families += [family | {face} for family in families
                     if all(face - {i} in family for i in face)]
    return families


def has_join_tree(faces):
    maximal = facets(faces)
    for order in permutations(maximal):
        seen = set()
        for index, face in enumerate(order):
            if index and not any((face & seen) <= f for f in order[:index]):
                break
            seen.update(face)
        else:
            return True
    return False


def determined(vertices, faces, j):
    if not has_join_tree({f & j for f in faces}):
        return False
    for c in components(vertices - j, faces):
        neighbors = frozenset(v for v in j if any({u, v} in faces for u in c))
        if neighbors not in faces:
            return False
    return True


def check_positive_tetrahedron():
    """Enumerate the rational mixtures on the 256 cells of four symbols."""
    vertices = frozenset(range(4))
    faces = boundary(vertices, None)
    sources = witnesses(vertices, faces)
    cell_masses = []
    for source in sources:
        support = set()
        for seed in range(32):
            cell = 0
            for vertex, pair in source.items():
                for j, linear_form in enumerate(pair):
                    parity = (seed & linear_form).bit_count() % 2
                    cell |= parity << (2 * vertex + j)
            support.add(cell)
        require(len(support) == 32, "dimension-five source support")
        # Common denominator 32*256. Uniform noise puts one unit in every cell.
        masses = [1 + 248 * (x in support) for x in range(256)]
        require(min(masses) == 1 and sum(masses) == 8192, "positive rational law")
        cell_masses.append(masses)

    for s in subsets(vertices):
        mask = sum(3 << (2 * v) for v in s)
        spectra = []
        for masses in cell_masses:
            marginal = Counter()
            for x, mass in enumerate(masses):
                marginal[x & mask] += mass
            spectra.append(sorted(marginal.values()))
        require(spectra[0] == spectra[1], "matched positive marginal spectra")

    visible = basis(word for f in facets(faces)
                    for word in local_relations(sources[0], f))
    require(len(visible) == 3, "three observable parity checks")
    for word in visible:
        bad_mass = sum(mass for x, mass in enumerate(cell_masses[0])
                       if (x & word).bit_count() % 2)
        require(64 * bad_mass == 8192, "syndrome probability 1/64")


def run():
    check_positive_tetrahedron()
    total = pivots = coordinates = 0
    for n, expected in enumerate((1, 2, 9, 114), start=1):
        vertices = frozenset(range(n))
        families = covering_complexes(vertices)
        require(len(families) == expected, "covering-complex count")
        for faces in families:
            total += 1
            gaps = [check_pivot(vertices, faces, a) for a in subsets(vertices)
                    if a not in faces and len(components(a, faces)) == 1]
            pivots += len(gaps)
            for j in subsets(vertices):
                coordinates += 1
                require(determined(vertices, faces, j) ==
                        all(g[j] == 0 for g in gaps), "coordinate criterion")
    extended = 0
    for n in (5, 6, 7, 8):
        vertices = frozenset(range(n))
        edge_sets = [
            {frozenset((i, (i + 1) % n)) for i in vertices},
            {frozenset((i - 1, i)) for i in range(1, n)},
            {frozenset((0, i)) for i in range(1, n)}]
        examples = [boundary(vertices, e) for e in (None, 0)]
        examples.extend({s for f in edges for s in subsets(f)} for edges in edge_sets)
        for faces in examples:
            check_pivot(vertices, faces, vertices)
            extended += 1
    require(64 ** 64 < 2 ** 8 * 63 ** 63, "binary noise entropy upper bound")
    for n in range(3, 9):
        vertices = frozenset(range(n))
        faces = boundary(vertices, None)
        for index, forms in enumerate(witnesses(vertices, faces)):
            source, fitted = profiles(forms, faces, [vertices])
            require(source[vertices] == 2 * n - 3, "positive witness input rank")
            require(fitted[vertices] == 2 * n - 3 + index, "visible syndrome rank")
        left, right = witnesses(vertices, faces)
        for order in range(1, n + 1):
            prescribed = {s for s in subsets(vertices) if len(s) <= order}
            _, output_l = profiles(left, prescribed, [vertices])
            _, output_r = profiles(right, prescribed, [vertices])
            require(output_r[vertices] - output_l[vertices] == (order == n - 1),
                    "only one order of fitted total entropy changes")
    print(f"{total} covering complexes, {pivots} integral pivots, "
          f"{coordinates} coordinate tests, {extended} larger witnesses")


if __name__ == "__main__":
    run()
