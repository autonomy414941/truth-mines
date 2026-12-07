#!/usr/bin/env python3
"""Exact finite checks: orbit relations, full-support units on torsors, affine centers.

1. If every row of a relation R in X x Y is a full H-orbit of Y and every column is a full
   J-orbit of X, then R descends to a bijection X/J -> Y/H and R is the fiber product
   X x_{Y/H} Y. Dropping the column condition, or weakening "full orbit" to "contained in
   an orbit", admits relations that are not such fiber products.
2. For every subgroup H of a finite group G acting freely and transitively on a torsor T,
   the rational group algebra has a unit supported exactly on H. Its convolution operator on
   functions on T is invertible, and its support is the H-orbit relation on T.
3. On a finite grid Z/m x Z/n, the center sets {0, P} and {0, Q} with ord(P) != ord(Q) are
   not related by any affine automorphism x -> A x + c.
"""

import sys
from fractions import Fraction
from itertools import permutations, product

GROUP_GENERATORS = {
    "Z2": [(1, 0)],
    "S3": [(1, 0, 2), (1, 2, 0)],
    "Z4": [(1, 2, 3, 0)],
    "V4": [(1, 0, 3, 2), (2, 3, 0, 1)],
    "Z6": [(1, 2, 3, 4, 5, 0)],
    "D4": [(1, 2, 3, 0), (3, 2, 1, 0)],
}
RELATION_ACTIONS = ("Z2", "S3", "Z4", "V4", "D4")
TORSOR_GROUPS = ("Z4", "V4", "Z6", "S3", "D4")
FINITE_FIELD_GROUPS = ("Z4", "V4", "S3")
FINITE_FIELD_PRIMES = (2, 3)
EXHAUSTIVE_CELL_LIMIT = 9
GRIDS = ((4, 4), (2, 4), (2, 6), (3, 9))
GRID_AUTOMORPHISM_COUNTS = {(4, 4): 96, (2, 4): 8, (2, 6): 12, (3, 9): 108}
ORDER_IS_COMPLETE_INVARIANT = {(4, 4): True, (2, 4): False, (2, 6): True, (3, 9): False}
RELATION_KEYS = (
    "pairs", "relations", "hypothesis", "fiber_products", "theorem_failures",
    "count_mismatches", "converse_failures", "row_only", "row_only_fiber",
    "row_only_not_descending", "row_only_not_bijective", "contained", "contained_fiber",
    "contained_bijective_descent", "mutations", "mutations_accepted",
)
RESULTS = []


def expect(label, condition):
    RESULTS.append((label, bool(condition)))


# Finite permutation groups.

def compose(p, q):
    """Return the permutation p after q."""
    return tuple(p[i] for i in q)


def invert_permutation(p):
    inverse = [0] * len(p)
    for point, image in enumerate(p):
        inverse[image] = point
    return tuple(inverse)


def element_order(p):
    identity, power, k = tuple(range(len(p))), p, 1
    while power != identity:
        power, k = compose(p, power), k + 1
    return k


def generated_group(generators):
    identity = tuple(range(len(generators[0])))
    elements, frontier = {identity}, [identity]
    while frontier:
        fresh = []
        for g in frontier:
            for s in generators:
                h = compose(s, g)
                if h not in elements:
                    elements.add(h)
                    fresh.append(h)
        frontier = fresh
    return sorted(elements)


def all_subgroups(group):
    trivial = frozenset([tuple(range(len(group[0])))])
    found, frontier = {trivial}, [trivial]
    while frontier:
        fresh = []
        for sub in frontier:
            for g in group:
                if g not in sub:
                    bigger = frozenset(generated_group(sorted(sub) + [g]))
                    if bigger not in found:
                        found.add(bigger)
                        fresh.append(bigger)
        frontier = fresh
    return sorted(found, key=lambda sub: (len(sub), sorted(sub)))


def group_tables(name):
    group = generated_group(GROUP_GENERATORS[name])
    index = {g: i for i, g in enumerate(group)}
    mult = [[index[compose(g, h)] for h in group] for g in group]
    return group, index, mult, index[tuple(range(len(group[0])))]


def subgroup_type(sub):
    size = len(sub)
    if any(element_order(g) == size for g in sub):
        return "C%d" % size
    return "V4" if size == 4 else "noncyclic%d" % size


def orbit_blocks(degree, maps):
    """Orbit partition, as bit masks, of range(degree) under a list of point maps."""
    blocks, seen = [], 0
    for point in range(degree):
        if not seen >> point & 1:
            mask = 0
            for m in maps:
                mask |= 1 << m[point]
            blocks.append(mask)
            seen |= mask
    return tuple(blocks)


# Relations whose rows and columns are orbits.

def column_masks(rows, ny):
    cols = [0] * ny
    for x, row in enumerate(rows):
        bit = 1 << x
        for y in range(ny):
            if row >> y & 1:
                cols[y] |= bit
    return tuple(cols)


def block_index(blocks, size):
    index = [0] * size
    for number, mask in enumerate(blocks):
        for point in range(size):
            if mask >> point & 1:
                index[point] = number
    return tuple(index)


def nonempty_submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def mask_points(mask):
    return [point for point in range(mask.bit_length()) if mask >> point & 1]


def induced_map(rows, source_index, source_count, target_blocks):
    """Map source blocks to target blocks read off from the rows. Return None unless every row
    meets exactly one target block and that block is constant on each source block."""
    phi = [None] * source_count
    for point, row in enumerate(rows):
        hits = [number for number, mask in enumerate(target_blocks) if row & mask]
        if len(hits) != 1:
            return None
        block = source_index[point]
        if phi[block] is None:
            phi[block] = hits[0]
        elif phi[block] != hits[0]:
            return None
    return tuple(phi)


def is_bijection(phi, target_count):
    return phi is not None and sorted(phi) == list(range(target_count))


def fiber_rows(source_index, phi, target_blocks):
    """Rows of the fiber product {(x, y) : phi([x]) = [y]}."""
    return tuple(target_blocks[phi[block]] for block in source_index)


def fiber_product_table(x_blocks, nx, y_blocks):
    """All fiber products over bijections X/J -> Y/H, keyed by their rows."""
    if len(x_blocks) != len(y_blocks):
        return {}
    x_index = block_index(x_blocks, nx)
    return {fiber_rows(x_index, sigma, y_blocks): sigma
            for sigma in permutations(range(len(y_blocks)))}


def satisfies_hypothesis(rows, ny, x_full, y_full):
    return all(r in y_full for r in rows) and all(c in x_full for c in column_masks(rows, ny))


def census_pair(nx, x_blocks, ny, y_blocks, relations, tally, witnesses, exhaustive):
    x_index, y_index = block_index(x_blocks, nx), block_index(y_blocks, ny)
    kx, ky = len(x_blocks), len(y_blocks)
    x_full, y_full = set(x_blocks), set(y_blocks)
    x_inside = {s for b in x_blocks for s in nonempty_submasks(b)}
    y_inside = {s for b in y_blocks for s in nonempty_submasks(b)}
    table = fiber_product_table(x_blocks, nx, y_blocks)
    hypothesis = 0
    for rows in relations:
        tally["relations"] += 1
        cols = column_masks(rows, ny)
        rows_full = all(r in y_full for r in rows)
        cols_full = all(c in x_full for c in cols)
        fiber = rows in table
        if rows_full and cols_full:
            hypothesis += 1
            phi = induced_map(rows, x_index, kx, y_blocks)
            psi = induced_map(cols, y_index, ky, x_blocks)
            sound = (is_bijection(phi, ky) and is_bijection(psi, kx)
                     and all(psi[phi[j]] == j for j in range(kx))
                     and fiber_rows(x_index, phi, y_blocks) == rows
                     and table.get(rows) == phi)
            tally["theorem_failures"] += int(not sound)
            continue
        if rows_full:
            tally["row_only"] += 1
            tally["row_only_fiber"] += int(fiber)
            phi = induced_map(rows, x_index, kx, y_blocks)
            if phi is None:
                tally["row_only_not_descending"] += 1
                witnesses.setdefault("drop column, no descent", (x_blocks, y_blocks, rows))
            elif not is_bijection(phi, ky):
                tally["row_only_not_bijective"] += 1
                witnesses.setdefault("drop column, non-bijective descent",
                                     (x_blocks, y_blocks, rows))
        if exhaustive and all(r in y_inside for r in rows) and all(c in x_inside for c in cols):
            tally["contained"] += 1
            tally["contained_fiber"] += int(fiber)
            if is_bijection(induced_map(rows, x_index, kx, y_blocks), ky):
                tally["contained_bijective_descent"] += 1
                witnesses.setdefault("contained orbits, bijective descent, not fiber product",
                                     (x_blocks, y_blocks, rows))
    tally["pairs"] += 1
    tally["hypothesis"] += hypothesis
    tally["fiber_products"] += len(table)
    tally["count_mismatches"] += int(hypothesis != len(table))
    if exhaustive:
        return
    for rows in table:
        tally["converse_failures"] += int(not satisfies_hypothesis(rows, ny, x_full, y_full))
        for x in range(nx):
            for y in range(ny):
                mutated = rows[:x] + (rows[x] ^ (1 << y),) + rows[x + 1:]
                tally["mutations"] += 1
                if mutated in table or satisfies_hypothesis(mutated, ny, x_full, y_full):
                    tally["mutations_accepted"] += 1


def orbit_partitions():
    partitions = {}
    for name in RELATION_ACTIONS:
        group = generated_group(GROUP_GENERATORS[name])
        degree = len(group[0])
        for sub in all_subgroups(group):
            partitions.setdefault(degree, set()).add(orbit_blocks(degree, sorted(sub)))
    return {degree: sorted(found) for degree, found in partitions.items()}


def describe(witness):
    x_blocks, y_blocks, rows = witness
    pairs = [(x, y) for x, row in enumerate(rows) for y in mask_points(row)]
    return "J-orbits on X=%s, H-orbits on Y=%s, R=%s" % (
        [mask_points(b) for b in x_blocks], [mask_points(b) for b in y_blocks], pairs)


def check_orbit_relations():
    partitions = orbit_partitions()
    degrees = sorted(partitions)
    enumerated = dict.fromkeys(RELATION_KEYS, 0)
    exhaustive = dict.fromkeys(RELATION_KEYS, 0)
    witnesses = {}
    for nx in degrees:
        for ny in degrees:
            for x_blocks in partitions[nx]:
                for y_blocks in partitions[ny]:
                    census_pair(nx, x_blocks, ny, y_blocks, product(y_blocks, repeat=nx),
                                enumerated, witnesses, False)
                    if nx * ny <= EXHAUSTIVE_CELL_LIMIT:
                        census_pair(nx, x_blocks, ny, y_blocks,
                                    product(range(1 << ny), repeat=nx), exhaustive, witnesses, True)
    print("[orbit relations] orbit partitions from subgroup actions: "
          + ", ".join("%d points: %d" % (d, len(partitions[d])) for d in degrees))
    for label, t in (("rows ranging over H-orbits", enumerated),
                     ("all relations with |X||Y| <= %d" % EXHAUSTIVE_CELL_LIMIT, exhaustive)):
        print("  %s: pairs=%d relations=%d hypothesis=%d fiber_products=%d theorem_failures=%d "
              "count_mismatches=%d" % (label, t["pairs"], t["relations"], t["hypothesis"],
                                       t["fiber_products"], t["theorem_failures"],
                                       t["count_mismatches"]))
        expect(label + ": each hypothesis relation descends to a quotient bijection and is its "
               "fiber product", t["hypothesis"] > 0 and t["theorem_failures"] == 0)
        expect(label + ": hypothesis relations are counted by quotient bijections",
               t["count_mismatches"] == 0 and t["hypothesis"] == t["fiber_products"])
    e, a = enumerated, exhaustive
    print("  converse: fiber products failing the hypothesis=%d" % e["converse_failures"])
    print("  column condition dropped: relations=%d no_descent=%d non_bijective_descent=%d "
          "fiber_products=%d" % (e["row_only"], e["row_only_not_descending"],
                                 e["row_only_not_bijective"], e["row_only_fiber"]))
    print("  rows/columns only contained in orbits: relations=%d fiber_products=%d "
          "bijective_descent_but_not_fiber_product=%d"
          % (a["contained"], a["contained_fiber"], a["contained_bijective_descent"]))
    print("  single-pair mutations of fiber products: mutated=%d accepted=%d"
          % (e["mutations"], e["mutations_accepted"]))
    for key in sorted(witnesses):
        print("  witness (%s): %s" % (key, describe(witnesses[key])))
    expect("every quotient-bijection fiber product satisfies the hypothesis",
           e["converse_failures"] == 0)
    expect("without the column condition, relations fail by no descent and by non-bijective descent",
           e["row_only_not_descending"] > 0 and e["row_only_not_bijective"] > 0
           and e["row_only"] == e["row_only_not_descending"] + e["row_only_not_bijective"]
           and e["row_only_fiber"] == 0)
    expect("with contained-in-orbit rows and columns, non-fiber-product relations occur, "
           "even with bijective descent",
           a["contained"] > 0 and a["contained_fiber"] == 0
           and a["contained_bijective_descent"] > 0)
    expect("single-pair mutations of fiber products are rejected",
           e["mutations"] > 0 and e["mutations_accepted"] == 0)


# Full-support units in the rational group algebra, acting on a free torsor.

def convolve(a, b, mult):
    out = [Fraction(0)] * len(a)
    for i, ai in enumerate(a):
        if ai:
            row = mult[i]
            for j, bj in enumerate(b):
                if bj:
                    out[row[j]] += ai * bj
    return out


def support(vector):
    return [i for i, c in enumerate(vector) if c != 0]


def identity_matrix(size):
    return [[Fraction(int(i == j)) for j in range(size)] for i in range(size)]


def matrix_product(a, b):
    columns = list(zip(*b))
    return [[sum((x * y for x, y in zip(row, col)), Fraction(0)) for col in columns] for row in a]


def invert_matrix(matrix):
    """Exact Gauss-Jordan inverse, or None if the matrix is singular."""
    size = len(matrix)
    work = [list(row) + eye_row for row, eye_row in zip(matrix, identity_matrix(size))]
    for col in range(size):
        pivot = next((r for r in range(col, size) if work[r][col] != 0), None)
        if pivot is None:
            return None
        work[col], work[pivot] = work[pivot], work[col]
        lead = work[col][col]
        work[col] = [x / lead for x in work[col]]
        for r in range(size):
            if r != col and work[r][col] != 0:
                factor = work[r][col]
                work[r] = [x - factor * y for x, y in zip(work[r], work[col])]
    return [row[size:] for row in work]


def right_multiplication_torsor(group, shift):
    """Torsor point t is group[(t + shift) % |G|]; g sends the point x to x g^-1."""
    order = len(group)
    base = [group[(t + shift) % order] for t in range(order)]
    label = {x: t for t, x in enumerate(base)}
    action = []
    for g in group:
        g_inverse = invert_permutation(g)
        action.append([label[compose(x, g_inverse)] for x in base])
    return action


def is_free_transitive(action, mult, identity):
    order, points = len(action), range(len(action[0]))
    law = all(action[mult[i][j]][t] == action[i][action[j][t]]
              for i in range(order) for j in range(order) for t in points)
    unital = all(action[identity][t] == t for t in points)
    free = all(action[g][t] != t for g in range(order) if g != identity for t in points)
    transitive = len({action[g][0] for g in range(order)}) == len(points)
    return law and unital and free and transitive


def action_matrix(coefficients, action):
    """Matrix of f -> sum_g a(g) f(g^-1 t) on rational functions on the torsor."""
    size = len(action[0])
    matrix = [[Fraction(0)] * size for _ in range(size)]
    for g, c in enumerate(coefficients):
        if c:
            for s in range(size):
                matrix[action[g][s]][s] += c
    return matrix


def support_is_orbit_fiber_product(matrix, blocks):
    size = len(matrix)
    rows = tuple(sum(1 << s for s in range(size) if matrix[t][s] != 0) for t in range(size))
    index = block_index(blocks, size)
    phi = induced_map(rows, index, len(blocks), blocks)
    return (satisfies_hypothesis(rows, size, set(blocks), set(blocks))
            and phi == tuple(range(len(blocks))) and fiber_rows(index, phi, blocks) == rows)


def check_full_support_units():
    totals = dict.fromkeys((
        "groups", "torsor_points", "free_transitive", "subgroups", "exact_support",
        "algebra_inverse", "operator_inverse", "support_fiber_product",
        "nonunit_controls", "nonunit_singular", "zero_divisor_identities"), 0)
    for name in TORSOR_GROUPS:
        group, index, mult, identity = group_tables(name)
        order = len(group)
        action = right_multiplication_torsor(group, order // 2 + 1)
        totals["groups"] += 1
        totals["torsor_points"] += order
        totals["free_transitive"] += int(is_free_transitive(action, mult, identity))
        delta = [Fraction(int(i == identity)) for i in range(order)]
        zero = [Fraction(0)] * order
        eye = identity_matrix(order)
        for sub in all_subgroups(group):
            members = sorted(index[h] for h in sub)
            size = len(members)
            # Unit delta_e + N_H with explicit inverse delta_e - N_H / (|H| + 1).
            unit, inverse_unit = [Fraction(0)] * order, [Fraction(0)] * order
            for h in members:
                unit[h] = Fraction(1)
                inverse_unit[h] = Fraction(-1, size + 1)
            unit[identity] += 1
            inverse_unit[identity] += 1
            totals["subgroups"] += 1
            totals["exact_support"] += int(support(unit) == members
                                           and support(inverse_unit) == members)
            totals["algebra_inverse"] += int(convolve(unit, inverse_unit, mult) == delta
                                             and convolve(inverse_unit, unit, mult) == delta)
            operator = action_matrix(unit, action)
            inverse = invert_matrix(operator)
            totals["operator_inverse"] += int(
                inverse is not None and matrix_product(operator, inverse) == eye
                and inverse == action_matrix(inverse_unit, action))
            blocks = orbit_blocks(order, [action[h] for h in members])
            totals["support_fiber_product"] += int(
                inverse is not None and support_is_orbit_fiber_product(operator, blocks)
                and support_is_orbit_fiber_product(inverse, blocks))
            if size > 1:
                member_set = set(members)
                norm = [Fraction(int(i in member_set)) for i in range(order)]
                averaged = [delta[i] - norm[i] / size for i in range(order)]
                other = next(h for h in members if h != identity)
                difference = [delta[i] - Fraction(int(i == other)) for i in range(order)]
                for candidate in (norm, averaged):
                    totals["nonunit_controls"] += 1
                    totals["nonunit_singular"] += int(
                        support(candidate) == members
                        and invert_matrix(action_matrix(candidate, action)) is None)
                totals["zero_divisor_identities"] += int(convolve(norm, difference, mult) == zero)
                totals["zero_divisor_identities"] += int(convolve(averaged, norm, mult) == zero)
    t = totals
    print("[full-support units over Q on free torsors] groups=%d torsor_points=%d "
          "free_transitive=%d subgroups=%d exact_support=%d group_algebra_inverse=%d "
          "operator_inverse=%d support_is_orbit_fiber_product=%d"
          % (t["groups"], t["torsor_points"], t["free_transitive"], t["subgroups"],
             t["exact_support"], t["algebra_inverse"], t["operator_inverse"],
             t["support_fiber_product"]))
    print("  full-support nonunits (N_H, delta_e - N_H/|H|): tested=%d singular_operator=%d "
          "zero_divisor_identities=%d"
          % (t["nonunit_controls"], t["nonunit_singular"], t["zero_divisor_identities"]))
    expect("every test group acts freely and transitively on its torsor",
           t["free_transitive"] == t["groups"])
    expect("every subgroup carries a full-support unit, verified in Q[G] and on Q^T",
           t["subgroups"] > 0 and t["exact_support"] == t["subgroups"]
           and t["algebra_inverse"] == t["subgroups"] and t["operator_inverse"] == t["subgroups"]
           and t["support_fiber_product"] == t["subgroups"])
    expect("full support alone does not give a unit",
           t["nonunit_controls"] > 0 and t["nonunit_singular"] == t["nonunit_controls"]
           and t["zero_divisor_identities"] == t["nonunit_controls"])


def convolve_mod(a, b, local_mult, p):
    out = [0] * len(a)
    for i, ai in enumerate(a):
        if ai:
            row = local_mult[i]
            for j, bj in enumerate(b):
                if bj:
                    out[row[j]] += ai * bj
    return tuple(x % p for x in out)


def count_full_support_units_mod_p(members, mult, identity, p):
    """Count units of F_p[H] with every coefficient nonzero, by brute-force inverse search."""
    position = {g: n for n, g in enumerate(members)}
    local_mult = [[position[mult[a][b]] for b in members] for a in members]
    target = tuple(int(g == identity) for g in members)
    everything = list(product(range(p), repeat=len(members)))
    return sum(1 for u in product(range(1, p), repeat=len(members))
               if any(convolve_mod(u, v, local_mult, p) == target for v in everything))


def check_finite_field_controls():
    census = {}
    for name in FINITE_FIELD_GROUPS:
        group, index, mult, identity = group_tables(name)
        for sub in all_subgroups(group):
            if 2 <= len(sub) <= 4:
                members = sorted(index[h] for h in sub)
                kind = subgroup_type(sub)
                for p in FINITE_FIELD_PRIMES:
                    census.setdefault((p, kind), set()).add(
                        count_full_support_units_mod_p(members, mult, identity, p))
    for p in FINITE_FIELD_PRIMES:
        kinds = sorted(kind for q, kind in census if q == p)
        print("[finite-field control] full-support units in F_%d[H]: %s" % (p, " ".join(
            "%s=%s" % (kind, "/".join(str(n) for n in sorted(census[(p, kind)])))
            for kind in kinds)))
    expect("F_2[H] has no full-support unit for any tested nontrivial H",
           all(census[key] == {0} for key in census if key[0] == 2))
    expect("F_3[C2] has no full-support unit", census.get((3, "C2")) == {0})
    expect("F_3[C3] has a full-support unit, so the search detects units",
           min(census.get((3, "C3"), {0})) > 0)


# Affine equivalence of center sets {0, P} on finite grids Z/m x Z/n.

def grid_data(moduli):
    m, n = moduli
    elements = [(a, b) for a in range(m) for b in range(n)]
    index = {x: i for i, x in enumerate(elements)}
    add = [[index[((x[0] + y[0]) % m, (x[1] + y[1]) % n)] for y in elements] for x in elements]
    order = []
    for x in elements:
        k, y = 1, x
        while y != (0, 0):
            y, k = ((y[0] + x[0]) % m, (y[1] + x[1]) % n), k + 1
        order.append(k)
    return elements, index, add, order


def linear_maps(moduli, elements, index, order, invertible_only):
    """Endomorphisms (a, b) -> a u + b v with m u = 0 and n v = 0, as index images."""
    m, n = moduli
    maps = []
    for u in elements:
        if m % order[index[u]]:
            continue
        for v in elements:
            if n % order[index[v]]:
                continue
            image = tuple(index[((a * u[0] + b * v[0]) % m, (a * u[1] + b * v[1]) % n)]
                          for a, b in elements)
            if not invertible_only or len(set(image)) == len(image):
                maps.append(image)
    return maps


def center_images(maps, add):
    """Pairs (P, Q) of nonzero points with f({0, P}) = {0, Q} for some f(x) = A x + c."""
    size = len(add)
    related = set()
    for image in maps:
        for c in range(size):
            shift = add[c]
            for p in range(1, size):
                q = shift[image[p]]
                if q == c:
                    continue
                if c == 0:
                    related.add((p, q))
                elif q == 0:
                    related.add((p, c))
    return related


def check_affine_centers():
    complete_seen = incomplete_seen = False
    for moduli in GRIDS:
        elements, index, add, order = grid_data(moduli)
        size = len(elements)
        automorphisms = linear_maps(moduli, elements, index, order, True)
        endomorphisms = linear_maps(moduli, elements, index, order, False)
        affine = center_images(automorphisms, add)
        loose = center_images(endomorphisms, add)
        nonzero = range(1, size)
        different = [(p, q) for p in nonzero for q in nonzero if order[p] != order[q]]
        same = [(p, q) for p in nonzero for q in nonzero if order[p] == order[q]]
        violations = sum(1 for pair in different if pair in affine)
        same_equivalent = sum(1 for pair in same if pair in affine)
        loose_cross = sum(1 for pair in different if pair in loose)
        label = "Z/%dxZ/%d" % moduli
        print("[affine centers] %s: points=%d automorphisms=%d affine_automorphisms=%d "
              "different_order_pairs=%d equivalent=%d same_order_pairs=%d equivalent=%d "
              "endomorphisms=%d noninvertible_cross_order_merges=%d"
              % (label, size, len(automorphisms), len(automorphisms) * size, len(different),
                 violations, len(same), same_equivalent, len(endomorphisms), loose_cross))
        complete = same_equivalent == len(same)
        complete_seen = complete_seen or complete
        incomplete_seen = incomplete_seen or not complete
        expect(label + ": automorphism count matches |Aut|",
               len(automorphisms) == GRID_AUTOMORPHISM_COUNTS[moduli])
        expect(label + ": centers with different difference orders are affinely inequivalent",
               len(different) > 0 and violations == 0)
        expect(label + ": non-invertible affine maps merge different orders", loose_cross > 0)
        expect(label + ": order is%s a complete invariant here"
               % ("" if ORDER_IS_COMPLETE_INVARIANT[moduli] else " not"),
               complete == ORDER_IS_COMPLETE_INVARIANT[moduli])
    expect("same-order centers are sometimes equivalent and sometimes not",
           complete_seen and incomplete_seen)


def main():
    check_orbit_relations()
    check_full_support_units()
    check_finite_field_controls()
    check_affine_centers()
    failed = [label for label, ok in RESULTS if not ok]
    for label in failed:
        print("FAILED: " + label)
    print("expectations met: %d/%d" % (len(RESULTS) - len(failed), len(RESULTS)))
    print("status: " + ("PASS" if not failed else "FAIL"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
