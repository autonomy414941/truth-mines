#!/usr/bin/env python3
"""Exhaustively check the stated bounds with labelled simple graphs."""

from collections import Counter
from itertools import combinations, permutations, product


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def all_vertices(graph):
    return (1 << len(graph)) - 1


def labelled_graphs(order):
    edges = list(combinations(range(order), 2))
    for edge_mask in range(1 << len(edges)):
        neighbours = [0] * order
        for index in vertices(edge_mask):
            u, v = edges[index]
            neighbours[u] |= 1 << v
            neighbours[v] |= 1 << u
        yield tuple(neighbours)


def cartesian_square(graph):
    order = len(graph)
    return tuple(
        (graph[v] << (u * order))
        | sum(1 << (w * order + v) for w in vertices(graph[u]))
        for u in range(order)
        for v in range(order)
    )


def neighbourhood(graph, chosen):
    neighbours = 0
    for v in vertices(chosen):
        neighbours |= graph[v]
    return neighbours


def is_independent(graph, chosen):
    return not (neighbourhood(graph, chosen) & chosen)


def maximal_independent_sets(graph):
    all_mask = all_vertices(graph)
    compatible = tuple(all_mask ^ (adjacent | (1 << v))
                       for v, adjacent in enumerate(graph))

    # Bron–Kerbosch on the complement enumerates its maximal cliques.
    def search(chosen, candidates, excluded):
        if not candidates:
            if not excluded:
                yield chosen
            return
        pivot = max(vertices(candidates | excluded),
                    key=lambda v: (compatible[v] & candidates).bit_count())
        for v in vertices(candidates & ~compatible[pivot]):
            bit = 1 << v
            yield from search(chosen | bit, candidates & compatible[v],
                              excluded & compatible[v])
            candidates ^= bit
            excluded |= bit

    yield from search(0, all_mask, 0)


def is_well_covered(graph):
    sets = maximal_independent_sets(graph)
    size = next(sets).bit_count()
    return all(chosen.bit_count() == size for chosen in sets)


def components_are_complete(graph):
    unseen = all_vertices(graph)
    while unseen:
        component = unseen & -unseen
        frontier = component
        while frontier:
            frontier = neighbourhood(graph, frontier) & ~component
            component |= frontier
        if any((graph[v] | (1 << v)) != component for v in vertices(component)):
            return False
        unseen &= ~component
    return True


def fail(graph, context, detail):
    edges = [(u, v) for u, neighbours in enumerate(graph)
             for v in vertices(neighbours) if u < v]
    raise SystemExit(f"{context}: {detail}; order={len(graph)}, edges={edges}")


def pair_mask(pairs, order):
    mask = 0
    for u, v in pairs:
        mask |= 1 << (u * order + v)
    return mask


def check_swap(graph, square, label, roles, p, q1, q2, pairs):
    order = len(graph)
    chosen = pair_mask(pairs, order)
    p_index = p[0] * order + p[1]
    q1_index = q1[0] * order + q1[1]
    q2_index = q2[0] * order + q2[1]
    q_mask = pair_mask((q1, q2), order)
    context = f"{label}, roles={roles}"
    if not chosen & (1 << p_index) or not is_independent(square, chosen):
        fail(graph, context, f"B does not give an independent set containing p: {pairs}")
    if q1 == q2 or q_mask & ~square[p_index] or square[q1_index] & (1 << q2_index):
        fail(graph, context, f"{q1} and {q2} are not distinct non-adjacent neighbours of {p}")
    other_neighbours = (square[q1_index] | square[q2_index]) & ~(1 << p_index)
    uncovered = other_neighbours & ~neighbourhood(square, chosen)
    if uncovered:
        fail(graph, context, f"neighbours with no neighbour in B: "
                             f"{[divmod(v, order) for v in vertices(uncovered)]}")


def check_lemma_constructions(graph, square):
    pendant_count = twins_count = degree_two_count = 0
    for leaf, adjacent in enumerate(graph):
        if adjacent.bit_count() != 1:
            continue
        support = adjacent.bit_length() - 1
        others = tuple(v for v in vertices(graph[support]) if v != leaf)
        for t in others:
            p = (support, leaf)
            chosen = [p, (leaf, t)] + [(w, w) for w in others]
            check_swap(graph, square, "Lemma 3", (leaf, support, t),
                       p, (leaf, leaf), (support, support), chosen)
            pendant_count += 1

    for x0, neighbours_x0 in enumerate(graph):
        if not is_independent(graph, neighbours_x0):
            continue
        for y0 in vertices(neighbours_x0):
            neighbours_y0 = graph[y0]
            if not is_independent(graph, neighbours_y0):
                continue
            x1_choices = [x for x in range(len(graph))
                          if x != x0 and not (neighbours_x0 & ~graph[x])]
            y1_choices = [y for y in range(len(graph))
                          if y != y0 and not (neighbours_y0 & ~graph[y])]
            p = (x0, y0)
            chosen = ([p]
                      + [(w, x0) for w in vertices(neighbours_y0) if w != x0]
                      + [(y0, w) for w in vertices(neighbours_x0) if w != y0])
            for x1, y1 in product(x1_choices, y1_choices):
                check_swap(graph, square, "Lemma 4", (x0, y0, x1, y1),
                           p, (x0, x0), (y0, y0), chosen)
                twins_count += 1

    for u, neighbours_u in enumerate(graph):
        if neighbours_u.bit_count() != 2:
            continue
        for a, v in permutations(vertices(neighbours_u)):
            if graph[v].bit_count() != 2:
                continue
            b, = (w for w in vertices(graph[v]) if w != u)
            if a == b:
                continue
            for a_prime in vertices(graph[a]):
                if a_prime == u:
                    continue
                p = (u, u)
                chosen = [p, (v, b), (b, a), (a_prime, v)]
                check_swap(graph, square, "Lemma 5", (u, v, a, b, a_prime),
                           p, (v, u), (u, v), chosen)
                degree_two_count += 1
    return pendant_count, twins_count, degree_two_count


def greedy_colouring(graph, order):
    colours = {}
    for v in order:
        used = {colours[w] for w in vertices(graph[v]) if w in colours}
        colour = 0
        while colour in used:
            colour += 1
        colours[v] = colour
    return colours


def check_colour_construction(graph, square, square_is_well_covered):
    colourings = []
    for independent_set in maximal_independent_sets(graph):
        remainder = all_vertices(graph) ^ independent_set
        for order in permutations(vertices(remainder)):
            colours = greedy_colouring(graph, order)
            counts = Counter(colours.values())
            profile = (independent_set.bit_count(), *(counts[t] for t in range(len(counts))))
            colourings.append((independent_set, order, colours, profile))

    for (i, order_i, f, profile_i), (j, order_j, g, profile_j) in product(colourings, repeat=2):
        pairs = list(product(vertices(i), vertices(j)))
        pairs.extend((u, v) for u, v in product(f, g) if f[u] == g[v])
        chosen = pair_mask(pairs, len(graph))
        context = (f"C(I, J), I={tuple(vertices(i))}, J={tuple(vertices(j))}, "
                   f"orders={order_i}, {order_j}")
        if not is_independent(square, chosen):
            fail(graph, context, "C(I, J) is not independent")
        if chosen | neighbourhood(square, chosen) != all_vertices(square):
            fail(graph, context, "C(I, J) is not maximal")
        if chosen.bit_count() != sum(a * b for a, b in zip(profile_i, profile_j)):
            fail(graph, context, "the cardinality does not match the inner product")
        if square_is_well_covered and profile_i != profile_j:
            fail(graph, context, "the square is well-covered but the profiles differ")
    return len(colourings) ** 2


def main():
    theorem_graphs = complete_components = 0
    lemma_graphs = pendant_count = twins_count = degree_two_count = 0
    colour_graphs = colour_cases = 0
    for order in range(7):
        for graph in labelled_graphs(order):
            square = cartesian_square(graph)
            actual = is_well_covered(square)
            expected = components_are_complete(graph)
            if actual != expected:
                fail(graph, "Theorem 1", f"square well-covered={actual}, "
                                        f"components complete={expected}")
            theorem_graphs += 1
            complete_components += expected
            if order <= 5:
                l3, l4, l5 = check_lemma_constructions(graph, square)
                lemma_graphs += 1
                pendant_count += l3
                twins_count += l4
                degree_two_count += l5
            if order <= 4:
                colour_cases += check_colour_construction(graph, square, actual)
                colour_graphs += 1

    print(f"Theorem 1: {theorem_graphs:,} labelled graphs (orders 0 to 6), "
          f"{complete_components:,} well-covered squares, "
          f"{theorem_graphs - complete_components:,} non-well-covered squares.")
    print(f"Lemmas 3–5: {lemma_graphs:,} labelled graphs (orders 0 to 5), "
          f"{pendant_count:,} pendant, {twins_count:,} twin, "
          f"{degree_two_count:,} degree-two choices.")
    print(f"C(I, J): {colour_graphs:,} labelled graphs (orders 0 to 4), "
          f"{colour_cases:,} ordered set and colouring-order pairs.")
    print("All checks passed.")


if __name__ == "__main__":
    main()
