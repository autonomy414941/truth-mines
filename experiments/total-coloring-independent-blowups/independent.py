"""Direct finite checks on blown-up graphs. No slot construction is used."""

from collections import Counter
from itertools import combinations, permutations, product


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def expanded(edges, sizes):
    starts = [0]
    for size in sizes:
        starts.append(starts[-1] + size)
    return [(i, j, (u, v)) for u, v in edges
            for i in range(starts[u], starts[u + 1])
            for j in range(starts[v], starts[v + 1])]


def list_feasible(vertices, edges, lists):
    """Search on the actual edges with their two exact endpoint constraints."""
    used = [0] * vertices
    pending = [(u, v, lists[block]) for u, v, block in edges]

    def visit(index):
        if index == len(pending):
            return True
        best = min(range(index, len(pending)),
                   key=lambda j: (pending[j][2] & ~(used[pending[j][0]] |
                                                   used[pending[j][1]])).bit_count())
        pending[index], pending[best] = pending[best], pending[index]
        u, v, allowed = pending[index]
        choices = allowed & ~(used[u] | used[v])
        while choices:
            color = choices & -choices
            choices ^= color
            used[u] ^= color
            used[v] ^= color
            if visit(index + 1):
                return True
            used[u] ^= color
            used[v] ^= color
        pending[index], pending[best] = pending[best], pending[index]
        return False

    return visit(0)


def base_matching(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)

    reached, stack = {0}, [0]
    while stack:
        new = neighbors[stack.pop()] - reached
        reached.update(new)
        stack.extend(new)
    check(len(reached) == n, "connected base")

    def extend(left):
        if not left:
            return []
        u = min(left, key=lambda i: len(neighbors[i] & left))
        for v in sorted(neighbors[u] & left):
            rest = extend(left - {u, v})
            if rest is not None:
                return [(min(u, v), max(u, v))] + rest
        return None

    return extend(set(range(n)))


def obstruction(r, t):
    side = r + 1 + r % 2
    if r % 2:
        missing = {(0, 1), (0, 2)} | {(k, k + 1) for k in range(3, side, 2)}
        links = [(0, side)]
    else:
        missing = {(0, 1)}
        links = [(0, side), (1, side + 1)]
    lobe = sorted(set(combinations(range(side), 2)) - missing)
    base = lobe + [(u + side, v + side) for u, v in lobe] + links
    matching = base_matching(2 * side, base)
    check(matching is not None, "base perfect matching")
    n = 2 * side * t
    graph = {(u, v) for u, v, _ in expanded(base, [t] * (2 * side))}
    lifted = {(u * t + i, v * t + i) for u, v in matching for i in range(t)}
    check(lifted <= graph and {x for e in lifted for x in e} == set(range(n))
          and 2 * len(lifted) == n, "literal perfect matching")
    degrees = Counter(x for e in graph for x in e)
    check(degrees == dict.fromkeys(range(n), r * t), "regularity")
    cut = sum(u < n // 2 <= v for u, v in graph)
    return n // 2, cut, r * t


def main():
    triangle = list(combinations(range(3), 2))
    expanded_triangle = expanded(triangle, [2, 2, 2])
    count = 0
    for excluded in product(range(5), repeat=3):
        allowed = {e: 31 ^ (1 << c) for e, c in zip(triangle, excluded)}
        check(list_feasible(6, expanded_triangle, allowed), "four-element block lists")
        count += 1
    for colors in permutations(range(6), 3):
        allowed = {(u, v): 63 ^ (1 << colors[u]) ^ (1 << colors[v])
                   for u, v in triangle}
        check(list_feasible(6, expanded_triangle, allowed), "prescribed triangle")
        count += 1
    # The Petersen graph is the disjointness graph on pairs of a five-element set.
    pairs = list(combinations(range(5), 2))
    petersen = [(i, j) for i, j in combinations(range(10), 2)
                if set(pairs[i]).isdisjoint(pairs[j])]
    lists = {e: sum(1 << ((k + j) % 13) for k in range(9))
             for j, e in enumerate(petersen)}
    check(list_feasible(30, expanded(petersen, [3] * 10), lists),
          "nine-element lists on the triple Petersen blowup")
    count += 1
    four_cycle = expanded([(0, 1)], [2, 2])
    # Every proper monochromatic-fiber precoloring of K_2 is equivalent to 0,1.
    check(list_feasible(4, four_cycle, {(0, 1): 12}), "two available hues")
    check(not list_feasible(4, four_cycle, {(0, 1): 4}), "one available hue")
    check(not list_feasible(3, expanded(triangle, [1, 1, 1]),
                            dict.fromkeys(triangle, 3)), "odd-order base control")
    check(not list_feasible(6, expanded_triangle, dict.fromkeys(triangle, 7)),
          "undersized lists")
    # Odd orders of the shore are essential. Equality in the cut bound is allowed.
    negatives = 0
    parity_controls = 0
    for r in range(3, 12):
        for t in range(1, 1 + r):
            shore, cut, degree = obstruction(r, t)
            barred = bool(shore % 2 and cut < degree)
            numerical = t % 2 == 1 and (2 if r % 2 == 0 else 1) * t < r
            check(barred == numerical, "sharp cut range")
            negatives += barred
            parity_controls += not barred
    check(obstruction(5, 3) == (21, 9, 15), "five-regular witness")
    print(f"{count} direct list searches, 4 palette controls, {negatives} odd-cut "
          f"obstructions and {parity_controls} boundary/parity checks passed")


if __name__ == "__main__":
    main()
