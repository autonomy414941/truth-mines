"""Construct and verify the short-cycle and linear-distance examples."""

from collections import deque
from itertools import combinations
from random import Random

from verify_exchanges import FixedCycle


def edge(a, b):
    return min(a, b), max(a, b)


def cycle_edges(order):
    return {edge(a, b) for a, b in zip(order, order[1:] + order[:1])}


def adjacency(n, edges):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    return neighbors


def distances(neighbors, start, radius, omitted):
    levels = {start: 0}
    queue = deque([start])
    while queue:
        vertex = queue.popleft()
        if levels[vertex] == radius:
            continue
        for other in neighbors[vertex]:
            if other not in levels and edge(vertex, other) != omitted:
                levels[other] = levels[vertex] + 1
                queue.append(other)
    return levels


def shortest_unprotected_cycle(order, neighbors, protected, limit):
    shortest = limit + 1
    selected = None
    directed = zip(order, order[1:] + order[:1])
    for index, (a, b) in enumerate(directed):
        omitted = edge(a, b)
        if omitted == protected:
            continue
        levels = distances(neighbors, a, shortest - 2, omitted)
        if b in levels:
            shortest = levels[b] + 1
            selected = index, shortest
            if shortest == 3:
                break
    return selected


def initial_cycle(n, protected, base):
    random = Random(n)
    rest = [vertex for vertex in range(n) if vertex not in protected]
    for _ in range(1000):
        random.shuffle(rest)
        order = [*protected, *rest]
        if not cycle_edges(order) & base:
            return order
    raise RuntimeError("Could not find an initial disjoint Hamiltonian cycle")


def complete(n, girth, limit):
    base = cycle_edges(list(range(n)))
    protected = (0, girth - 1)
    order = initial_cycle(n, protected, base)
    switches = 0
    while True:
        neighbors = adjacency(n, base | cycle_edges(order))
        choice = shortest_unprotected_cycle(order, neighbors, protected, limit)
        if choice is None:
            return order, switches
        index, length = choice
        order = order[index:] + order[:index]
        a, b = order[:2]
        omitted = edge(a, b)
        near_a = distances(neighbors, a, length - 1, omitted)
        near_b = distances(neighbors, b, length - 1, omitted)
        for j in range(2, n - 1):
            c, d = order[j : j + 2]
            if c not in near_a and d not in near_b and edge(c, d) != protected:
                order[1 : j + 1] = reversed(order[1 : j + 1])
                switches += 1
                break
        else:
            raise RuntimeError("No switch preserves the protected chord")


def short_cycles(neighbors, limit):
    def visit(path, seen):
        start, end = path[0], path[-1]
        for vertex in neighbors[end]:
            if vertex == start and len(path) >= 3 and path[1] < end:
                yield tuple(path)
            elif vertex > start and vertex not in seen and len(path) < limit:
                yield from visit([*path, vertex], seen | {vertex})

    for start in range(len(neighbors)):
        yield from visit([start], {start})


def verify(n, girth, limit, order):
    if sorted(order) != list(range(n)):
        raise ValueError("The second cycle does not visit every vertex once")
    base = cycle_edges(list(range(n)))
    second = cycle_edges(order)
    if base & second or (0, girth - 1) not in second:
        raise ValueError("Cycles overlap or the second cycle omits the chord")
    neighbors = adjacency(n, base | second)
    actual = list(short_cycles(neighbors, limit))
    if actual != [tuple(range(girth))]:
        raise ValueError(f"Unexpected short cycles: {actual}")


def cycle_order(n, edges):
    neighbors = adjacency(n, edges)
    if any(len(others) != 2 for others in neighbors):
        raise ValueError("Expected every vertex to have degree two")
    order = [0]
    previous, current = 0, min(neighbors[0])
    while current != 0:
        order.append(current)
        following = next(v for v in neighbors[current] if v != previous)
        previous, current = current, following
    if len(order) != n:
        raise ValueError("Expected one spanning cycle")
    return order


def linear_example(m):
    second = {
        edge(2 * i, 2 * ((i + shift) % m) + 1)
        for i in range(m)
        for shift in (3, 4)
    }
    second.difference_update({(0, 9), (2, 11), (6, 13)})
    second.update({(0, 2), (9, 13), (6, 11)})
    return second


def linear_witness(m, count, second):
    long_shifts = m - 1 - 3 * count
    shifts = [4] * long_shifts + [3] * (count - long_shifts)
    positions = [0]
    for shift in shifts[:-1]:
        positions.append(positions[-1] + shift)

    for translation in range(m):
        indices = [(position + translation) % m for position in positions]
        added = {
            edge(2 * i, 2 * ((i + shift) % m) + 1)
            for i, shift in zip(indices, shifts)
        }
        if added <= second:
            removed = {(2 * i, 2 * i + 1) for i in indices[1:]}
            first = indices[0]
            removed.add(edge(2 * first, 2 * ((first - 1) % m) + 1))
            return removed, added
    raise ValueError(f"Every translation hits a missing edge at m={m}")


def verify_linear_example(m, check_lower_bound):
    n = 2 * m
    base = cycle_edges(list(range(n)))
    second = linear_example(m)
    verify(n, 3, 3, cycle_order(n, second))
    bound = (m + 2) // 4
    if check_lower_bound:
        fixed = FixedCycle(n)
        literals = sorted(-fixed.ids[ends] for ends in second)
        for size in range(1, bound):
            for clause in combinations(literals, size):
                if fixed.is_exchange(clause):
                    raise ValueError(f"An alternate uses just {size} chords at m={m}")
        print(f"n={n}: no alternate using fewer than {bound} chords")
    removed, added = linear_witness(m, bound, second)
    if len(removed) != bound or len(added) != bound or not removed <= base:
        raise ValueError(f"Invalid equality witness at m={m}")
    cycle_order(n, (base - removed) | added)
    print(f"n={n}: verified an alternate using {bound} chords")


if __name__ == "__main__":
    for n, limit in [(82, 4), (730, 6)]:
        for girth in (3, 4):
            order, switches = complete(n, girth, limit)
            verify(n, girth, limit, order)
            print(f"n={n}, girth={girth}, L={limit}: verified after {switches} switches")
    for m in (*range(9, 17), 28, 100, 101, 102, 103):
        verify_linear_example(m, check_lower_bound=m <= 12)
