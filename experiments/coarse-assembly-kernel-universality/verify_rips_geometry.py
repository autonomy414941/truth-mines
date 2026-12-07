"""Finite metric checks for the winding, transverse sampling and pointed collapses."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def connect(graph, a, b):
    graph[a].add(b)
    graph[b].add(a)


def distances(graph, source):
    result = {source: 0}
    pending = deque([source])
    while pending:
        a = pending.popleft()
        for b in graph[a]:
            if b not in result:
                result[b] = result[a] + 1
                pending.append(b)
    return result


def check_winding():
    size = 23
    def charge(a, b):
        step = (b - a + size // 2) % size - size // 2
        return (a + step - b) // size

    triangles = 0
    late_failure = False
    for scale in range(1, 9):
        for a, b, c in combinations(range(size), 3):
            edges = [(a, b), (b, c), (c, a)]
            if max(min(abs(i - j), size - abs(i - j)) for i, j in edges) > scale:
                continue
            total = sum(charge(i, j) for i, j in edges)
            if 3 * scale < size:
                require(total == 0, 'a persistent Rips triangle has nonzero charge')
                triangles += 1
            elif total:
                late_failure = True
    require(sum(charge(i, (i + 1) % size) for i in range(size)) == 1,
            'boundary winding is not one')
    require(late_failure, 'the large scale should fill a charged triangle')
    return triangles


def weighted(points, weights):
    return tuple(sum(w * p[i] for w, p in zip(weights, points)) for i in range(2))


def check_sampling():
    offsets = [Fraction(k, 4) for k in range(-4, 5)]
    weights = (Fraction(1, 5), Fraction(3, 10), Fraction(1, 2))
    # Sample triangles with ties, negative coordinates and repeated rounded vertices.
    examples = 0
    for x, y in product(offsets, repeat=2):
        for delta in (Fraction(1, 4), Fraction(3, 4)):
            points = ((x, y), (x + delta, y), (x, y + delta))
            rounded = [tuple(round(a) for a in p) for p in points]
            require(all(max(abs(s - t) for s, t in zip(a, b)) <= 1
                        for a, b in combinations(rounded, 2)), 'sampling broke an edge')
            original, sampled = weighted(points, weights), weighted(rounded, weights)
            require(all(abs(s - t) <= Fraction(1, 2) for s, t in zip(original, sampled)),
                    'barycenter homotopy escaped the half-unit bound')
            left = (Fraction(2, 9), Fraction(7, 9))
            joint = {(i, j): u * v for i, u in enumerate(left) for j, v in enumerate(weights)}
            require(all(sum(joint[i, j] for i in range(2)) == weights[j] for j in range(3))
                    and all(sum(joint[i, j] for j in range(3)) == left[i] for i in range(2)),
                    'product simplex did not recover both marginals')
            examples += 1
    require(abs(round(Fraction(3, 2)) - round(Fraction(1, 2))) == 2,
            'mesh-one rounding control should skip a grid edge for ties-to-even')
    return examples


def cubic_replacement(graph):
    decorated = defaultdict(set)
    fibers = {}
    ports = {}
    for a, neighbors in graph.items():
        length = max(3, len(neighbors))
        for k, b in enumerate(sorted(neighbors)):
            ports[a, b] = (a, k, 0)
        for k in range(length):
            port = (a, k, 0)
            connect(decorated, port, (a, (k + 1) % length, 0))
            if k < len(neighbors):
                continue
            for i, j in combinations(range(1, 5), 2):
                if (i, j) != (1, 2):
                    connect(decorated, (a, k, i), (a, k, j))
            split = (a, k, 5)
            for vertex in (port, (a, k, 1), (a, k, 2)):
                connect(decorated, split, vertex)
    for (a, b), port in ports.items():
        connect(decorated, port, ports[b, a])
    for v in decorated:
        fibers.setdefault(v[0], set()).add(v)
    return decorated, fibers


def check_collapses():
    graph = defaultdict(set)
    sizes = (3, 6, 5)
    starts = (0, 12, 31)
    blocks = []
    for size, start in zip(sizes, starts):
        block = set(range(start, start + size))
        blocks.append(block)
        for a in block:
            connect(graph, a, start + (a - start + 1) % size)
    for left, right, middle in ((0, 12, [6, 7, 8]), (12, 31, [20, 21, 22, 23])):
        path = [left, *middle, right]
        for a, b in zip(path, path[1:]):
            connect(graph, a, b)
    for block, anchor in zip(blocks, starts):
        for a, neighbors in graph.items():
            for b in neighbors:
                x = a if a in block else anchor
                y = b if b in block else anchor
                require(x == y or y in graph[x], 'pointed collapse stretched an edge')
    # Attaching the right bridge at a different vertex breaks the same collapse rule.
    altered_edge = (15, 20)
    image = tuple(a if a in blocks[1] else 12 for a in altered_edge)
    require(distances(graph, image[0])[image[1]] > 1,
            'two distinct bridge ports should stretch the altered edge under collapse')

    cubic, fibers = cubic_replacement(graph)
    require(all(len(neighbors) == 3 for neighbors in cubic.values()), 'bad cubic port')
    root = next(iter(cubic))
    require(len(distances(cubic, root)) == len(cubic), 'cubic graph disconnected')
    diameter = 0
    for fiber in fibers.values():
        induced = {a: cubic[a] & fiber for a in fiber}
        for a in fiber:
            dist = distances(induced, a)
            require(len(dist) == len(fiber), 'disconnected replacement fiber')
            diameter = max(diameter, max(dist.values()))
    for a in graph:
        base = distances(graph, a)
        for u in fibers[a]:
            lifted = distances(cubic, u)
            for v, d in lifted.items():
                k = base[v[0]]
                require(k <= d <= k + (k + 1) * diameter, 'coarse inverse bound failed')
    return len(cubic)


def main():
    triangles = check_winding()
    samples = check_sampling()
    vertices = check_collapses()
    print(f'PASS: {triangles} charged Rips triangles, {samples} transverse simplices, '
          f'{vertices} cubic vertices and all fiber distance bounds')


if __name__ == '__main__':
    main()
