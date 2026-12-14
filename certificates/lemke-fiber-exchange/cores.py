"""Rooted small-core and prism checks for the fringe inequalities."""
from functools import cache
from itertools import product

from factor import ADJ, distances, require

SQUARE = tuple(tuple(8 * u + j for u in ADJ[i]) + tuple(8 * i + v for v in ADJ[j])
               for i, j in product(range(8), repeat=2))


def induced(vertices, adjacency):
    return tuple(tuple(i for i, v in enumerate(vertices) if v in adjacency[u])
                 for u in vertices)


def solver(adj, root, target):
    d = distances(adj, root)
    require(max(d) < len(adj), "disconnected rooted graph")

    @cache
    def can(x):
        if any(n >= target * (1 << a) for n, a in zip(x, d)):
            return True
        for forward in (True, False):
            for i, n in enumerate(x):
                if n >= 2:
                    for j in adj[i]:
                        if (d[j] < d[i]) == forward:
                            y = list(x)
                            y[i] -= 2
                            y[j] += 1
                            if can(tuple(y)):
                                return True
        return False

    return can


@cache
def central_failures(adj, root):
    n = len(adj)
    can = solver(adj, root, 1)
    queue = [(0,) * n]
    seen = set(queue)
    for x in queue:
        for j in range(n):
            y = list(x)
            y[j] += 1
            z = tuple(y)
            if z not in seen and not can(z):
                require(sum(z) < n, "small core exceeds its order")
                seen.add(z)
                queue.append(z)
    can.cache_clear()
    return tuple(queue)


@cache
def prism(adj, root):
    n = len(adj)
    central = central_failures(adj, root)
    two = solver(adj, root, 2)
    full = tuple(tuple(k * n + v for v in adj[j]) + ((1 - k) * n + j,)
                 for k in range(2) for j in range(n))
    finish = solver(full, root, 1)
    # A losing leaf contains at most one disjoint pure one-pebble packet.
    costs = tuple(1 << a for a in distances(adj, root))
    require(max(costs) <= n, "disconnected prism layer")
    for y in product(*(range(d) for d in costs)):
        for packet in range(-1, n):
            leaf = list(y)
            if packet >= 0:
                leaf[packet] += costs[packet]
            mass = sum(leaf)
            if mass > 2 * n or mass + sum(a % 2 for a in leaf) <= 2 * n:
                continue
            z = tuple(leaf)
            if not two(z):
                for center in central:
                    if sum(center) + mass == 2 * n:
                        require(finish(center + z), "exceptional prism placement")
    two.cache_clear()
    finish.cache_clear()
    return True


@cache
def validate_core(root, core):
    if len(core) <= 8:
        central_failures(induced(core, SQUARE), core.index(root))
        return
    rows = sorted({v // 8 for v in core})
    cols = sorted({v % 8 for v in core})
    require(len(core) == len(rows) * len(cols), "nonrectangular prism")
    a, b = divmod(root, 8)
    if len(cols) == 2:
        rows, cols, a, b = cols, rows, b, a
    require(len(rows) == 2 and rows[1] in ADJ[rows[0]], "prism edge")
    prism(induced(cols, ADJ), cols.index(b))


def validate_weight(root, w):
    require(len(w) == 64 and w[root] == 0 and all(type(v) is int and v >= 0 for v in w),
            "fringe weight")
    peak = max(w)
    require(peak > 0, "empty fringe")
    core = tuple(i for i in range(64) if i == root or w[i] == peak)
    validate_core(root, core)
    for i, v in enumerate(w):
        if 0 < v < peak:
            require(any(w[j] >= 2 * v for j in SQUARE[i]), "fringe parent")
