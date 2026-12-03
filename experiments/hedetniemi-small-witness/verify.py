"""Reconstruct two categorical-product witnesses using only Python integers."""
from itertools import combinations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def wide_graph(s, t):
    vertices = [v for v in product(range(s + 1), repeat=t) if v.count(0) == 1 and 1 in v]
    ids = {v: i for i, v in enumerate(vertices)}
    adjacent = []
    for v in vertices:
        steps = [[1] if x == 0 else [x - 1, min(s, x + 1)] for x in v]
        adjacent.append([ids[w] for w in product(*steps) if w in ids])
    require(len(vertices) == t * (s ** (t - 1) - (s - 1) ** (t - 1)), "wide graph order")
    return vertices, adjacent


def four_rows(vertices, adjacent):
    """Use the tree ((0,1),(2,(3,4))) and propagate the actual selected sets."""
    columns = []
    universe = set(range(len(vertices)))

    def column(selected, inside, outside):
        columns.append([inside if i in selected else outside for i in range(len(vertices))])

    def neighbors(selected):
        return {j for i in selected for j in adjacent[i]}

    def attach(labels, level, a, b, selected):
        c, d = sorted(set(range(4)) - {a, b})
        reach = neighbors(selected)
        if len(labels) == 1:
            ends = neighbors(reach)
            for color in (c, d):
                column(reach, color, a)
                column(ends, b, color)
            return
        # Each remaining block splits at its first label.
        first, *rest = labels
        left = {i for i in reach if vertices[i][first] <= level + 1
                and vertices[i][first] % 2 == (level + 1) % 2}
        right = reach - left
        require(all(any(vertices[i][j] <= level + 1 and
                        vertices[i][j] % 2 == (level + 1) % 2 for j in rest)
                    for i in right), "split has no eligible label")
        columns.append([c if i in left else d if i in right else a for i in range(len(vertices))])
        for group, color, active in (((first,), c, left), (rest, d, right)):
            expanded = neighbors(active)
            column(expanded, b, color)
            attach(group, level + 2, b, color, expanded)

    root = {i for i, v in enumerate(vertices) if v.index(0) < 2}
    column(root, 0, 1)
    attach((0, 1), 0, 0, 1, root)
    attach((2, 3, 4), 0, 1, 0, universe - root)
    return [tuple(range(4)) + row for row in zip(*columns)]


def five_row(v):
    group = v.index(0) // 2
    values = [0, 1, 2, 3, 4, group]
    for q in range(3):
        x, y = v[2 * q:2 * q + 2]
        near = 1 in (x, y)
        even = x in (0, 2) or y in (0, 2)
        other = (q + 2) % 3
        values.extend((3 if near else q, 4 if near else q, 4 if even else 3,
                       3 if even else 4, other if even else 4))
        for outside in (3, 4, other):
            active_color = outside
            if x in (1, 3):
                active_color = q
            elif y in (1, 3):
                active_color = (q + 1) % 3
            values.append(active_color)
    return tuple(values)


def image_graph(rows, adjacent):
    profiles = sorted(set(rows))
    ids = {row: i for i, row in enumerate(profiles)}
    projection = [ids[row] for row in rows]
    edges = {tuple(sorted((projection[i], projection[j])))
             for i, near in enumerate(adjacent) for j in near if i < j}
    require(all(u != v for u, v in edges), "a source edge collapsed")
    return profiles, sorted(edges), projection


def compatible_columns(rows, edges, palette):
    n = len(rows[0])
    blocked = [0] * n
    masks = [[sum(1 << i for i, value in enumerate(row) if value == color)
              for color in range(palette)] for row in rows]
    neighbors = [[0] * palette for _ in rows]
    for u, v in edges:
        for color in range(palette):
            neighbors[u][color] |= masks[v][color]
            neighbors[v][color] |= masks[u][color]
    for u, row in enumerate(rows):
        for i, color in enumerate(row):
            blocked[i] |= neighbors[u][color]
    return [(i, j) for i, j in combinations(range(n), 2) if not (blocked[i] >> j & 1)]


def coloring(n, edges, palette, anchors, omit=None):
    """Pin the anchor clique in order, then branch on every remaining allowed color."""
    adjacent = [set() for _ in range(n)]
    for u, v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    choice = {i: i for i in range(anchors)}
    require(omit not in choice and anchors <= palette, "invalid anchor setup")

    def search():
        best, options = None, None
        for i in range(n):
            if i in choice or i == omit:
                continue
            free = set(range(palette)) - {choice[j] for j in adjacent[i] if j in choice}
            if not free:
                return None
            if best is None or len(free) < len(options):
                best, options = i, free
        if best is None:
            return dict(choice)
        for color in sorted(options):
            choice[best] = color
            result = search()
            if result is not None:
                return result
            del choice[best]
        return None

    return search()


def verify(c):
    s, t = (7, 5) if c == 4 else (4, 6)
    vertices, adjacent = wide_graph(s, t)
    rows = four_rows(vertices, adjacent) if c == 4 else [five_row(v) for v in vertices]
    profiles, edges, projection = image_graph(rows, adjacent)
    n = 34 if c == 4 else 30
    require(len(profiles) == (2001 if c == 4 else 1176), "first factor order")
    require(all(len(r) == n and r[:c] == tuple(range(c)) and
                all(0 <= a < c for a in r) for r in profiles), "profile shape or palette")

    if c == 4:
        colors = [None] * len(profiles)
        for v, i in zip(vertices, projection):
            require(colors[i] in (None, v.index(0)), "ambiguous zero-position color")
            colors[i] = v.index(0)
    else:
        # Along an edge with equal root groups the two zero positions swap.
        colors = [2 * r[5] + int(r[6 + 8 * r[5] + 5] == r[5]) for r in profiles]
    require(all(colors[u] != colors[v] for u, v in edges), "invalid first-factor coloring")

    other = compatible_columns(profiles, edges, c)
    require(all(e in other for e in combinations(range(c), 2)), "missing anchor-clique edge")
    require(coloring(n, other, c, c) is None, "second factor accepts too few colors")
    witness = coloring(n, other, c + 1, c)
    require(witness is not None and all(witness[i] != witness[j] for i, j in other),
            "invalid second-factor coloring")
    printed = ("0123021023430312120102021302130214" if c == 4 else
               "012341003320413443012522331042")
    require(len(printed) == n and all(0 <= int(x) <= c for x in printed) and
            all(printed[i] != printed[j] for i, j in other), "invalid printed coloring")
    left, right = other[0]
    bad_witness = dict(witness)
    bad_witness[left] = witness[right]
    require(any(bad_witness[i] == bad_witness[j] for i, j in other), "corrupt factor coloring was accepted")
    # Independent of the packed compatibility test, check both product orientations.
    for u, v in edges:
        x, y = profiles[u], profiles[v]
        require(all(x[i] != y[j] and x[j] != y[i] for i, j in other), "invalid product coloring")

    # Damage the evaluation on an edge of the actual product.
    u, v = edges[0]
    i, j = other[0]
    damaged = list(profiles[u])
    damaged[i] = profiles[v][j]
    require(not all(damaged[h] != profiles[v][k] and damaged[k] != profiles[v][h]
                    for h, k in other), "corrupt evaluation was accepted")
    # Certify vertex-criticality by checking a coloring after every deletion.
    for omitted in range(n):
        punctured = coloring(n, other, c, min(omitted, c), omit=omitted)
        require(punctured is not None and all(punctured[i] != punctured[j]
                for i, j in other if omitted not in (i, j)), "vertex-deletion coloring")
    counts = (len(vertices), sum(map(len, adjacent)) // 2, len(profiles), len(edges), n, len(other))
    expected = (5525, 21970, 2001, 7918, 34, 159) if c == 4 else (4686, 36015, 1176, 8835, 30, 153)
    require(counts == expected, "graph counts differ")
    return counts


if __name__ == "__main__":
    for colors in (4, 5):
        print(f"product colors {colors}; source, G, H (orders and sizes):", verify(colors))
