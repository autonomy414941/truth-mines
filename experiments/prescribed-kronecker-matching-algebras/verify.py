"""Replay rank placement, dominant weights and small degrees of the monomial bijection."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import count, product
import sys


Cell = tuple[int, int]


@dataclass
class Grid:
    rows: list[int]
    columns: list[int]
    row_margin: list[int]
    column_margin: list[int]
    pairs: list[tuple[Cell, Cell]]


@dataclass
class Face:
    rows: list[int]
    columns: list[int]
    capacities: dict[Cell, int]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sectors(rows, columns):
    cells = defaultdict(list)
    for (i, a), (j, b) in product(enumerate(rows), enumerate(columns)):
        cells[a + b].append((i, j))
    return cells


def core_grid(n, edges):
    """The colored hypergraph grid of Nwabuisi, Theorem 8.5."""
    parameters = (64**i for i in count(1))
    degrees = [0] * (3 * n)
    vertex_rows = [next(parameters) for _ in range(3 * n)]
    dummy = next(parameters)
    rows = [r + offset for r in vertex_rows for offset in (0, 1)]
    rows.extend((dummy, dummy - 3))
    columns = []
    common = []
    for edge_index, edge in enumerate(edges):
        i, j, k = (part * n + v for part, v in enumerate(edge))
        for v in (i, j, k):
            degrees[v] += 1
        p, q, s = (next(parameters) for _ in range(3))
        columns.extend((p, q + vertex_rows[k] - vertex_rows[j] + 2, q, s))
        common.append([
            (2 * v + side, 4 * edge_index + column)
            for column, v in enumerate((i, j, k, 3 * n))
            for side in range(2)
        ])
    require(min(degrees) >= 1, "the core replay needs no isolated vertices")

    pairs = []
    for octet in common:
        for square in ((0, 5, 1, 2), (6, 3, 7, 4)):
            tl, tr, bl, _ = (octet[index] for index in square)
            a, b, c = (rows[i] + columns[j] for i, j in (tl, tr, bl))
            shift = next(parameters)
            r, s = len(rows), len(columns)
            rows.extend((shift, shift + c - a))
            columns.extend((a - shift, b - shift))
            partners = dict(zip(square, ((r, s), (r, s + 1), (r + 1, s), (r + 1, s + 1))))
            pairs.extend((octet[k], partners[k]) for k in sorted(square))

    # Put the pairs in the original edge order A, A', ..., D, D'.
    pairs.sort(key=lambda pair: (pair[0][1], pair[0][0]))
    row_margin = [d for degree in degrees for d in (1, degree - 1)]
    row_margin += [n, len(edges) - n] + [1] * (4 * len(edges))
    column_margin = [1] * len(columns)
    color_groups = sectors(rows, columns)
    repeated = {frozenset(group) for group in color_groups.values() if len(group) > 1}
    require(repeated == {frozenset(pair) for pair in pairs}, "unexpected core color collisions")
    require(len(set(rows)) == len(rows), "row weight collision")
    require(len(set(columns)) == len(columns), "column weight collision")
    target = sum(rows[i] + columns[j] for (i, j), _ in pairs)
    require(weight(rows, row_margin) + weight(columns, column_margin) == target,
            "core weight identity failed")
    return Grid(rows, columns, row_margin, column_margin, pairs)


def weight(weights, margins):
    return sum(a * b for a, b in zip(weights, margins))


def padding_plan(grid, rho):
    groups = sorted(sectors(grid.rows, grid.columns).items(), reverse=True)
    tail = rho[1:] + [0]
    drops = [i for i, (a, b) in enumerate(zip(rho, tail), 1) if a > b]
    width = len(grid.columns)
    needed = width * (len(grid.rows) + 1)
    require(len(drops) >= needed, "too few drop positions")
    ranks = []
    index = width
    for _, group in groups:
        ranks.append(drops[index])
        index += len(group)

    low, high = groups[-1][0], groups[0][0]
    locations = [high] * (ranks[0] - width - 1)
    for (rank, (_, group)), (next_rank, (next_color, _)) in zip(
        zip(ranks, groups), zip(ranks[1:], groups[1:])
    ):
        locations += [next_color] * (next_rank - rank - len(group))
    rows_after = len(grid.rows) + 1
    minimum_width = (len(rho) + rows_after - 1) // rows_after
    locations += [low - 1] * max(0, minimum_width - width - len(locations))
    return dict(zip((c for c, _ in groups), ranks)), locations


def build_face(grid, rho, omit_surplus=False):
    """Obtain independent row/column margins and capacities from actual sector ranks."""
    ranks, locations = padding_plan(grid, rho)
    stride = len(locations) + 1
    top = max(max(ranks) - min(grid.columns) + 2,
              max(grid.rows) + max(ranks) - min(ranks) + 2)
    rows = [stride * r for r in grid.rows + [top]]
    columns = [stride * c for c in grid.columns]
    columns += [stride * (c - top) + i for i, c in enumerate(locations, 1)]
    groups = sectors(rows, columns)
    require(len(groups) == len(ranks) + len(rows) * len(columns)
            - len(grid.rows) * len(grid.columns), "non-core color collision")
    require(len(rho) <= len(rows) * len(columns), "shape does not fit")

    parts = rho + [0]

    def part(rank):
        return parts[min(rank - 1, len(rho))]

    private = {cell for _, cell in grid.pairs}
    row_base = [0] * len(rows)
    col_base = [0] * len(columns)
    row_det = row_base.copy()
    col_det = col_base.copy()
    capacity = {}
    rank = 1
    maximal_weight = 0
    for color, group in sorted(groups.items(), reverse=True):
        stop = rank + len(group) - 1
        if color % stride == 0 and color // stride in ranks:
            require(rank == ranks[color // stride], "core color at the wrong rank")
        high, low = part(rank), part(stop)
        maximal_weight += color * (high if rank == stop else high + low)
        for i, j in group:
            row_det[i] += low
            col_det[j] += low
            surplus = 0
            if len(group) == 2:
                gap = high - low
                require(gap >= 1, "paired sector has equal parts")
                capacity[i, j] = gap
                if (i, j) in private and not omit_surplus:
                    surplus = gap - 1
            row_base[i] += low + surplus
            col_base[j] += low + surplus
        rank = stop + 1

    alpha = [x + y for x, y in zip(row_base, grid.row_margin + [0])]
    beta = [x + y for x, y in zip(col_base,
                                 grid.column_margin + [0] * len(locations))]
    require(sum(alpha) == sum(beta) == sum(rho), "target weight has the wrong degree")
    for weights, margins in ((rows, alpha), (columns, beta)):
        ordered = [m for _, m in sorted(zip(weights, margins), reverse=True)]
        require(all(a >= b for a, b in zip(ordered, ordered[1:])),
                "target weight is not dominant")
    require(weight(rows, alpha) + weight(columns, beta) == maximal_weight,
            "target weight misses the maximal face")
    return Face([x - y for x, y in zip(alpha, row_det)],
                [x - y for x, y in zip(beta, col_det)], capacity)


def face_points(grid, face, t):
    """Enumerate every paired-sector occupation compatible with the face margins."""
    target = [t * r for r in face.rows + face.columns]
    nr = len(face.rows)
    choices = []
    for k in range(0, len(grid.pairs), 2):
        pair, partner = grid.pairs[k:k + 2]
        # The two common cells fill this original common column.
        limit = t * face.columns[pair[0][1]]
        options = []
        for a in range(limit + 1):
            b = limit - a
            entries = (a, face.capacities[pair[0]] * t - a,
                       b, face.capacities[partner[0]] * t - b)
            if min(entries) < 0:
                continue
            spent = defaultdict(int)
            for (i, j), e in zip(pair + partner, entries):
                spent[i] += e
                spent[nr + j] += e
            options.append((entries, dict(spent)))
        choices.append(options)

    # Minimum and maximum possible future spending for every remaining margin.
    lower = [[0] * len(target)]
    upper = [[0] * len(target)]
    for options in reversed(choices):
        lo, hi = lower[-1].copy(), upper[-1].copy()
        for i in set().union(*(spend.keys() for _, spend in options)):
            lo[i] += min(spend.get(i, 0) for _, spend in options)
            hi[i] += max(spend.get(i, 0) for _, spend in options)
        lower.append(lo)
        upper.append(hi)
    points = {}

    def visit(index, rem, occupations):
        left = len(choices) - index
        if not all(lo <= value <= hi for lo, hi, value in zip(lower[left], upper[left], rem)):
            return
        if left == 0:
            projected = occupations[::16]
            require(projected not in points, "the projection is not injective")
            points[projected] = occupations
            return
        for entries, spend in choices[index]:
            next_rem = rem.copy()
            for i, amount in spend.items():
                next_rem[i] -= amount
            visit(index + 1, next_rem, occupations + entries)

    visit(0, target, ())
    return points


def matching_points(n, edges, t):
    return {
        x for x in product(range(t + 1), repeat=len(edges))
        if all(sum(v for edge, v in zip(edges, x) if edge[part] == vertex) == t
               for part in range(3) for vertex in range(n))
    }


def prescribed_partition(grid, irregular):
    width = len(grid.columns)
    levels = width * (len(grid.rows) + 1)
    if irregular:
        # Unequal jumps and repeated parts, including a long low-weight tail.
        return [3 * k + k % 3 for k in range(levels, 0, -1)
                for _ in range(1 + k % 2)] + [1] * (2 * (len(grid.rows) + 1) * levels)
    return list(range(levels, 0, -1))


def check_example(name, n, edges, expected, irregular=False):
    grid = core_grid(n, edges)
    rho = prescribed_partition(grid, irregular)
    face = build_face(grid, rho)
    graded = []
    for t, count_expected in enumerate(expected):
        points = face_points(grid, face, t)
        require(len(points) == count_expected and points.keys() == matching_points(n, edges, t),
                "face points differ from the matching semigroup")
        for j in range(1, t):
            for x, first in graded[j].items():
                for y, second in graded[t - j].items():
                    key = tuple(a + b for a, b in zip(x, y))
                    monomial = tuple(a + b for a, b in zip(first, second))
                    require(points.get(key) == monomial, "projection is not additive")
        graded.append(points)
    print(f"{name}: {len(rho)} rows in rho, degree counts {expected}")
    return grid, rho


def expect_rejection(label, action, message):
    try:
        action()
    except ValueError as error:
        require(str(error) == message, f"{label}: unexpected failure: {error}")
    else:
        raise ValueError(f"{label}: an invalid input was accepted")
    print(f"Rejected {label}: {message}")


def main():
    check_example("one matching", 1, ((0, 0, 0),), [1, 1, 1, 1])
    grid, rho = check_example("two matchings", 2,
                              ((0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)),
                              [1, 2, 3, 4], irregular=True)
    check_example("fractional matching of denominator two", 2,
                  ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)), [1, 0, 1, 0])
    check_example("no fractional matching", 2,
                  ((0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)), [1, 0, 0, 0])
    expect_rejection("omitted private surplus", lambda: build_face(grid, rho, omit_surplus=True),
                     "target weight has the wrong degree")
    minimal = prescribed_partition(grid, irregular=False)
    expect_rejection("missing drop position", lambda: build_face(grid, minimal[:-1]),
                     "too few drop positions")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(str(error))
