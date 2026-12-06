"""Find short shadows by integer search and rational upper-envelope traversal."""

from fractions import Fraction
from itertools import product


def dot(vector, point):
    return sum(x * y for x, y in zip(vector, point))


def maximizers(values):
    best = max(values)
    return {i for i, value in enumerate(values) if value == best}


def graph_distance(source, targets, adjacent):
    seen = frontier = {source}
    steps = 0
    while not frontier & targets:
        frontier = {j for i in frontier for j in adjacent[i]} - seen
        if not frontier:
            raise ValueError("disconnected fixture")
        seen = seen | frontier
        steps += 1
    return steps


def envelope(heights, slopes):
    winners = maximizers(heights)
    if len(winners) != 1:
        return None
    vertex = next(iter(winners))
    path = [vertex]
    while True:
        steeper = [j for j, s in enumerate(slopes) if s > slopes[vertex]]
        if not steeper:
            return path
        time = min(Fraction(heights[vertex] - heights[j], slopes[j] - slopes[vertex])
                   for j in steeper)
        num, den = time.as_integer_ratio()
        tied = maximizers([den * h + num * s for h, s in zip(heights, slopes)])
        if len(tied) != 2 or vertex not in tied:
            return None
        vertex = (tied - {vertex}).pop()
        path.append(vertex)


def search(points, adjacent, targets):
    dimension = len(points[0])
    candidates = {i: [] for i in range(len(points))}
    for w in product(range(-4, 5), repeat=dimension):
        heights = [dot(w, p) for p in points]
        tops = maximizers(heights)
        if len(tops) == 1:
            candidates[tops.pop()].append(heights)

    for c in targets:
        slopes = [dot(c, p) for p in points]
        optimum = maximizers(slopes)
        for u, possibilities in candidates.items():
            length = graph_distance(u, optimum, adjacent)
            for heights in possibilities:
                path = envelope(heights, slopes)
                if (path and path[0] == u and path[-1] in optimum and len(path) == length + 1
                        and all(q in adjacent[r] for r, q in zip(path, path[1:]))):
                    break
            else:
                raise ValueError(f"no shortest shadow found for source {u}, target {c}")
    return len(points) * len(targets)


def main():
    base = [(0, 0), (4, 1), (3, 3), (1, 4)]
    cycle = [{(i - 1) % 4, (i + 1) % 4} for i in range(4)]
    targets = [(1, 1), (1, 0), (-1, -1), (0, 1), (1, -4), (0, 0)]
    count = search(base, cycle, targets)

    # Above every point of the quadrilateral take 0 <= z <= 3+x.
    # The top and bottom are disjoint quadrilaterals joined by four side faces.
    prism = [(x, y, 3 + x if upper else 0) for upper in (False, True) for x, y in base]
    adjacent = [{4 * (i // 4) + j for j in cycle[i % 4]} | {i ^ 4} for i in range(8)]
    targets_3d = [(x, y, 0) for x, y in targets] + [(1, 1, 1), (-1, 2, -1), (0, 0, -1)]
    count += search(prism, adjacent, targets_3d)

    # The score lines with slopes 0,4,3,1 all meet at t=1.
    # Their incoming/outgoing vertices 0 and 1 are adjacent, so a length-only
    # verifier would accept the crossing even though the whole face maximizes.
    slopes = [x for x, y in base]
    if envelope([0] * 4, slopes) is not None:
        raise ValueError("accepted a tied source")
    if envelope([-s for s in slopes], slopes) is not None:
        raise ValueError("accepted a four-way transition")
    print(f"PASS: {count} shortest paths by independent search and 2 degeneracy controls")


if __name__ == "__main__":
    main()
