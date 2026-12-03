"""Compare the executable's return polynomials with direct finite enumeration."""
from collections import Counter, deque
from itertools import product
from pathlib import Path
from subprocess import run
import sys


def components(points, neighbors):
    unseen = set(points)
    result = []
    while unseen:
        component = {unseen.pop()}
        queue = list(component)
        while queue:
            for vertex in neighbors(queue.pop()):
                if vertex in unseen:
                    component.add(vertex)
                    unseen.remove(vertex)
                    queue.append(vertex)
        result.append(component)
    return result


def scalar_neighbors(vertex, jumps):
    return [vertex + sign * step for step in jumps for sign in (-1, 1)]


def exact_counts(jumps, sites, parts, span):
    counts = Counter()
    for word in product((0, 1), repeat=span):
        occupied = {0}
        for j, bit in enumerate(word, 1):
            if bit:
                occupied.add(j)
            active = {x for x in occupied if x > j - max(jumps)}
            groups = components(occupied, lambda x: scalar_neighbors(x, jumps))
            if len(active) > sites or len(groups) > parts or any(g.isdisjoint(active) for g in groups):
                break
        else:
            if span == 0 or (active == {span} and len(groups) == 1):
                counts[len(occupied)] += 1
    return counts


def translate_class(points):
    origin = min(points)
    return frozenset(tuple(a-b for a, b in zip(x, origin)) for x in points)


def cube_neighbors(point):
    for axis in range(3):
        for sign in (-1, 1):
            neighbor = list(point)
            neighbor[axis] += sign
            yield tuple(neighbor)


def lift(points, jumps):
    coordinates = {min(points): (0, 0, 0)}
    queue = deque(coordinates)
    while queue:
        x = queue.popleft()
        for y in sorted(points.intersection(scalar_neighbors(x, jumps))):
            if y in coordinates:
                continue
            v = list(coordinates[x])
            v[jumps.index(abs(y-x))] += 1 if y > x else -1
            coordinates[y] = tuple(v)
            queue.append(y)
    assert set(coordinates) == points
    return coordinates


def geometric_controls():
    catalogue = {frozenset({(0, 0, 0)})}
    cubic = []
    for expected in (1, 3, 15, 86, 534):
        assert len(catalogue) == expected
        cubic.append(catalogue)
        if expected < 534:
            catalogue = {translate_class(shape | {q}) for shape in catalogue
                         for p in shape for q in cube_neighbors(p) if q not in shape}
    total = 0
    for jumps in ((1, 2, 3), (2, 4, 6), (2, 5, 7), (17, 21, 22)):
        scalar = {frozenset({0})}
        for fixed in cubic:
            seen = set()
            for shape in scalar:
                coords = lift(shape, jumps)
                assert all(sum(a*b for a, b in zip(v, jumps)) == x for x, v in coords.items())
                points = set(coords.values())
                assert len(points) == len(shape)
                assert len(components(points, cube_neighbors)) == 1
                normalized = translate_class(points)
                assert normalized in fixed and normalized not in seen
                for shift in ((jumps[1], -jumps[0], 0), (0, 0, 1)):
                    moved = {tuple(a+b for a, b in zip(v, shift)) for v in points}
                    projected = {sum(a*b for a, b in zip(v, jumps)) for v in moved}
                    offset = sum(a*b for a, b in zip(shift, jumps))
                    assert projected == {x+offset for x in shape}
                    assert {x-min(projected) for x in projected} == shape
                    assert translate_class(moved) == normalized
                seen.add(normalized)
            total += len(seen)
            if fixed is not cubic[-1]:
                enlarged = (shape | {y} for shape in scalar for x in shape
                            for y in scalar_neighbors(x, jumps) if y not in shape)
                scalar = {frozenset(v-min(shape) for v in shape) for shape in enlarged}
    # The third quotient edge of this triangle cannot close the cubic tree.
    triangle = lift({0, 1, 3}, (1, 2, 3))
    assert sum(abs(a-b) for a, b in zip(triangle[1], triangle[3])) == 2
    # This cycle winds for the jumps of the actual certificate.
    cycle = (0, 17, 39, 61, 83, 105, 84, 63, 42, 21, 0)
    edges = list(zip(cycle, cycle[1:]))
    assert all(abs(x-y) in (17, 21, 22) for x, y in edges)
    displacement = tuple(sum((y-x)//jump for x,y in edges if abs(y-x) == jump)
                         for jump in (17, 21, 22))
    assert displacement == (1, -5, 4)
    image = lift(set(cycle), (17, 21, 22))
    assert len(image) == 10 and len(components(set(image.values()), cube_neighbors)) == 1
    assert any(sum(abs(a-b) for a,b in zip(image[x], image[y])) > 1 for x,y in edges)
    return total


def main(executable):
    executable = str(Path(executable).resolve())
    comparisons = 0
    for jumps, sites, parts in [((1, 2, 3), 3, 3), ((2, 4, 6), 4, 2),
                                ((2, 3, 5), 3, 1), ((2, 3, 5), 4, 3)]:
        for span in (0, 3, 6, 9, 12):
            params = [*jumps, sites, parts, span]
            output = run([executable, '--counts', *map(str, params)], check=True,
                         capture_output=True, text=True).stdout
            actual = Counter({n: v for n, v in (map(int, line.split()) for line in output.splitlines())})
            assert actual == exact_counts(jumps, sites, parts, span)
            comparisons += 1
    # With one representative, consecutive occupied sites must be exactly w apart.
    # There is only one return word at every positive multiple of w.
    assert exact_counts((2, 3, 5), 1, 1, 10) == {3: 1}
    for rate, scans, expected in [(2, 128, 0), (10, 128, 1), (2, 1, 1)]:
        outcome = run([executable, '1', '2', '3', '3', '3', str(rate), '1', str(scans)],
                      capture_output=True, text=True)
        assert outcome.returncode == expected, outcome.stdout
    # Integer comparison with the algebraic lower bound on both sides of its last decimal.
    ratio_num, ratio_den = 10156110526823, 10156069141730
    upper = (10000000 * 147)**8 * ratio_num
    assert (73500037 * 20)**8 * ratio_den < upper < (73500038 * 20)**8 * ratio_den
    print(f'{comparisons} exact return polynomials; {geometric_controls()} lifted translation classes; '
          'winding, single-representative, short-run, rate, and exact rounding controls passed')


if __name__ == '__main__':
    main(sys.argv[1])
