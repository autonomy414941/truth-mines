"""Compare direct bridge counts with a signed endpoint renewal convolution."""

from collections import Counter
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


def enumerate_bridges(limit):
    all_bridges = [Counter() for _ in range(limit + 1)]
    irreducibles = [Counter() for _ in range(limit + 1)]
    all_bridges[0][0, 0] = 1
    visited = {(0, 0)}
    heights = [0]

    def visit(x, height, maximum):
        length = len(heights) - 1
        if length and height == maximum:
            all_bridges[length][x, height] += 1
            # A factor boundary at k exists iff the edge layer from k to k+1
            # is crossed only once. The two translated paths then are bridges.
            upcrossings = Counter(a for a, b in zip(heights, heights[1:]) if b == a + 1)
            if all(upcrossings[k] != 1 for k in range(1, height)):
                irreducibles[length][x, height] += 1
        if length == limit:
            return
        for dx, dy in ((0, 1), (1, 0), (-1, 0), (0, -1)):
            point = x + dx, height + dy
            if point[1] <= 0 or point in visited:
                continue
            visited.add(point)
            heights.append(point[1])
            visit(point[0], point[1], max(maximum, point[1]))
            heights.pop()
            visited.remove(point)

    visit(0, 0, 0)
    return all_bridges, irreducibles


def renew(pieces, fold_sign=False):
    totals = [Counter() for _ in pieces]
    totals[0][0, 0] = 1
    for n in range(1, len(totals)):
        for k in range(1, n + 1):
            for (x, h), count in pieces[k].items():
                for (u, v), previous in totals[n-k].items():
                    lateral = abs(x) + u if fold_sign else x + u
                    totals[n][lateral, h + v] += count * previous
    return totals


def prescribed_endpoint_path(x, height):
    sign = 1 if x > 0 else -1
    path = [(0, y) for y in range(height + 1)]
    path.extend((sign, y) for y in range(height, 0, -1))
    path.extend((2 * sign, y) for y in range(1, height + 1))
    path.extend((column * sign, height) for column in range(3, abs(x) + 1))
    return path


def is_irreducible_path(path):
    """Test the bridge definition and try every cut by vertex index."""
    if len(set(path)) != len(path):
        return False
    if any(abs(x - u) + abs(y - v) != 1 for (x, y), (u, v) in zip(path, path[1:])):
        return False
    heights = [y for _, y in path]
    if path[0] != (0, 0) or min(heights[1:]) <= 0 or max(heights) != heights[-1]:
        return False
    for i in range(1, len(path) - 1):
        if max(heights[:i + 1]) == heights[i] and min(heights[i + 1:]) > heights[i]:
            return False
    return True


def check_endpoint_construction():
    tested = 0
    for sign in (-1, 1):
        for width in range(2, 14):
            for height in range(2, 9):
                x = sign * width
                path = prescribed_endpoint_path(x, height)
                require(path[-1] == (x, height) and is_irreducible_path(path),
                        "prescribed endpoint failed the direct cut test")
                tested += 1
            flat = [(0, 0)] + [(sign * col, 1) for col in range(width + 1)]
            require(is_irreducible_path(flat), "height-one flat piece was reducible")
            tested += 1
    reducible = [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)]
    require(not is_irreducible_path(reducible), "a genuine factorization went undetected")
    return tested


def check_marked_padding():
    # A finite alphabet of genuine irreducibles, with four equally likely marks.
    pieces = [[(0, 0), (0, 1)], [(0, 0), (0, 1), (-1, 1)],
              [(0, 0)] + [(x, 1) for x in range(5)], prescribed_endpoint_path(4, 2)]
    require(all(is_irreducible_path(p) for p in pieces), "invalid padding alphabet")

    def diameter_exceeds_three(path):
        return any((x - u) ** 2 + (y - v) ** 2 > 9
                   for i, (x, y) in enumerate(path) for u, v in path[:i])

    def join(path, piece):
        x, y = path[-1]
        return path + [(x + u, y + v) for u, v in piece[1:]]

    def paths(max_height):
        def extend(path, mass):
            for piece in pieces:
                if path[-1][1] + piece[-1][1] <= max_height:
                    following = join(path, piece)
                    yield following, mass / 4
                    yield from extend(following, mass / 4)
        yield from extend([(0, 0)], Fraction(1))

    pads = [(path, w) for path, w in paths(2) if not diameter_exceeds_three(path)]
    large = [piece for piece in pieces if diameter_exceeds_three(piece)]
    images = {}
    for left, w in pads:
        for middle in large:
            for right, v in pads:
                output = tuple(join(join(left, middle), right))
                require(output not in images, "two marked triples have the same path")
                images[output] = w * v / 4
    direct = {tuple(path): w for path, w in paths(6) if diameter_exceeds_three(path)}
    require(all(direct.get(path) == w for path, w in images.items()),
            "marked image has the wrong mass or diameter")
    lhs = sum(w for _, w in pads) ** 2 * Fraction(len(large), 4)
    require(sum(images.values()) == lhs <= sum(direct.values()), "padding mass bound failed")
    # Once large pads are allowed, either occurrence of this mark gives the same path.
    small = pieces[0]
    big = large[0]
    a = join(join(small, big), join(big, small))
    b = join(join(join(small, big), big), small)
    require(a == b and not diameter_exceeds_three(small) and diameter_exceeds_three(big),
            "padding-collision control failed")
    return len(images)


if __name__ == "__main__":
    marked = check_marked_padding()
    constructed = check_endpoint_construction()
    direct, pieces = enumerate_bridges(10)
    require(renew(pieces) == direct, "endpoint-resolved renewal counts disagree")
    require(renew(pieces, fold_sign=True) != direct, "lost transverse sign went undetected")
    wrong = [row.copy() for row in pieces]
    del wrong[1][0, 1]
    require(renew(wrong) != direct, "omitted vertical unit bridge went undetected")
    require(any(h >= 2 for row in pieces for _, h in row),
            "enumeration failed to reach a tall irreducible bridge")
    print(f"{sum(sum(row.values()) for row in direct)} square-lattice bridges through "
          f"ten steps; {constructed} prescribed bridge paths, {marked} marked padding images; checks passed.")
