"""Replay shadow paths by exact comparisons of affine vertex scores."""

from fractions import Fraction
from itertools import permutations, product


def require(value, reason):
    if not value:
        raise ValueError(reason)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def deformed_cube(d):
    """Endpoints of x_(i-1) <= x_i <= 5^(i+1) - x_(i-1), with x_(-1)=0.

    Every interval has positive length throughout the earlier feasible region.
    A vertex needs d tight constraints, so it chooses one endpoint per interval.
    Each such choice yields an invertible triangular system.
    """
    normals = []
    for i in range(d):
        pair = []
        for sign in (-1, 1):
            row = [0] * d
            row[i] = sign
            if i:
                row[i - 1] = 1
            pair.append(row)
        normals.append(pair)
    points = {}
    for bits in product(range(2), repeat=d):
        p = []
        previous = 0
        for i, bit in enumerate(bits):
            previous = 5**(i + 1) - previous if bit else previous
            p.append(previous)
        points[bits] = p
    for bits, p in points.items():
        for i, pair in enumerate(normals):
            slacks = [-dot(pair[0], p), 5**(i+1) - dot(pair[1], p)]
            require(slacks[bits[i]] == 0 and slacks[1-bits[i]] > 0, "cube incidence")
    return normals, points


def scores(points, terms):
    return {v: sum(weight * dot(a, p) for weight, a in terms) for v, p in points.items()}


def realizes(path, heights, slopes):
    """Certify the whole upper envelope via all vertex lines at its proposed corners."""
    first, last = path[0], path[-1]
    if any(heights[v] >= heights[first] for v in heights if v != first):
        return False
    if any(value > slopes[last] for value in slopes.values()):
        return False
    previous = Fraction(0)
    for x, y in zip(path, path[1:]):
        if slopes[y] <= slopes[x]:
            return False
        switch = Fraction(heights[x] - heights[y], slopes[y] - slopes[x])
        if switch <= previous:
            return False
        num, den = switch.as_integer_ratio()
        expected = den * heights[x] + num * slopes[x]
        if any(den * heights[z] + num * slopes[z] >= expected for z in heights if z != x and z != y):
            return False
        previous = switch
    return True


def prescribed(normals, points, order, scale):
    powers = [scale**(2*(i+1)) for i in range(len(order))]
    # Clear the same denominator from every slope; this rescales the parameter.
    source = {v: scores(points, [(w, normals[j][v[j]]) for j, w in zip(order, powers)]) for v in points}
    target = {v: scores(points, [(powers[-1]//w, normals[j][v[j]]) for j, w in zip(order, powers)]) for v in points}
    count = 0
    for u, h in source.items():
        for v, c in target.items():
            path = [u]
            for j in order:
                if v[j] != u[j]:
                    path.append(path[-1][:j] + (v[j],) + path[-1][j+1:])
            require(realizes(path, h, c), "prescribed path")
            count += 1
    return count


def fixed_target(normals, points, c):
    d = len(normals)
    slopes = {v: dot(c, point) for v, point in points.items()}
    best = max(slopes.values())
    optimal = [v for v, value in slopes.items() if value == best]
    bound = max(2*5**d, max(slopes.values()) - min(slopes.values()))
    scale = 2*(d+1)*bound + 1
    for u in points:
        distances = {v: sum(a != b for a, b in zip(u, v)) for v in optimal}
        shortest = min(distances.values())
        closest = [v for v in optimal if distances[v] == shortest]
        require(len(closest) == 1, "closest point of optimal face")
        sink = closest[0]
        inside = [v for v in points if all(v[j] == u[j] for j in range(d) if u[j] == sink[j])]
        backwards = [sink]
        coords = []
        while len(inside) > 1:
            top = backwards[-1]
            runner = max((v for v in inside if v != top), key=slopes.get)
            different = [j for j in range(d) if top[j] != runner[j]]
            require(len(different) == 1 and runner[different[0]] == u[different[0]], "runner-up edge")
            j = different[0]
            coords.append(j)
            backwards.append(runner)
            inside = [v for v in inside if v[j] == u[j]]
        require(len(backwards) == shortest + 1, "distance to optimal face")
        terms = [(scale**(2*i), normals[j][u[j]]) for i, j in enumerate(reversed(coords), 1)]
        terms.extend((scale**(2*len(backwards)), normals[j][u[j]]) for j in range(d) if j not in coords)
        require(realizes(backwards[::-1], scores(points, terms), slopes), "fixed target")
    return len(points)


def pentagon():
    polygon = [(0,0), (2,0), (3,1), (2,3), (0,2)]
    points = dict(enumerate(polygon))
    normals = []
    for i,(x,y) in points.items():
        a,b = points[(i+1)%5]
        normals.append((b-y,x-a))
    incident = [{(i-1)%5,i} for i in points]
    scale = 257
    for i in points:
        for step in (-1,1):
            path = [i,(i+step)%5,(i+2*step)%5]
            dropped = []
            gained = []
            for a,b in zip(path,path[1:]):
                dropped.append(next(iter(incident[a]-incident[b])))
                gained.append(next(iter(incident[b]-incident[a])))
            heights = scores(points, [(scale**2,normals[dropped[0]]),(scale**4,normals[dropped[1]])])
            slopes = scores(points, [(scale**2,normals[gained[0]]),(1,normals[gained[1]])])
            require(realizes(path, heights, slopes), "noncubical facet-count path")
    return 10


def main():
    freely_chosen = fixed = 0
    for d in (1,2,3,4):
        normals, points = deformed_cube(d)
        orders = list(permutations(range(d)))
        for order in orders:
            freely_chosen += prescribed(normals, points, order, 1 + 4*(d+1)*5**d)
        objectives = set(product((-1,0,1), repeat=d))
        objectives.update(tuple(sign*(j+1)**2 for j in range(d)) for sign in (-1,1))
        for c in objectives:
            fixed += fixed_target(normals, points, c)
    # All facets of the ordinary cube have tied runners-up for the all-ones objective
    # whenever their dimension is at least two.
    bits = list(product(range(2), repeat=4))
    ordinary = {v: v for v in bits}
    normals = [[tuple(sign if i == j else 0 for j in range(4)) for sign in (-1,1)] for i in range(4)]
    fixed += fixed_target(normals, ordinary, (1,1,1,1))
    # A fixed auxiliary on the same deformed square takes three pivots between neighbors.
    _, trapezoid = deformed_cube(2)
    initial = scores(trapezoid, [(1,(1,-2))])
    final = scores(trapezoid, [(1,(0,1))])
    long_chain = [(0,0),(1,0),(1,1),(0,1)]
    require(realizes(long_chain, initial, final), "three-pivot shadow control")
    require(not realizes([long_chain[0],long_chain[-1]], initial, final), "fixed auxiliary control")
    # Reject a four-way crossing, a path going backwards in the target,
    # and the wrong order of two genuine, separated switches.
    square = dict(enumerate([(0,0),(1,0),(1,1),(0,1)]))
    slopes = {v:x+y for v,(x,y) in square.items()}
    simultaneous = {v:-s for v,s in slopes.items()}
    require(not realizes([0,1,2], simultaneous, slopes), "simultaneous switches control")
    heights = {v:-x-4*y for v,(x,y) in square.items()}
    require(realizes([0,1,2], heights, slopes), "rectangle control")
    require(not realizes([0,3,2], heights, slopes), "reversed order control")
    require(not realizes([2,1,0], slopes, slopes), "decreasing target control")
    print(f"PASS: {freely_chosen} prescribed cube paths, {fixed} fixed-target paths, "
          f"{pentagon()} pentagon paths, 2 additional witnesses and 4 negative controls")


if __name__ == "__main__":
    main()
