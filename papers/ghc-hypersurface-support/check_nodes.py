"""Small exact checks for the nodal degenerations in the support manuscript.

No packages are needed. For quartic nodes the reduction fixes a primitive
cube root as 2 modulo 7. A nonzero minor after reduction gives a lower
bound in characteristic zero. The matching upper bounds are geometric.
"""

from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def verify(condition, label):
    if not condition:
        raise ArithmeticError(label)


def rank_mod(rows, p):
    """Ordinary row elimination over the prime field."""
    pivots = {}
    for v in rows:
        v = [x % p for x in v]
        for i in range(len(v)):
            x = v[i]
            if x == 0:
                continue
            if i in pivots:
                v = [(a - x * b) % p for a, b in zip(v, pivots[i])]
            else:
                u = pow(x, -1, p)
                pivots[i] = [(u * a) % p for a in v]
                break
    return len(pivots)


def eval_rank(points, e, p):
    indices = list(combinations_with_replacement(range(len(points[0])), e))
    return rank_mod(([prod(x[k] for k in mon) for mon in indices] for x in points), p)


def cubic_nodes(m):
    """Eliminate the last coordinate on the sum-zero hyperplane."""
    p = 7
    points = []
    for y in product((1, -1), repeat=m + 2):
        if sum(y) != 1:
            continue
        # The last sign is fixed at -1. F=sum(y^3)-sum(y)^3.
        verify(sum(i**3 for i in y) == sum(y)**3, "cubic value")
        verify(all(i*i == sum(y)**2 for i in y), "cubic gradient")
        hess = [[6 * (y[i] * (i == j) - sum(y)) for j in range(m+2)]
                for i in range(m+2)]
        verify(rank_mod(hess, p) == m+1, "ordinary cubic node")
        points.append(y)
    rank = eval_rank(points, (m-1)//2, p)
    return len(set(points)), rank


def quartic_nodes():
    p = 7
    roots = (1, 2, 4)
    points = []
    for i, j in combinations(range(1, 5), 2):
        for z in roots:
            x = [0] * 5
            x[i], x[j] = 1, -z
            points.append(tuple(t % p for t in x))
    for v in product(roots, repeat=4):
        if prod(v) % p == 1:
            points.append((1,) + tuple(-t % p for t in v))
    for x in points:
        s = range(1, 5)
        sums = sum(x[i]**3 for i in s)
        value = x[0]**4 + x[0] * sums + 3 * prod(x[1:])
        grad = [4 * x[0]**3 + sums]
        grad.extend(3 * (x[0] * x[i]**2 + prod(x[j] for j in s if j != i)) for i in s)
        verify(value % p == 0 and all(a % p == 0 for a in grad), "quartic singularity")
        hess = [[0] * 5 for _ in range(5)]
        hess[0][0] = 12 * x[0]**2
        for i in s:
            hess[0][i] = hess[i][0] = 3 * x[i]**2
            hess[i][i] = 6 * x[0] * x[i]
            for j in s:
                if i != j:
                    hess[i][j] = 3 * prod(x[k] for k in s if k not in (i, j))
        verify(rank_mod(hess, p) == 4, "ordinary quartic node")
    return len(set(points)), eval_rank(points, 3, p)


def incidence_trace(d, t):
    def coefficient(u, v):
        return sum(comb(u, i) * (-d)**(v-i) for i in range(v+1))

    scaled = d * (coefficient(t+2, t+1) + coefficient(t+1, t)) - 2
    verify(scaled == (d - 2) * (1 - d)**(t+1) != 0, "primitive supertrace")
    return scaled


def verify_nodes():
    for m, d, count, h in ((3, 3, 10, 5), (3, 4, 45, 30), (5, 3, 35, 21)):
        result = cubic_nodes(m) if d == 3 else quartic_nodes()
        verify(result == (count, h), (m, d, result))
        t = (m-1)//2
        verify(((d-1)**(m+2) - (d-1)) // d == 2*h, "primitive rank")
        f = (t+1) * (m+1-t) - comb(d+t, t)
        verify(f >= 1, "incidence dimension")
        trace = incidence_trace(d, t)
        print(f"m={m}, d={d}: {count} nodes, evaluation rank {h}, "
              f"incidence base dimension {f}, scaled supertrace {trace}")
    print("All nodal and incidence checks passed.")


if __name__ == "__main__":
    verify_nodes()
