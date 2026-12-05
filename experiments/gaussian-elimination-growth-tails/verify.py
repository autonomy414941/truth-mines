"""Exact controls for two GEPP growth constructions and the spectral bookkeeping."""

from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random


def check(claim, description):
    if not claim:
        raise ArithmeticError(description)


def matrix_product(left, right):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*right)]
            for row in left]


def factor(matrix):
    rows = [[F(x) for x in row] for row in matrix]
    size = len(rows)
    order = list(range(size))
    maximum = max(abs(x) for row in rows for x in row)
    peak = maximum
    pivots = []
    for j in range(size):
        i = max(range(j, size), key=lambda i: abs(rows[i][j]))
        rows[i], rows[j] = rows[j], rows[i]
        order[i], order[j] = order[j], order[i]
        pivot = rows[j][j]
        check(pivot != 0, "singular test input")
        pivots.append(pivot)
        for i in range(j + 1, size):
            multiplier = rows[i][j] / pivot
            for col in range(j, size):
                rows[i][col] -= multiplier * rows[j][col]
                peak = max(peak, abs(rows[i][col]))
    return order, pivots, peak / maximum


def edge_counts():
    tests = 0
    for n in range(2, 14):
        counts = [[0] * n for _ in range(n)]
        longest = []
        for mask in range(2 ** (n - 1)):
            path = [i for i in range(n - 1) if mask & (1 << i)] + [n - 1]
            jumps = list(zip(path, path[1:]))
            for j, i in jumps:
                counts[j][i] += 1
            longest.append(max((i-j for j, i in jumps), default=0))
        for i in range(1, n):
            for j in range(i):
                expected = F(1, 2 ** (i-j+(i < n-1)))
                check(F(counts[j][i], len(longest)) == expected, "edge frequency")
                tests += 1
        for q in range(1, n):
            check(sum(g > q for g in longest) <= F(n * len(longest), 2**q),
                  "forbidden-jump bound")
            tests += 1
    return tests


def growing_blocks():
    a, lam, eta = F(36, 55), F(6, 5), F(1, 1024)
    check(a * (1 + 1/lam) == lam, "characteristic equation")
    check(a/(10*lam*F(11, 10)) + 11*eta < F(1, 10), "invariant disk")
    total = 0
    for n in (4, 9, 16, 25):
        for signs in product((-1, 1), repeat=3):
            # Choose square sizes so that the off-band radius is rational.
            x = []
            for i in range(n):
                rhs = (1, lam-a)[i] if i < 2 else 0
                for j, value in enumerate(x):
                    distance = i - j
                    coeff = (-a + eta*signs[distance-1] if distance <= 2
                             else eta*signs[2]/isqrt(n))
                    rhs -= coeff * value
                x.append(rhs)
                if i:
                    check(abs(x[-1]/x[-2]-lam) < F(1, 10), "growing trajectory")
                    total += 1
            check(x[-1] > F(11, 10)**(n-1), "growth lower bound")
    # Removing one growing diagonal gives a decaying recurrence.
    check(a**9 < 1, "one-band negative control")
    return total


def complex_trajectories():
    # Work in Gaussian rationals; test the disk without dividing complex values.
    a, lam, eta = F(36, 55), F(6, 5), F(1, 1024)
    total = 0
    for n in (4, 9, 16, 25):
        for signs in product((-1, 1), repeat=3):
            path = []
            for i in range(n):
                real = (1, lam-a)[i] if i < 2 else 0
                imag = 0
                for j, (u, v) in enumerate(path):
                    gap = i-j
                    center = -a if gap <= 2 else 0
                    radius = eta if gap <= 2 else eta/isqrt(n)
                    phase = signs[min(gap-1, 2)] * (-1)**j
                    # 3/5 + (4/5)i is on the unit circle.
                    c = center + F(3, 5)*radius
                    d = phase*F(4, 5)*radius
                    real -= c*u - d*v
                    imag -= c*v + d*u
                if path:
                    u, v = path[-1]
                    error = (real-lam*u)**2 + (imag-lam*v)**2
                    check(100*error < u*u + v*v, "complex invariant disk")
                    total += 1
                path.append((real, imag))
    return total


def orthogonal_flags():
    rng = Random(92411)
    count = 0
    for n in range(2, 9):
        unit = [[F(i == j) for j in range(n)] for i in range(n)]
        ortho = unit
        for _ in range(3):
            v = [rng.randrange(1, 20) for _ in range(n)]
            norm = sum(x*x for x in v)
            reflection = [[unit[i][j]-F(2*v[i]*v[j], norm) for j in range(n)]
                          for i in range(n)]
            ortho = matrix_product(ortho, reflection)
        check(matrix_product(ortho, list(zip(*ortho))) == unit, "orthogonality")
        order, pivots, growth = factor(ortho)
        check(abs(pivots[-1]*ortho[order[-1]][-1]) == 1, "inverse entry")
        check(growth*max(abs(x) for row in ortho for x in row)**2 >= 1,
              "orthogonal growth lower bound")
        triangular = [[i+2 if i == j else rng.randrange(-7, 8) if i < j else 0
                       for j in range(n)] for i in range(n)]
        order2, pivots2, _ = factor(matrix_product(ortho, triangular))
        check(order2 == order, "flag pivot invariance")
        check(pivots2 == [(i+2)*p for i, p in enumerate(pivots)], "pivot rescaling")
        count += 1
    return count


def endpoint_inputs():
    rng = Random(4189)
    total = 0
    for n in (4, 7, 10, 19):
        for epsilon in (F(1, 2), F(1, 4), F(1, 32), F(1, 4096)):
            q = 1
            while 2**q * epsilon < 32*n and q < n-1:
                q += 1
            tau = epsilon/(16*n)
            lower = [[F(0)] * (n-1) for _ in range(n)]
            for i in range(n):
                for j in range(min(i+1, n-1)):
                    if i == j:
                        lower[i][j] = 1
                    elif i-j <= q:
                        lower[i][j] = -1 + tau * F(rng.randrange(1, 4), 4)
                    else:
                        lower[i][j] = F(rng.choice((-1, 1)), 4*(1+isqrt(n)))
            diff = [[row[j] - (row[j-1] if j else 0) for j in range(n-1)]
                    for row in lower]
            check(all(sum(x*x for x in row) <= 16 for row in diff), "band differences")
            upper = [[(20 if i == j else F(rng.randrange(-2, 3), 3) if i < j else 0)
                      for j in range(n-1)] for i in range(n-1)]
            last = [100 * (1 + F(rng.randrange(-1, 2), 32)*epsilon) for _ in range(n)]
            matrix = [row+[val] for row, val in zip(matrix_product(diff, upper), last)]
            order, pivots, rho = factor(matrix)
            check(order == list(range(n)), "prescribed pivots")
            check(pivots[:-1] == [20] * (n-1), "triangular coordinates")
            check(rho >= (1-epsilon)*2**(n-1), "endpoint construction")
            u = []
            for i in range(n):
                u.append(last[i] - sum(lower[i][j]*u[j] for j in range(i)))
            check(u[-1] == pivots[-1], "path recurrence")
            matrix[0][-1] = -last[0]
            check(factor(matrix)[2] < (1-F(1, 4))*2**(n-1), "cancellation control")
            total += 1
    return total


def derivative_jacobian():
    # The differential of the rectangular LU map is dL U + L dU.
    def determinant(rows):
        rows = [list(map(F, row)) for row in rows]
        det = 1
        for i in range(len(rows)):
            j = next(j for j in range(i, len(rows)) if rows[j][i])
            if i != j:
                rows[i], rows[j] = rows[j], rows[i]
                det *= -1
            pivot = rows[i][i]
            det *= pivot
            for row in rows[i+1:]:
                a = row[i]/pivot
                for c in range(i+1, len(row)):
                    row[c] -= a*rows[i][c]
        return det

    for m, k in ((3, 2), (4, 4), (5, 3), (5, 4)):
        lower = [[int(i == j) if i <= j else F(i+j+1, 3*m) for j in range(k)]
                 for i in range(m)]
        upper = [[j+2 if i == j else i-j if i < j else 0 for j in range(k)]
                 for i in range(k)]
        derivatives = []
        for j in range(k):
            for i in range(m):
                if i <= j:
                    derivatives.append([lower[a][i]*int(b == j)
                                        for a in range(m) for b in range(k)])
                else:
                    derivatives.append([int(a == i)*upper[j][b]
                                        for a in range(m) for b in range(k)])
        value = abs(determinant(derivatives))
        expected = 1
        for j in range(k):
            expected *= (j+2)**(m-j-1)
        check(value == expected, "rectangular chart volume")
        check(value != expected*(k+1), "square-index Jacobian control")
    return 4


def spectral_recursion():
    count = 0
    for n in (1009, 65537, 10**12+39, 10**64+13):
        for budget in (256, 4097, 10000, 10**6):
            r = isqrt(budget-1)+1
            for d in (r, r+2, 3*r, 2*budget, 100*budget):
                if d >= n:
                    continue
                def indices(v):
                    while v < n:
                        yield v
                        v = max(100*v, (v*v+budget-1)//budget)
                path = list(indices(d))
                h = sum(1+F(budget, v) for v in path)
                nxt = max(100*d, (d*d+budget-1)//budget)
                check(h-sum(1+F(budget, v) for v in indices(nxt)) == 1+F(budget, d),
                      "extension telescoping")
                check(1+F(nxt*budget, d*d) <= 102*(1+F(budget, d)), "extension budget")
                check(8*nxt*budget <= 816*(d*budget+d*d), "base budget")
                count += 1
    return count


if __name__ == "__main__":
    for name, fn in (("edge and long-jump counts", edge_counts),
                     ("invariant-disk trajectories", growing_blocks),
                     ("Gaussian-rational trajectories", complex_trajectories),
                     ("orthogonal pivot flags", orthogonal_flags),
                     ("endpoint panels with sign controls", endpoint_inputs),
                     ("full tangent Jacobians", derivative_jacobian),
                     ("spectral budget recursions", spectral_recursion)):
        print(f"{name}: {fn()} passed")
