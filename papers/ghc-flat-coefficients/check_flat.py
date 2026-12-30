"""Integer tests for the flat-period bounds and later differentials."""

from math import comb, isqrt


def check(test, at):
    if not test:
        raise ArithmeticError(at)


def excess(d, p):
    if p < 0:
        raise ValueError(p)
    q = (1 + isqrt(1 + 4 * p * d * (d - 1))) // 2
    return min(p + d - 1 - int(p >= d), max(d - 1, q))


def possible(d, n, k, b, t):
    if not (0 <= b <= k and 0 <= t <= n - 2 - k + b):
        return False
    p = t + k - n + 1
    return p < 0 or (b + 1) * d - n - 1 + t > d * p + excess(d, p)


def test_table():
    n = 602
    for d, b, s, t, L, cost in [
        (3, 250, 50, 64, 20, 47905),
        (3, 300, 100, 135, 28, 428536),
        (4, 250, 100, 120, 38, 9381251),
        (5, 250, 130, 149, 55, 675993780),
        (7, 250, 164, 177, 86, 1262216571096),
    ]:
        best = max(j for j in range(b) if possible(d, n, n - 1, b, j))
        check((s, t, L, cost) == (b - n // d, best, excess(d, best), comb(d + best, d)), d)
    check(603 < 47905, 'hyperplanes')
    for d in range(3, 14):
        for n in range(3, 300):
            b = n // d
            check(not any(possible(d, n, n - 1, b, j) for j in range(b)), (d, n))


def gradings():
    count = 0
    for n in range(3, 18):
        m, v = n - 1, n + 1
        for d in range(3, 9):
            for k in range(2 * m + 1):
                for b in range(k + 1):
                    for t in range(max(0, m - k + b)):
                        if not possible(d, n, k, b, t):
                            continue
                        p = t + k - m
                        check(m - t + 1 >= k - b + 2, (n, k, b, t))
                        for P in range(b, k + 1):
                            Q = k - P
                            h = k + 2
                            x = min(k + 2, v, (Q + 1) * d)
                            y = k + 2 - x
                            j = v + h - x - y
                            deg = (Q + 1) * d - x + (v - x) * (d - 1) + (h - y) * d
                            opp = v * (d - 1) + h * d - (v - t) - deg
                            check(p == v + h - (v - t) - j, (n, k, t, P))
                            check(opp == (P + 1) * d - v + t, (P, d, v, t))
                            check(p < 0 or opp > d * p + excess(d, p), (n, d, b, t, P))
                            count += 1
    return count


def rank(rows):
    # Each row has at most one +1 and at most one -1.
    # With a fixed pivot convention the same property survives elimination.
    pivots = {}
    for row in rows:
        while row:
            i = min(row)
            a = row[i]
            check(abs(a) == 1, row)
            if i not in pivots:
                pivots[i] = {j: x * a for j, x in row.items()}
                break
            for j, x in pivots[i].items():
                z = row.get(j, 0) - a * x
                if z:
                    row[j] = z
                else:
                    row.pop(j, None)
    return len(pivots)


def commuting(center, a, b, drop):
    """Dimension of maps between two Lefschetz strings commuting with L."""
    source = range(a, 2 * center - a + 1, 2)
    target = range(b, 2 * center - b + 1, 2)
    entries = {row for row in source if row - drop in target}
    equations = []
    for row in source:
        eq = {}
        if row in entries and row - drop + 2 in target:
            eq[row] = 1
        if row + 2 in entries:
            eq[row + 2] = -1
        equations.append(eq)
    return len(entries) - rank(equations)


def strings():
    count = 0
    for center in range(18):
        for a in range(center + 1):
            for b in range(center + 1):
                # A first differential can preserve the row.
                check(commuting(center, a, b, 0) == int(a == b), (center, a, b))
                for drop in range(1, 2 * center + 2):
                    check(commuting(center, a, b, drop) == 0, (center, a, b, drop))
                    if a >= drop:
                        check(center - a + 1 <= center - (a - drop), (center, a, drop))
                    count += 1
    return count


if __name__ == '__main__':
    test_table()
    print('Passed table and critical-step checks.')
    print('Admissible grading tests:', gradings())
    print('Lefschetz string pairs with row drop:', strings())
