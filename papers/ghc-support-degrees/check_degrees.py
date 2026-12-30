"""Integer bounds via sectional ranks. Python standard library."""

from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def setup(n, d):
    c = n // d
    w = n - 1 - 2 * c
    k = w + c
    s = c + 1
    a = (c + 1) * d - n - 1
    g = comb(n + a, a) - (n + 1 if a == d - 1 else 0)
    check(c >= 1 and w >= 1 and g > 0 and k + s == n, (n, d))
    return w, k, s, g


def h(n, a):
    return comb(n + a, a)


def next_term(k, s, d, lower):
    """Smallest integer passing the necessary tests at index t."""
    t = len(lower)
    ell = min(t, d)
    gap = [h(k + s, j) - h(k, j) - (j == d) for j in range(1, ell + 1)]

    def fits(z):
        cap = [(z - lower[t % j]) // (t // j) for j in range(1, ell + 1)]
        for b in range(1, ell + 1):
            if sum(h(k - 1, b - j) * cap[j - 1] for j in range(1, b + 1)) < gap[b - 1]:
                return False
        return True

    first = max([s * t] + [lower[i] + lower[t - i] for i in range(1, t)])
    lo, hi = first - 1, first
    while not fits(hi):
        hi *= 2
    while hi - lo > 1:
        x = (hi + lo) // 2
        if fits(x):
            hi = x
        else:
            lo = x
    return hi


@lru_cache(None)
def threshold(n, d, refined=True, multiple=True):
    w, k, s, g = setup(n, d)
    step = d if multiple else 1
    lower = [0]
    agg = 0
    weight = 0
    for t in range(1, w + g + 1):
        z = next_term(k, s, d, lower) if refined else s * t
        if t > w and z + 1 >= candidate:
            return step * ((candidate + step - 1) // step)
        lower.append(z)
        if t >= w:
            row = comb(t - 1, w - 1)
            weight += row
            agg += row * (z + 1)
            candidate = (agg + g + weight - 1) // weight
    raise ArithmeticError((n, d, "termination"))


def example(n, d):
    w, k, s, g = setup(n, d)
    return (n, d, s - 1, w, g, threshold(n, d, False), threshold(n, d, True))

def simultaneous(n, d, D, cut=None):
    """Maximum formal genus allowed by all rank tests up to degree cut."""
    w, k, s, g = setup(n, d)
    cut = min(w, d) if cut is None else min(cut, w, d)
    M = D - 1
    cap = [0] + [(M - 1 - s * (w % j)) // (w // j) for j in range(1, cut + 1)]
    lower = [0]
    for _ in range(cut):
        lower.append(next_term(k, s, d, lower))
    best, witness = 0, []
    nodes = 0

    def extend(b):
        fixed = len(b)
        t = fixed
        while b[-1] < M:
            z = max(b[j] + b[t-j] for j in range(1, fixed)) if fixed > 1 else t * s
            b.append(min(M, z))
            t += 1
        return sum(comb(i - 1, w - 1) * (M - b[i]) for i in range(w, len(b)))

    def search(b):
        nonlocal best, witness, nodes
        nodes += 1
        j = len(b)
        ub = extend(b.copy())
        if ub <= best:
            return
        if j > cut:
            best, witness = ub, b
            return
        gap = h(k + s, j) - h(k, j) - (j == d)
        need = gap - sum(h(k - 1, j - i) * b[i] for i in range(1, j))
        lo = max([lower[j], need] + [b[i] + b[j - i] for i in range(1, j)])
        for z in range(lo, cap[j] + 1):
            search(b + [z])

    search([0])
    return best, witness, nodes


def classical_value(w, s, D):
    lam, rem = divmod(D - 1, s)
    return s * comb(lam, w + 1) + rem * comb(lam, w)


def table():
    for data in [
        (6, 3, 2, 1, 21, 15, 18, 18),
        (8, 3, 2, 3, 1, 12, 15, 15),
        (13, 3, 4, 4, 14, 30, 39, 42),
        (18, 3, 6, 5, 171, 57, 84, 84),
        (56, 3, 18, 19, 1, 363, 561, 564),
        (60, 3, 20, 19, 1830, 450, 702, 702),
        (8, 4, 2, 3, 156, 24, 36, 36),
        (32, 4, 8, 15, 6512, 172, 276, 280),
        (10, 5, 2, 5, 990, 35, 50, 50),
        (20, 5, 4, 11, 10605, 85, 130, 130),
        (23, 5, 4, 14, 24, 80, 120, 125),
        (24, 5, 4, 15, 1, 80, 120, 125),
        (41, 5, 8, 24, 13244, 250, 405, 410),
        (53, 5, 10, 32, 54, 370, 590, 600),
        (100, 5, 20, 59, 4598025, 1335, 2180, 2180),
        (14, 7, 2, 9, 38745, 56, 84, 84),
    ]:
        row = example(*data[:2])
        check(row == data[:-1], ("example", row, data))
        n, d, _, _, g, _, individual, joint = data
        values = [simultaneous(n, d, D)[0] for D in range(individual, joint + d, d)]
        check(all(u < g for u in values[:-1]) and values[-1] >= g, ("joint", data, values))
        if (n, d) == (53, 5):
            check(values == [14, 50, 215], values)
        if (n, d) == (13, 3):
            check(values == [12, 27], values)
        print(data, values)


def thresholds():
    count = 0
    for d in range(3, 11):
        for n in range(max(d, 4), 61):
            w, k, s, g = setup(n, d)
            D0, D = example(n, d)[-2:]
            check(D >= D0 >= w * s + 2, ("baseline", n, d))
            check(classical_value(w, s, D0) >= g, ("classical", n, d))
            check(classical_value(w, s, D0 - d) < g, ("first", n, d))
            A_num = h(n, d) - h(k, d) - 1
            A_den = comb(k + d, d - 1)
            B = (A_num + A_den) // A_den
            lower = [0]
            while lower[-1] < D - 1:
                z = next_term(k, s, d, lower)
                t = len(lower)
                check(z <= B * t, ("slope", n, d, t))
                if t >= d:
                    check(z * A_den >= (t - d + 1) * A_num, ("slope lower", n, d, t))
                lower.append(z)

            def rhs(x):
                return sum(comb(t - 1, w - 1) * max(0, x - 1 - z)
                           for t, z in enumerate(lower) if t >= w)

            check(rhs(D) >= g > rhs(D - d), ("refined minimality", n, d))
            count += 1
    return count


def rank_tests():
    """Enumerate small superadditive ranks, with all Hilbert constraints imposed."""
    valid = count = 0
    for k, s, d in [(3, 3, 3), (4, 3, 3), (5, 3, 4), (5, 4, 3)]:
        lower = [0]
        for t in range(1, 6):
            lower.append(next_term(k, s, d, lower))
        for slack in combinations_with_replacement(range(14), 5):
            b = [0] + [s * i + z for i, z in enumerate(slack, start=1)]
            for t in range(1, len(b)):
                count += 1
                if any(b[i] + b[t - i] > b[t] for i in range(1, t)):
                    break
                if t <= d:
                    implied = sum(h(k - 1, t - j) * (b[j] + 1) for j in range(t + 1))
                    if implied < h(k + s, t) - (t == d):
                        break
                valid += 1
                check(b[t] >= lower[t], ("rank", k, s, d, t, b, lower))
    check(valid > 1000, ("small tests", valid))
    return count, valid


if __name__ == "__main__":
    table()
    print("Threshold pairs:", thresholds())
    print("Rank prefixes considered and feasible:", rank_tests())
