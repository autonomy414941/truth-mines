"""Numerical checks for cubic slices, with forward-difference certificates."""
from math import comb


def check(statement, *data):
    if not statement:
        raise ValueError(data)


def pos_tail(p, base):
    # Each submitted function is a polynomial of degree at most three.
    # p(base+x) has coefficients Delta^i p(base) in the binomial basis.
    row = [p(base + j) for j in range(7)]
    result = []
    while row:
        result.append(row[0])
        row = [b - a for a, b in zip(row, row[1:])]
    check(result[0] > 0 and min(result) >= 0 and not any(result[4:]), result)
    return result[:4]


def endpoint(c):
    if c == 6:
        return 18
    if c == 7:
        return 22
    return 3 * c + 2


def parameters(c, n):
    return (c + 4) * (n - c - 3)


def needed(c, n):
    return n - 1 - 2 * c


def limit(c):
    return parameters(c, endpoint(c)) - needed(c, endpoint(c))


def planes(c, n):
    return (c + 1) * (n - c) - comb(c + 3, 3)


def scrolls(c, n):
    return ((c + 3) * (n - c - 2) + 6 * (c + 3) - 12
            - comb(c + 3, 3) - 2 * comb(c + 2, 2))


def hilbert(t, b, e):
    return comb(t + e, e) + (b - t) * comb(t + e - 1, e - 1)


def singular(c, i, j):
    s, b, u = c - 2, c - 2 + i, c - 2 + j
    return (hilbert(u, b, 3) + max(0, 5 - i - j) * hilbert(s, b, 2)
            - (b + 1) * (5 - i))


def jet_cost(c, e):
    a, q = c + 1, comb(c + 2, 2)
    return (comb(c + 3, 3) + 3 * q - 3 * a - e * (a - e)
            - comb(e + 2, 3) - (3 - e) * (q - 3) - 9)


def ranks(c, r):
    h = [1, r, r, 1]
    for _ in range(c - 2):
        h = [sum(h[:i+1]) for i in range(4)]
    return h[-1]


def singular_estimate():
    for c in (6, 7, 8):
        d = parameters(c, endpoint(c))
        possible = []
        for i in range(6):
            row = [singular(c, i, j) for j in range(i + 1)]
            possible.extend((i, j) for j in range(i+1) if row[j] <= d)
            print("singular", c, i, row)
        check(possible == ([(0, 0), (2, 2)] if c < 8 else [(2, 2)]), c)
        if c <= 7:
            check(planes(c, endpoint(c)) == 0, c)
            rank = c + 1
            check(3 * hilbert(c - 2, c, 2) > 6 * rank - 12 + 3 * (endpoint(c) - c - 3), c)
            check(d - singular(c, 0, 0) < 6, c)
        else:
            check(planes(c, endpoint(c)) < 0, c)
    tails = []
    for i in range(6):
        for j in range(i + 1):
            tails.append(pos_tail(
                lambda c: singular(c, i, j) - parameters(c, 3 * c + 2), 9
            ))
    print("singular coefficient minima", [min(u) for u in zip(*tails)])


def strata():
    for c in range(6, 11):
        n = endpoint(c)
        x = limit(c)
        r3, r4, r5 = (ranks(c, r) for r in range(3, 6))
        check(r5 > x, c)
        check(jet_cost(c, 2) > x and jet_cost(c, 3) > x, c)
        check(x - jet_cost(c, 1) <= c - 2, c)
        check(scrolls(c, n) < 0 and planes(c, n) <= 0, c)
        s, left = c - 2, x - r4
        if left >= 0:
            check(left <= 2 * s, c)
            check(left < comb(s + 1, 2), c)
            check(left + c + 2 < comb(s+1, 2) + 2*s + 1, c)
        print("period", c, n, x, r3, r4, r5, *(jet_cost(c, e) for e in range(1, 4)))
    funcs = {
        "plane miss": lambda c: needed(c, 3*c + 2) - planes(c, 3*c+2),
        "no planes": lambda c: -planes(c, 3*c+2),
        "no scrolls": lambda c: -scrolls(c, 3*c+2),
        "rank three": lambda c: (comb(c+3, 3)-3*(c+1)) - limit(c),
    }
    for k, p in funcs.items():
        print("tail", k, pos_tail(p, 11 if k == "rank three" else 8))


def plane_threshold():
    total = 0
    for c in range(1, 301):
        for n in range(3*c, 3*c+3):
            enough = planes(c, n) >= needed(c, n)
            check(enough == (6*n >= c*c+12*c+5), c, n)
            check(enough == (c < 6 or (c == 6 and n >= 19) or (c == 7 and n == 23)), c, n)
            total += 1
        if c >= 6:
            for r in (3, 4, 5):
                check(ranks(c, r) == comb(c+3, 3)-3*(c+1)+(r-3)*(c-2)*(c+1)//2, c, r)
    print("plane thresholds", total)


if __name__ == "__main__":
    plane_threshold()
    singular_estimate()
    strata()
