"""Check the translate formulas directly in the m regular representations."""

from itertools import combinations
from math import comb
from random import Random
from smith import v, profile, norm_cost

CAP = 55
rng = Random(8801)


def length(rows, p):
    values = profile(rows, len(rows[0]), p, CAP)
    assert max(values) < CAP
    return sum(values)


def differences(roots, p):
    return sum(v(a-b, p, CAP) for a, b in combinations(roots, 2))


def rank_test(positions, m, p):
    rows = [[comb(a, j) for j in range(m)] for a in positions]
    return not any(profile(rows, m, p, 1))


def norm_row(g, q):
    return [u for u in g for _ in range(q)]


def regular(y, U, h, p, D):
    """Evaluate every permitted translate of p^D, Z, ..., Z^(mq)."""
    m, q, mod = len(y), p**h, p**CAP
    out = []
    for a in U:
        row = [int(i == a) for i in range(q)]*m
        out.append([p**D*x for x in row])
        for _ in range(m*q):
            row = [((1+y[i])*row[i*q+(j+1) % q]-row[i*q+j]) % mod
                   for i in range(m) for j in range(q)]
            out.append(row)
    return out


def order(g, M, p, base):
    return base-length(M+[g], p)


def conductor(y, U, q, p, D):
    mod = p**CAP
    t = [1+x for x in y]
    m = len(t)
    s = [pow(x, q, mod)-1 for x in t]
    N = [sum(pow(x, b, mod) for b in range(q)) % mod for x in t]
    M = [[pow(x, a, mod)*pow(w, j, mod) % mod for x, w in zip(t, s)]
         for a in U for j in range(m)]
    L = [[x*p**D % mod for x in row] for row in M] + [
        [x*w % mod for x, w in zip(row, s)] for row in M]
    lm, ll = length(M, p), length(L, p)

    def cost(g):
        values = [order([x*z % mod for x, z in zip(g, N)], L, p, ll)]
        for r in range(m):
            values.append(order([u*pow(x, r, mod) % mod for u, x in zip(g, t)],
                                M, p, lm))
        return max(values)
    return cost


def short(y, U, q, p):
    a = [x+q*b for x in U for b in range(len(y))]
    scores = [min(differences(S, p) for S in combinations(a, j))
              for j in (len(y), len(y)-1)]
    return scores[0]-scores[1]


def test(p, h, D, powers, U, subgroup=None):
    q = p**h
    y = [(p+1)**i-1 for i in powers]
    d = [v(x, p, CAP) for x in y]
    m = len(y)
    rows = regular(y, U, h, p, D)
    N = [norm_row([int(i == j) for i in range(m)], q) for j in range(m)]
    length0 = length(rows, p)
    length1 = length(rows+N, p)
    index = length0-length1
    costs = [length(rows+N[:i]+N[i+1:], p)-length1 for i in range(m)]
    if m <= q:
        assert (0 in costs) == (norm_cost(p, h, D, m, sum(d)) == 0
                                and rank_test(U, m, p))
    if m < p and D <= h and len(U)*m <= 40:
        assert costs == [short(y, U, q, p)]*m
    if subgroup is not None:
        c = subgroup
        assert set(U) == set(range(0, q, p**c))
        w = max(0, norm_cost(p, h-c, D, m, sum(d)+m*c)-m*c)
        a = c*(m-1)
        assert index == m*a+differences(y, p)+w
        assert costs == [a+min(x, w) for x in d]
    if len(U) == 1:
        assert costs == [h*(m-1)+min(x, max(0, D-h*m)) for x in d]
    if m <= q and rank_test(U, m, p):
        w = norm_cost(p, h, D, m, sum(d))
        assert index == differences(y, p)+w
        assert costs == [min(x, w) for x in d]

    criterion = conductor(y, U, q, p, D)
    for coeffs in ([1], [0, 1], [rng.randint(-20, 20) for _ in y]):
        g = [sum(a*x**j for j, a in enumerate(coeffs)) for x in y]
        assert order(norm_row(g, q), rows, p, length0) == criterion(g)
    return index, costs


if __name__ == "__main__":
    count = 0
    for p, h, D, powers in [(3, 1, 1, [1, 2, 4]), (5, 1, 1, [1, 2, 6, 10]),
                            (5, 1, 4, [1, 2, 3]), (3, 2, 2, [1, 3])]:
        for k in range(1, min(p**h, 5)+1):
            for U in combinations(range(p**h), k):
                test(p, h, D, powers, U)
                count += 1
    print("subsets tested", count)
    for p, h, D, powers in [(3, 1, 4, [1, 2, 3, 9]), (5, 1, 1, [1, 2, 3, 4, 5]),
                            (3, 2, 1, [1, 3, 5, 9]), (3, 2, 7, [1, 3, 5]),
                            (5, 2, 1, [1, 2])]:
        for c in range(h+1):
            r = test(p, h, D, powers, range(0, p**h, p**c), c)
            print("p,h,D,m,c =", (p, h, D, len(powers), c), "index, costs", r)
    # The n=24 rank-four example. Test the literal tuple t_i=1.
    for m in (4, 5):
        for powers in combinations(range(1, 6), m):
            y = [6**i-1 for i in powers]
            rows = regular(y, range(m), 1, 5, 1)
            cost = order(norm_row([1]*m, 5), rows, 5, length(rows, 5))
            assert cost == m-4
            print("n=24", powers, "least power of 5 clearing all ones", cost)
    assert test(5, 2, 1, [1, 2], (0, 5))[1] == [1, 1]
    assert test(5, 2, 1, [1, 2], (0, 1))[1] == [0, 0]
