"""Exact sanity checks for the residue and Gysin formulas, independent of -O."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product


def require(ok):
    if not ok:
        raise ArithmeticError("failed identity")


def collect(terms):
    out = defaultdict(int)
    for x, a in terms:
        out[x] += a
    return {x: a for x, a in out.items() if a}


def neg(x):
    return {v: -a for v, a in x.items()}


# For A = (P^1)^d, J is a tuple of infinity coordinates and x is the
# squarefree monomial in the remaining factors on B_J.
def gysin(c):
    return collect(((J[:k] + J[k + 1:], x | {i}), a * (-1)**k)
                   for (J, x), a in c.items() for k, i in enumerate(J))


def contract(c, i):
    return collect(((tuple(j for j in J if j != i), x), a * (-1)**J.index(i))
                   for (J, x), a in c.items() if i in J)


def lefschetz(c, h):
    return collect(((J, x | {i}), a * t)
                   for (J, x), a in c.items() for i, t in enumerate(h)
                   if i not in x and i not in J)


def signs():
    count = 0
    for d in range(1, 7):
        h = tuple(range(1, d + 1))
        for word in product(range(3), repeat=d):
            J = tuple(i for i in range(d) if word[i] == 1)
            x = frozenset(i for i in range(d) if word[i] == 2)
            c = {(J, x): 1}
            require(not gysin(gysin(c)))
            require(gysin(lefschetz(c, h)) == lefschetz(gysin(c), h))
            for i in range(d):
                require(contract(gysin(c), i) == neg(gysin(contract(c, i))))
                for j in J:
                    require(contract(contract(c, j), i) ==
                            neg(contract(contract(c, i), j)))
            for order in permutations(J):
                p = c
                for i in order:
                    p = contract(p, i)
                inv = sum(i > j for i, j in combinations(order, 2))
                require(p == {((), x): (-1)**inv})
                count += 1
    return count


@lru_cache(None)
def inverse(d):
    # The Boolean incidence matrix between the two central levels.
    k = d // 2
    b = [frozenset(X) for X in combinations(range(d), k)]
    t = [frozenset(X) for X in combinations(range(d), k + 1)]
    n = len(b)
    require(d % 2 and n == len(t))
    M = [[Q(u < v) for u in b] + [Q(i == j) for j in range(n)]
         for i, v in enumerate(t)]
    for i in range(n):
        j = next(j for j in range(i, n) if M[j][i])
        M[i], M[j] = M[j], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(n):
            if i != j and M[j][i]:
                M[j] = [x - M[j][i] * y for x, y in zip(M[j], M[i])]
    return {v: {u: M[i][n + j] for i, u in enumerate(b) if M[i][n + j]}
            for j, v in enumerate(t)}


def linv(c, h):
    # Conjugate by products of h_i to allow unequal positive degrees.
    def weight(u):
        a = 1
        for j in u:
            a *= h[j]
        return a

    def terms():
        for (I, y), a in c.items():
            ids = [j for j in range(len(h)) if j not in I]
            v = frozenset(ids.index(i) for i in y)
            for u, t in inverse(len(ids))[v].items():
                x = frozenset(ids[i] for i in u)
                yield (I, x), (a * t * weight(x)) / weight(y)

    return collect(terms())


def lifts():
    count = nonzero = 0
    for m in range(0, 7, 2):
        for r in range(1, 5):
            n = m + r
            if n < 2:
                continue
            d = n + 1
            h = tuple(range(1, d + 1))
            ks = list(combinations(range(d), r + 1))
            for K in ks if m <= 4 else ks[::max(1, len(ks) // 7)]:
                for X in combinations([j for j in range(d) if j not in K], m // 2):
                    beta = {(K, frozenset(X)): 1}
                    v = gysin(beta)
                    alpha = linv(v, h)
                    require(lefschetz(alpha, h) == v)
                    require(len({I for I, _ in alpha}) == r + 1)
                    require(not lefschetz(gysin(alpha), h))
                    count += 1
                    nonzero += bool(gysin(alpha))
    require(nonzero > 0)
    return count, nonzero


def ranges():
    count = 0
    for n in range(2, 101):
        for r in range(n + 1):
            q, m = n + r, n - r
            require(q - 2 * r == m and q - r == n)
            require(q - 2 * (r + 1) == m - 2 < m - 1)
            require(q + 2 - 2 * (r + 1) == m)
            if r:
                require(q - 2 * (r - 1) == m + 2)
                require(n - r + 1 == m + 1)
            for a in range(m):
                # H_m of projective sources of dimension at most n-1-r.
                if 2 * a >= m:
                    require(n - a >= r + 1)
        s = n - 1
        for a in range(s + 1):
            c = s + 1 - a
            for v in range(2 * a - s):
                require(v < a and 2 * c + 2 * v + 1 <= 2 * s + 1)
                require((2 * a - s - v) + (2 * c + v) == s + 2 <= 2 * (s + 1))
                count += 1
    for b in range(101):
        betti = [1] * 5
        for k in (1, 2):  # new exceptional terms from the b lines
            for j in (0, 1):
                betti[k + j] += b
        require(betti == betti[::-1] and betti[2] - betti[1] == b)
    return count


if __name__ == "__main__":
    print("Signed contractions:", signs())
    print("Coefficient ranges:", ranges(), "and 101 blowup ranks")
    print("Simultaneous lifts, nonzero primitive images:", lifts())
