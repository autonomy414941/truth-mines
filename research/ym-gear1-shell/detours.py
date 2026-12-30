"""Short paths with common ends on the doubled lattice. Coordinates are vertices."""

from functools import lru_cache
from itertools import combinations, product

cache = lru_cache(None)


def move(p, i, d):
    return p[:i] + (p[i] + d,) + p[i + 1 :]


@cache
def center(x):
    return tuple(sum(c) // len(x) for c in zip(*x))


@cache
def axis(x, y):
    return next(j for j in range(len(x)) if x[j] != y[j])


def adjacent(x, y):
    return sum(abs(i - j) for i, j in zip(x, y)) == 2


def circuit(t):
    w = t
    while w:
        for j in range(len(w)):
            if w[j] == w[j - 2]:
                i = (j - 2) % len(w)
                w = (w[i:] + w[:i])[2:]
                break
        else:
            break
    if not w:
        return ()
    return min(q[i:] + q[:i] for q in (w, w[::-1]) for i in range(len(q)) if q[i] == min(w))


def join(p, q):
    if p[0] != q[0] or p[-1] != q[-1]:
        raise ArithmeticError()
    return circuit(p[:-1] + q[:0:-1])


def around(x, A):
    return tuple(move(x, i, 2 * d) for i in A for d in (-1, 1))


def square(n, i, j, a, b):
    x = move(move(n, i, a), j, b)
    y = move(x, i, -2 * a)
    return (x, y, move(y, j, -2 * b), move(x, j, -2 * b))


def sign(q):
    return 1 if axis(q[0], q[1]) < axis(q[0], q[-1]) else -1


@cache
def labels(t):
    n = len(t)
    if n == 0:
        return ("one",)
    if n == 4:
        return ("s", center(t))
    if n == 6:
        for i in range(3):
            v = t[i:] + t[:i]
            if adjacent(v[0], v[3]):
                return ("b", center(v[:4]), center(v[3:] + v[:1]))
        F = [j for j in range(4) if len(set(p[j] for p in t)) > 1]
        r = center(t)
        if len(F) != 3:
            raise ArithmeticError(t)
        for d in product((-1, 1), repeat=3):
            v = r
            for i, h in zip(F, d):
                v = move(v, i, h)
            if v not in t:
                return ("d",) + tuple(move(r, i, h) for i, h in zip(F, d))
    if n == 8:
        for i in range(4):
            v = t[i:] + t[:i]
            if v[0] == v[4]:
                g, h = v[:4], v[4:]
                return ("f", v[0], center(g), center(h), sign(g) * sign(h))
    return ("word", tuple(center((i, j)) for i, j in zip(t, t[1:] + t[:1])))


def diagonals(p, i, j, a=1, b=1):
    """Two direct transports, then five substitutions per leg of each.
    Then the eight common translates of the direct transports."""
    x, y, z, v = square(p, i, j, a, b)
    A = [(x, y, z), (x, v, z)]
    D = A[:]
    pairs = []
    for r, T in enumerate(A):
        for pos in [0, 1]:
            g, h = T[pos : pos + 2]
            k = axis(g, h)
            Q = [r]
            for m in range(4):
                if m == k:
                    continue
                for e in (-2, 2):
                    G, H = move(g, m, e), move(h, m, e)
                    C = T[: pos + 1] + (G, H) + T[pos + 1 :]
                    if any(C[l] == C[l - 2] for l in range(2, 5)):
                        Q.append(1 - r)
                    else:
                        Q.append(len(D))
                        D.append(C)
            pairs.append((center((g, h)), Q))
    for T in A:
        for k in range(4):
            if k in [i, j]:
                continue
            for e in (-2, 2):
                D.append((x,) + tuple(move(u, k, e) for u in T) + (z,))
    if len(set(D)) != 30:
        raise ArithmeticError()
    return D, pairs


if __name__ == "__main__":
    from collections import Counter

    X, L = diagonals((0, 0, 0, 0), 0, 1)
    print(len(X), L)
    print(Counter(labels(join(t, u))[0] for t, u in combinations(X, 2)))
