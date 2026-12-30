"""Charge the three families of two four-cycles and a spin-one connector."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from functools import lru_cache
from math import isqrt
import subprocess, sys


def check(z, s):
    if not z:
        raise ValueError(s)


def step(x, i):
    return x[:i] + ((x[i] + 1) % 4,) + x[i + 1 :]


def edge(x, i):
    return tuple(sorted([x, step(x, i)]))


def direction(e):
    return next(i for i, (u, v) in enumerate(zip(*e)) if u != v)


def loops3():
    for x in product(range(4), repeat=3):
        for i, j in combinations(range(3), 2):
            yield frozenset(
                [edge(x, i), edge(x, j), edge(step(x, i), j), edge(step(x, j), i)]
            )
        for i in range(3):
            if not x[i]:
                y = x
                w = set()
                for k in range(4):
                    w.add(edge(y, i))
                    y = step(y, i)
                yield frozenset(w)


def bit(x, i):
    return 1 << (2 * (4 * x[0] + x[1]) + i)


def mask(w):
    def one(e):
        i = direction(e)
        check(i < 2, "axis")
        x, y = e
        return bit(x if step(x, i) == y else y, i)

    return sum(one(e) for e in w)


def inventory():
    at = {x: [] for x in product(range(4), repeat=3)}
    for w in loops3():
        for p in {x for e in w for x in e}:
            at[p].append(w)
    count = Counter()
    R = [Counter() for i in range(3)]
    for x in at:
        for i in range(3):
            e = edge(x, i)
            y = step(x, i)
            A = [w for w in at[x] if e not in w]
            B = [w for w in at[y] if e not in w]
            check(len(A) == len(B) == 10, "number of arms")
            for a, b in product(A, B):
                W = a | b
                check(len(W) == 8 and len({v for l in W for v in l}) == 8, "disjoint")
                d = Counter(map(direction, W))
                if not d[i]:
                    count[1] += 1
                    if i == 2 and x[2] == 0:
                        R[1][mask(a), mask(b), 4 * x[0] + x[1]] += 1
                elif len(d) == 2:
                    count[0] += 1
                    if i != 2 and 2 not in d and x[2] == 0:
                        R[0][mask(W), 0, -1] += 1
                else:
                    count[2] += 1
                    k = [j for j in range(3) if j != i and d[j] == 2]
                    check(len(k) in (1, 2), "vertical choices")
                    if 2 not in k or {u[2] for l in W for u in l} != {0, 1}:
                        continue
                    u, v = [
                        mask(l for l in W if direction(l) != 2 and l[0][2] == j)
                        for j in [0, 1]
                    ]
                    check(sorted([u.bit_count(), v.bit_count()]) == [1, 5], "bits")
                    R[2][u, v, mask([e])] += 2 // len(k)
    check([count[t] for t in range(3)] == [3072, 6912, 9216], "families")
    for i, a in enumerate(R):
        check(12 * sum(a.values()) == count[i] * (2 if i == 2 else 1), "split")
    return R


P = list(product(range(4), repeat=2))
square = [bit(x, 0) ^ bit(x, 1) ^ bit(step(x, 0), 1) ^ bit(step(x, 1), 0) for x in P]
end = [sum(bit(x, i) for x in P if x[i] == 3) for i in range(2)]


def winding(m):
    return sum((m & x).bit_count() % 2 for x in end)


def images():
    for base in P:
        for s, t, a in product([-1, 1], [-1, 1], [0, 1]):

            def move(x):
                return tuple((base[j] + [s, t][j] * x[j ^ a]) % 4 for j in range(2))

            def corner(x, j):
                y = move(x)
                z = move(step(x, j))
                i = j ^ a
                return bit(y if step(y, i) == z else z, i)

            yield [corner(x, i) for x in P for i in range(2)]


M = list(images())


@lru_cache(None)
def sym(m):
    out = [0] * 128
    while m:
        k = (m & -m).bit_length() - 1
        out = [s + z[k] for s, z in zip(out, M)]
        m ^= 1 << k
    return tuple(out)


@lru_cache(None)
def labels(t, z, h, k, c):
    # t,z relative arm masks, h,k are connector exceptions inside t,z
    tx, zx, hx, kx = map(sym, (t, z, h, k))
    return min(
        min((a, b, d, e, c), (b, a, e, d, c)) for a, b, d, e in zip(tx, zx, hx, kx)
    )


def key(a, b, f):
    p, q, e = a
    r, s, g = b
    t = p ^ r
    z = q ^ s
    c = int(e == g) if f == 1 else (2 if p.bit_count() == r.bit_count() else 0)
    if f == 1:
        return labels(t, z, 0, 0, c)
    h = (e if p.bit_count() == 5 else 0) | (g if r.bit_count() == 5 else 0)
    k = (e if q.bit_count() == 5 else 0) | (g if s.bit_count() == 5 else 0)
    return labels(t, z, h & t, k & z, c)


def group(data, n):
    return [
        u
        for u in data
        if winding(u[0] ^ u[1]) == n
        and (n != 1 or (end[0] & (u[0] ^ u[1])).bit_count() % 2)
    ]


def tasks(D):
    L = set()
    for j in [1, 2]:
        for n in range(3):
            A = group(D[j], n)
            L.update(key(x, y, j) for s, x in enumerate(A) for y in A[: s + 1])
            print("queue", j, n, len(A), len(L), flush=True)
    return sorted(L)


S = 10**12


def root(x):
    a = isqrt(x)
    return a + int(a * a < x)


def ceil(x):
    return -((-x) // 1)


def cube(x):
    a, b = 0, 10**6 * S
    while b > a + 1:
        mid = (a + b) // 2
        if mid**3 >= x * S**3:
            b = mid
        else:
            a = mid
    check(b**3 >= x * S**3, "radical")
    return Q(b, S)


faces = {0: 0}
for z in square[:15]:
    faces.update({k ^ z: r + 1 for k, r in faces.items()})
check(len(faces) == 32768, "parities")


def pricegrid(queries, x, y, d):
    ds = [ceil(S * v) for v in d]
    ds += ds[-2::-1]
    coeff = [[root(a * b) for b in ds] for a in ds]
    disc = Q(".558")
    check(disc * disc >= (1 + 3 * x * x) / 4, "private")
    W = [[ceil(S * 4 * x**k * disc**j) for j in range(3)] for k in range(33)]
    tab = {}
    for u, v, h, k, c in queries:
        t = u ^ v
        check(t in faces, "sector")
        a, b = u & ~h, v & ~k
        value = 0
        for m, r in faces.items():
            n = m ^ t
            l = (m ^ u).bit_count()
            if l:
                g = W[l][bool(m & a) + bool(n & b)]
            else:
                z = [0, Q(4, 3), 1][c]
                g = ceil(S * (z + (4 - z) * y))
            value += g * coeff[r][faces[n]]
        tab[u, v, h, k, c] = (value + S - 1) // S
    return tab


def bound(D, table, d):
    rates = []
    d = d + d[-2::-1]
    for i in range(3):
        row = []
        for n in range(3):
            A = group(D[i], n)
            check(
                (len(A) * (2 if n == 1 else 1))
                == sum(winding(p ^ q) == n for p, q, e in D[i]),
                "split",
            )
            if not A:
                row.append((Q(0), Q(0)))
                continue
            Z = [[0] * len(A) for u in A]
            for j, u in enumerate(A):
                for l in range(j + 1):
                    v = A[l]
                    w = D[i][u] * D[i][v]
                    if i:
                        a = table[key(u, v, i)]
                        b = root(a * a * w)
                        if i == 2:
                            b = (b + 1) // 2
                    else:
                        b = root(ceil(S * S * Q(5 * w, 4) * d[faces[u[0] ^ v[0]]]))
                    Z[j][l] = Z[l][j] = b
            L = max(map(sum, Z))
            for _ in range(5):
                if not _:
                    weights = [S] * len(A)
                q = [sum(v * w for v, w in zip(z, weights)) for z in Z]
                L = min(L, max((h + w - 1) // w for h, w in zip(q, weights)))
                weights = [max(1, k * S // max(q)) for k in q]
            C = actual(A, Z, i, n)
            row.append((Q(L, S), cube(Q(4 * C, S**3))))
            print(i, n, len(A), *[round(float(b), 4) for b in row[-1]], flush=True)
        rates.append(row)
    return rates


def settings(h):
    if h == 120:
        d = list(
            map(
                Q,
                "1.539186 .483178 .151679 .047615 .014949 .004697 .001488 .000508 .000291".split(),
            )
        )
        x, y = map(Q, [".283479", ".0552"])
        r, R, T, k = map(Q, [".021", "1.42", "1.49", "6.25"])
    else:
        d = list(
            map(
                Q,
                "1.519450 .470232 .145525 .045037 .013939 .004318 .001348 .000453 .000256".split(),
            )
        )
        x, y = map(Q, [".281367", ".0543"])
        r, R, T, k = map(Q, [".020", "1.39", "1.46", "5.56"])
    return d, x, y, r, R, T, k


def test():
    D = inventory()
    queries = tasks(D)
    for h in (120, 119):
        d, x, y, r, R, T, k = settings(h)
        table = pricegrid(queries, x, y, d)
        B = bound(D, table, d)
        opp = k * (
            r + r * r * (R - 1 + 2 * Q(root(ceil(S * S * (R - 1))), S)) + r**4 * (R - 1)
        )
        c = [T, 2 * (R + opp), 2 * (R + opp)]
        a = 4 * x**8 * y / 3 / Q(".96")
        p = [
            [a * (3 - n) * sum(c[i] * B[i][n][t] for i in range(3)) for t in [0, 1]]
            for n in range(3)
        ]
        from bellcert import rows

        for vals, cap in zip(p, rows(h)[0]):
            check(
                all(v <= u for v, u in zip(vals, cap[3:])),
                ("connector price", vals, cap),
            )
        print(
            "cost",
            h,
            *[[float(z) for z in row] for row in p],
            float(cube(sum(row[1] ** 3 * w for row, w in zip(p, [1, 3, 3])))),
            flush=True,
        )


def positions():
    for base in P:
        for s, t, a in product([-1, 1], [-1, 1], [0, 1]):
            yield [
                4 * ((base[0] + s * x[a]) % 4) + (base[1] + t * x[1 ^ a]) % 4 for x in P
            ]


sites = list(positions())


def actual(A, Z, f, n):
    names = {a: j for j, a in enumerate(A)}
    length = len(A)
    trans = []
    for m in range(128):
        for b in range(2 if f else 1):

            def mapping(a):
                u, v, k = a
                w = [sym(u)[m], sym(v)[m]]
                key = (
                    w[b],
                    w[1 ^ b],
                    -1 if f == 0 else sites[m][k] if f == 1 else sym(k)[m],
                )
                return names.get(key, -1)

            seq = list(map(mapping, A))
            if -1 not in seq:
                check(len(set(seq)) == length, "perm")
                trans.append(seq)
    # Verify invariance on the entries for generators, closing indices by transitivity.
    parent = list(range(length))

    def owner(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for perm in trans:
        if all(owner(i) == owner(perm[i]) for i in range(length)):
            continue
        for a, b in enumerate(perm):
            parent[owner(a)] = owner(b)
            check([Z[b][u] for u in perm] == Z[a], "symmetry")
    t = 0
    C = Counter(map(owner, range(length)))
    for i, r in C.items():
        z = Z[i]
        t += r * sum(x * sum(y * q for y, q in zip(z, w)) for x, w in zip(z, Z))
    return t


if __name__ == "__main__":
    test()
