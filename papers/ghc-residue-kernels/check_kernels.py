"""Residue kernel tests in dimension <= 3 and exact cone calculations."""

from itertools import product
from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("identity failed")


def add(A, B):
    return frozenset(x ^ y for x in A for y in B)


def subspaces(d):
    spaces = {frozenset({0})}
    for x in range(1, 1 << d):
        spaces.update({add(s, (0, x)) for s in spaces if x not in s})
    return sorted(spaces, key=lambda s: (len(s), sorted(s)))


def matrices(d):
    for cols in product(range(1 << d), repeat=d):
        values = [0]
        for c in cols:
            values += [x ^ c for x in values]
        yield tuple(values)


def image(f, s):
    return frozenset(f[x] for x in s)


def preimage(f, s):
    return frozenset(x for x, y in enumerate(f) if y in s)


def cosets(space, sub):
    return frozenset(min(x ^ y for y in sub) for x in space)


def diagrams(d):
    # Exact rows in which i and A are inclusions of images after possible
    # kernels. d and e are quotient maps by the images of i and j.
    # Normalize V' coordinates so L = identity. j is expressed in these
    # coordinates. Include every j and every image of A, N, P and Q.
    all_sub = subspaces(d)
    eq = strict = unrestricted = 0
    for j in matrices(d):
        jker = preimage(j, {0})
        cycles = image(j, range(1 << d))
        pre = {Q: preimage(j, Q) for Q in all_sub}
        for A in all_sub:
            boundary = image(j, A)
            relations = add(A, jker)
            T = cosets(cycles, boundary)
            rep = {}
            for u, v in enumerate(j):
                t = min(v ^ z for z in boundary)
                rep.setdefault(t, u)
                check((u ^ rep[t]) in relations)
            check(T == set(rep))
            check(len(T) * len(relations) == (1 << d))
            for P in all_sub:
                if not relations <= P:
                    continue
                g = {t: min(u ^ z for z in P) for t, u in rep.items()}
                check(set(g.values()) == cosets(range(1 << d), P))
                kg = {t for t in T if not g[t]}
                for N in all_sub:
                    if not boundary <= N:
                        continue
                    kf = T & N
                    unrestricted += 1
                    check((kf == kg) == (pre[N] == P))
                    for Q in all_sub:
                        if N <= Q and pre[Q] <= P:
                            check(kf <= kg)
                            JP = image(j, P)
                            check((kf == kg) == (JP <= N))
                            check(cosets(kg, N) == cosets(JP, N))
                            check(len(cosets(JP, N)) * len(kf) == len(kg))
                            eq += int(kf == kg)
                            strict += int(kf != kg)
    check(eq and strict)
    return unrestricted, eq, strict


def cone():
    # a^3=b^4=0. H^4 has ordered basis a^2, ab, b^2.
    for t in range(10, 111):
        u2 = [t**2 * comb(2, i) for i in range(3)]
        form = [t**3 * comb(3, i) for i in range(3)]
        D = 10 * t**5
        W = [[x * y for y in form] for x in u2]
        check(sum(W[i][i] for i in range(3)) == D > 0)
        for i in range(3):
            check(3 * W[i][0] == W[i][1])
            for j in range(3):
                check(sum(W[i][k] * W[k][j] for k in range(3)) == D * W[i][j])
                for s in range(3):
                    for v in range(3):
                        check(W[i][j] * W[s][v] == W[i][v] * W[s][j])
    betti = [sum(i + j == k for i in range(3) for j in range(4))
             for k in range(6)]
    check(betti[1:3] == [2, 3] and 4 < 2 * (5 - 2))
    print("101 projection matrices of rank one, section dimensions", betti[1:3])


def support():
    count = 0
    for m in range(1, 101):
        for z in range(m, m + 41):
            for i in range(1, m // 2 + 1):
                # bundle and blowup contributions over H_(m-2i)
                check(0 <= m - 2 * i < m and m - 2 * i + i <= m - 1)
            check((2 * z - m) - 2 * (z - m) == m)
        for r in range(1, 31):
            d, q = m + r + 1, m + 2 * r
            check(2 * d - q == m + 2 < 2 * d)
            check(d - (r + 1) == m and d - (r + 2) < m)
            for k in range(r - 2):
                # k extra infinities and r-k old components
                check(m + 3 - (r - k) <= m)
            count += 1
    print("Degree and support ranges:", count)


if __name__ == "__main__":
    for d in range(1, 4):
        print("F2 dimension, comparisons, supported equal and strict:", d, diagrams(d))
    support()
    cone()
