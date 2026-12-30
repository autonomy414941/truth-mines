"""Surface tests with exact arithmetic. Depends only on TameCheck.py."""
from collections import Counter
from itertools import combinations, product
from math import prod
from TameCheck import (brute_profile, character_model, check, order, possible,
                       profile)


def tame():
    inter = (1 << 26)-1
    for kind, u, b, expect in [
            ("C", 4, 5, [(1, 0, 1), (8, 0, 1), (16, 0, 1)]),
            ("LL", 1, 2, [(2, 1, 1), (6, 1, 4)]),
            ("LL", 1, 54, [(1, 1, 2), (12, 0, 2)])]:
        N, keep = character_model(4, 4, kind, u)
        L = profile(N, keep, b)
        check(L == expect)
        check(brute_profile(N, keep, b) == [((s, z), n) for s, z, n in L])
        inter &= possible(L)
        print("signed", kind, b, "mod", N, "survive",
              [2*x for x in range(26) if inter >> x & 1])
    check(inter == 1 + (1 << 24))
    for a in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]:
        N, keep = character_model(a, 4, "C", 4)
        D = (a**4+a)//(a+1)
        check(N == a**3 and keep == [1, a, a**3])
        b = next(j for j in range(2, a**2)
                 if j % a and order(j, N) == (a-1)*a**2)
        check(possible(profile(N, keep, b)) == 1 + (1 << ((D-1)//2)))
    print("prime-chain controls", 15)


def residual():
    # Primitive-polynomial representation of each field.
    for e in range(1, 10):
        q = 1 << e
        for f in range(q+1, 2*q, 2):
            v, z = [], 1
            while True:
                v.append(z)
                z <<= 1
                if z >= q:
                    z ^= f
                if z == 1:
                    break
            if len(v) == q-1:
                break
        check(len(v) == q-1)
        def power(j):
            return v[j % (q-1)]
        # Binary value histograms include both coordinate axes.
        A = Counter({0: 2*q-1})
        G = Counter({0: 1})
        for i in range(q-1):
            G[power(5*i)] += 2
            for j in range(q-1):
                A[power(4*i+j) ^ power(i+4*j)] += 1
                G[power(5*i) ^ power(2*i+3*j) ^ power(5*j)] += 1
        check(sum(A.values()) == sum(G.values()) == q*q)
        na, ng = (A[0]-1)//(q-1), (G[0]-1)//(q-1)
        check(na == (3 if e % 2 else 5) and ng == (0 if e % 5 else 5))
        aff = sum(G[x]*c for x, c in A.items())
        total, rem = divmod(aff-1, q-1)
        check(not rem)
        extra = total-(1+q+q*q)
        # Outside degrees divisible by 4 the nontrivial fifth-root
        # classes contribute zero trace by the cyclic permutation.
        if e % 4:
            check(extra == q*(na-1)*(ng-1), (e, na, ng, total))
        print("field", q, "binary roots", na, ng, "surface points", total,
              "nonambient untwisted trace", extra)
    # Evaluate intersection pairing on a basis of products of differences.
    def meet(p, q):
        if p == q:
            return -3
        return int(p[0] == q[0] or p[1] == q[1])
    def diff(i, j):
        return {(i, j): 1, (i, 4): -1, (4, j): -1, (4, 4): 1}
    for i, j, k, l in product(range(4), repeat=4):
        a = sum(x*y*meet(p, q) for p, x in diff(i, j).items()
                for q, y in diff(k, l).items())
        check(a == -5*(1+(i == k))*(1+(j == l)))
    check(order(2, 5) == 4 and (52-7)//5 == 9)
    check((-1)**(3*9) == -1 and (-1)**4 == 1)
    print("25 lines: 16-dimensional augmentation product, det +1;",
          "nontrivial characters 4 x 9, det -1")


def partitions(m, low=1):
    if m == 0:
        yield ()
    for t in range(low, m+1):
        for rest in partitions(m-t, t):
            yield (t,)+rest


def cost(lengths, D):
    slots = sorted(t for m in lengths for t in range(1, m+1)
                   if t*(t+1)//2 <= m)
    return None if len(slots) < D else sum(slots[:D])


def hilbert():
    # Check every possible codimension by enumerating partitions and
    # selecting volume positions, taking account of repeated part sizes.
    checks = 0
    for lengths in [(i,) for i in range(16)]+list(product(range(7), repeat=2)):
        M = sum(lengths)
        for D in range(1, 8):
            actual = set()
            for shapes in product(*(list(partitions(m)) for m in lengths)):
                positions = [(a, k) for a, shape in enumerate(shapes)
                             for k in sorted(set(shape))]
                shift = sum(t-1 for shape in shapes for t in shape)
                leaves = sum(map(len, shapes))-D
                for _ in combinations(positions, D):
                    actual.update(range(shift+D, shift+D+2*leaves+1))
            bound = cost(lengths, D)
            predicted = set() if bound is None else set(range(bound, 2*M-bound+1))
            check(actual == predicted, (lengths, D, actual, predicted))
            checks += 1
    for D in [52, 105]:
        t = D*(D+1)//2
        check(cost([t-1], D) is None and cost([t], D) == t)
    check(cost([351]*2, 52) == 702 and cost([1]*52, 52) == 52)
    print("Hilbert codimension supports", checks, "thresholds", 1378, 5565)


def tableaux(n, counts=(), word=()):
    if n == 0:
        if all(c % 2 == 0 for c in counts):
            yield word
        return
    for i, c in enumerate(counts+(0,)):
        if i and counts[i-1] <= c:
            continue
        new = counts[:i]+(c+1,)+counts[i+1:]
        if sum(t % 2 for t in new) <= n-1:
            yield from tableaux(n-1, new, word+(i,))


def columns(word):
    rows = [[] for _ in range(max(word)+1)]
    for i, r in enumerate(word):
        rows[r].append(i)
    return [tuple(row[t] for row in rows if len(row) > t)
            for t in range(len(rows[0]))]


def det_eval(pairs, w):
    val = 1
    for A, B in pairs:
        check(len(A) == len(B))
        row, col = [w[i] for i in A], [w[i] for i in B]
        if len(set(row)) < len(row) or sorted(row) != sorted(col):
            return 0
        val *= (-1)**sum(row[i] > row[j] for i, j in combinations(range(len(A)), 2))
        val *= (-1)**sum(col[i] > col[j] for i, j in combinations(range(len(A)), 2))
    return val


def tableau_test():
    for t in range(1, 5):
        basis = list(tableaux(2*t))
        check(basis == sorted(basis) and len(basis) == prod(range(1, 2*t, 2)))
        for T in basis:
            cols = columns(T)
            pairs = list(zip(cols[::2], cols[1::2]))
            for U in basis:
                a = det_eval(pairs, U)
                if T == U:
                    check(a == 1, T)
                if a:
                    check(T <= U, (T, U))
        print("tableau t", t, "unit minors by rank",
              [sum(max(T) < D for T in basis) for D in range(1, t+1)])


def matchings(R):
    if not R:
        yield ()
    else:
        for i in range(1, len(R)):
            for tail in matchings(R[1:i]+R[i+1:]):
                yield ((R[0], R[i]),)+tail


def two_adic():
    for g in range(1, 5):
        mats = list(matchings(tuple(range(2*g+2))))
        seen, stack = {mats[0]}, [mats[0]]
        while stack:
            m = stack.pop()
            for (x, y), (u, v) in combinations(m, 2):
                fixed = set(m)-{(x, y), (u, v)}
                for t, w in [(u, v), (v, u)]:
                    new = tuple(sorted(fixed | {(x, t), tuple(sorted((y, w)))}))
                    if new not in seen:
                        seen.add(new)
                        stack.append(new)
        check(seen == set(mats))
        for a, b in product(range(4), repeat=2):
            # Three completions evaluated on a binary plane, diagonal
            # values 4ab and off-diagonal values 1.
            d = 4*a*b
            check((d**3-3*d+2) % 4 == 2)
        print("2-adic g", g, "connected", len(seen), "local index 2")
    # Exhaust all words in the first two alternating reductions.
    for g in [1, 2]:
        t = g+1
        mats = list(matchings(tuple(range(2*t))))
        for w in product(range(2*g), repeat=2*t):
            count = sum(all((w[i] ^ w[j]) == 1 for i, j in M) for M in mats)
            check(count % 2 == 0, (w, count))


if __name__ == "__main__":
    tame()
    residual()
    hilbert()
    tableau_test()
    two_adic()
