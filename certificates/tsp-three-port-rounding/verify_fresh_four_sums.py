"""Exact fixture replay for cap-avoiding fresh four-sum lifts."""
from itertools import product
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


def matchings(edges, n):
    def visit(mask, stack):
        if mask == (1 << n) - 1:
            yield tuple(sorted(stack))
            return
        a = next(i for i in range(n) if not mask >> i & 1)
        for j, (x, y) in enumerate(edges):
            if a == x or a == y:
                b = x ^ y ^ a
                if not mask >> b & 1:
                    yield from visit(mask | (1 << a) | (1 << b), (*stack, j))
    return sorted(visit(0, ()))


def components(edges, matching, n, deleted=()):
    labels = {}
    left = set(range(n)) - set(deleted)
    k = 0
    while left:
        queue = [min(left)]
        left.remove(queue[0])
        for a in queue:
            labels[a] = k
            for i, (x, y) in enumerate(edges):
                if i not in matching and (a == x or a == y):
                    b = x ^ y ^ a
                    if b in left:
                        left.remove(b)
                        queue.append(b)
        k += 1
    return labels, k


def verify_cube(negative):
    edges = [(i, j) for i in range(8) for j in range(i+1, 8) if (i ^ j).bit_count() == 1]
    states = matchings(edges, 8)
    check(len(states) == 9, "cube matching census")
    expected = [
        ((), (5, 8, 11)), ((), (9, 10)), ((), (6, 7)),
        ((1, 3), ()), ((1, 3), (9, 10)), ((1, 4), ()),
        ((2, 3), ()), ((2, 4), ()), ((2, 4), (6, 7)),
    ]
    if negative:
        expected[1] = ((), (8, 10))
    for S, (mask, candidates) in zip(states, expected, strict=True):
        z, _ = components(edges, S, 8)
        zz, _ = components(edges, S, 8, (0, 1))
        actual_mask = tuple(i for i in S if 1 <= i <= 4)
        c = zz if not mask and z[0] == z[1] else z
        check(actual_mask == mask, "nonempty mask table")
        check(tuple(i for i in S if i >= 5 and c[edges[i][0]] != c[edges[i][1]]) == candidates,
              "fresh candidate table")
    count = 0
    for m in (6, 12, 18):
        for a, r, s in product(range(m+1), repeat=3):
            u, v = a-r, a-s
            weights = [m-u-v, u, v, u, r, m-a, m-a, v, s]
            if min(weights) < 0:
                continue
            for j, (x, y) in enumerate(edges):
                check(sum(w for S,w in zip(states,weights,strict=True) if j in S) == m,
                      "cube edge marginal")
                if j < 5:
                    continue
                A = [i for i,e in enumerate(edges) if i != j and x in e]
                B = [i for i,e in enumerate(edges) if i != j and y in e]
                q = {5:a,6:u,7:u,8:a,9:v,10:v,11:a}[j]
                got = [sum(w for S,w in zip(states,weights,strict=True) if i in S and l in S)
                       for i,l in product(A,B)]
                check(sorted(got) == sorted([q,q,m-q,m-q]), "cube internal profile")
                count += 1
    check(count == 18039, "profile replay count")


def verify_splits():
    total = 0
    for n in (7, 8):
        p = [4,5,6,7,3,0,1,2]
        E = [(i,n+j) for i in range(n) for j in sorted(
            {(i+d)%n for d in (0,1,3)} if n==7 else {i,(i//4)*4+(i+1)%4,p[i]})]
        for mask in range(1, 1<<(2*n-1)):
            sz = mask.bit_count()
            k = sum((mask>>a&1)!=(mask>>b&1) for a,b in E)
            check(k >= (5 if 3 <= sz <= 2*n-3 else 3), "fixture cyclic cut")
        for S in matchings(E, 2*n):
            z, _ = components(E, S, 2*n)
            for e in S:
                a,b = E[e]
                if z[a] != z[b]:
                    continue
                zz, k = components(E, S, 2*n, (a,b))
                Q = [(zz[E[i][0]],zz[E[i][1]]) for i in S if i != e]
                check(k <= 3, "fixture partition universe")
                for t in range(1, (1<<k)-1):
                    check(sum((t>>x&1)!=(t>>y&1) for x,y in Q) >= 4, "split quotient cut")
                check(sum(x!=y for x,y in Q) >= 3*(k-1), "singleton partition slack")
                total += 1
    check(total == 264, "split replay count")


def main():
    negative = "--negative" in sys.argv
    verify_cube(negative)
    if negative:
        raise RuntimeError("mutated cube table was not rejected")
    verify_splits()
    print("PASS fresh cube profiles and fresh split quotient fixtures")


if __name__ == "__main__":
    main()
