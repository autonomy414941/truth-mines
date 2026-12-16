"""Replay the heavy-cycle example and local marginal calculations."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, product
from json import loads
from pathlib import Path


def check(predicate, message):
    if not predicate:
        raise ValueError(message)


def edges(p):
    check(all(i != v and p[v] == i for i, v in enumerate(p)), "matching")
    return [(i, v) for i, v in enumerate(p) if i < v]


def components(n, pairs):
    roots = list(range(n))

    def root(i):
        while roots[i] != i:
            i = roots[i]
        return i

    for u, v in pairs:
        roots[root(u)] = root(v)
    return {root(i) for i in range(n)}


def verify_sample(cert):
    a, b, m = [edges(cert[k]) for k in ("A", "B", "M")]
    f = a + b + m
    check(len(set(f)) == 48, "edge support")
    for j in range(4):
        c = vertex_set = set(range(8*j, 8*j+8))
        pairs = [(u-8*j, v-8*j) for u, v in b+m if u in c and v in c]
        check(len(pairs) == 8 and len(components(len(vertex_set), pairs)) == 1,
              "M+B block")
    check(len(components(32, m+a)) == len(components(32, a+b)) == 1,
          "alternating Hamilton cycles")
    check(min(sum(((s >> (u//8)) ^ (s >> (v//8))) & 1 for u, v in a)
              for s in range(1,15)) == 8, "quotient minimum cut")
    w, rows, d = [cert[k] for k in ("W", "states", "D")]
    check(len(w) == len(rows) == 17 and d > 0 and min(w) > 0
          and sum(w) == d, "weights")
    load = [0]*48
    for weight, row in zip(w, rows):
        check(len(row) == 48 and set(row) <= {0,1,2}, "state support")
        deg = [0]*32
        for i, ((u, v), count) in enumerate(zip(f, row)):
            deg[u] += count
            deg[v] += count
            load[i] += weight*count
        check(all(k > 0 and k % 2 == 0 for k in deg), "Euler degrees")
        check(len(components(32, [e for e, k in zip(f, row) if k])) == 1,
              "connected tour")
    check(all(3*x <= bnd*d for x, bnd in zip(load, [1]*16+[3]*16+[4]*16)),
          "exact loads")


def verify_cycle(d, m):
    total = 0
    load = [Fraction(0)]*d
    for i,j in combinations(range(d), 2):
        if m and (j-i)%(d//m) == 0:
            continue
        total += 1
        p = list(range(i,j))
        q = list(range(j,d)) + list(range(i))
        paths = [p,q] if len(p) == len(q) else [min((p,q),key=len)]
        for path in paths:
            choices = [e for e in path if e % 2] or path
            for e in path:
                load[e] += Fraction(1,len(paths))
            for e in choices:
                load[e] -= Fraction(2,len(paths)*len(choices))
    h = d-m if m else d-1
    check(total == d*h//2, "pair count")
    for e, change in enumerate(load):
        budget = Fraction(4,3)*(1-Fraction(2,d)) if e%2 else Fraction(4,3)
        check(1+change/total <= budget,"local marginal")


def verify_xor(q):
    for rhs in product((0,1), repeat=q):
        best, kept = q+1, []
        for bits in product((0,1), repeat=q):
            bad = tuple(rhs[i]^bits[i]^bits[i-1] for i in range(q))
            score = sum(bad)
            if score < best:
                best, kept = score, []
            if score == best:
                kept.append((bits, bad))
        check(best <= 1,"xor support")
        n = len(kept)
        for i in range(q):
            check(2*sum(bits[i] for bits,_ in kept) == n, "copy marginal")
            for label in (0,1):
                check(3*sum(bits[i] == label and not bad[i]
                            for bits,bad in kept) >= n, "deletion marginal")


def main():
    p = ArgumentParser()
    p.add_argument("--negative", action="store_true")
    args = p.parse_args()
    cert = loads(Path(__file__).with_name("fundamental_cycle_law.json").read_text())
    if args.negative:
        cert["states"][0][next(i for i,v in enumerate(cert["states"][0]) if v)] = 0
    verify_sample(cert)
    for d in range(4,33,2):
        verify_cycle(d, 0)
        for m in range(1,d//2+1):
            if d%m == 0 and (d,m) != (4,2):
                verify_cycle(d,m)
    for q in range(3,10):
        verify_xor(q)
    print("PASS 17 exact Euler states and local deletion laws")


if __name__ == "__main__":
    main()
