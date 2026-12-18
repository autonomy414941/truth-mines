#!/usr/bin/env python3
"""Independent checker for perfect starters in F_{p^2}.

Input file: first line "F q p ca cb u_elem", then representative pairs
(encoded a0 + p*a1, field F_p[a]/(a^2 + ca*a + cb)). The starter is the
union of <u_elem>-orbits of the pairs. Checks from scratch:
  1. pairs partition F_q^*; 2. differences cover F_q^* once;
  3. factors partition the edges of K_{q+1};
  4. every two distinct factors union to a single cycle (all pairs checked).
"""
import sys
from itertools import combinations


def main():
    path = sys.argv[1]
    with open(path) as f:
        lines = [ln.split() for ln in f if ln.strip()]
    hdr = lines[0]
    if hdr[0] != "F":
        print("FAIL: bad header"); return 1
    q, p, ca, cb, uelem = map(int, hdr[1:6])
    reps = [(int(a), int(b)) for a, b in lines[1:]]

    def dec(e): return (e % p, e // p)
    def enc(a0, a1): return (a0 % p) + p * (a1 % p)
    def add(e, f):
        a0, a1 = dec(e); b0, b1 = dec(f)
        return enc(a0 + b0, a1 + b1)
    def sub(e, f):
        a0, a1 = dec(e); b0, b1 = dec(f)
        return enc(a0 - b0, a1 - b1)
    def mul(e, f):
        a0, a1 = dec(e); b0, b1 = dec(f)
        return enc(a0 * b0 - a1 * b1 * cb, a0 * b1 + a1 * b0 - a1 * b1 * ca)

    U = []
    x = 1
    while True:
        U.append(x)
        x = mul(x, uelem)
        if x == 1:
            break
        if len(U) > q:
            print("FAIL: subgroup generation did not close"); return 1
    pairs = []
    for (a, b) in reps:
        for t in U:
            pairs.append(tuple(sorted((mul(t, a), mul(t, b)))))
    INF = q
    flat = sorted(v for pr in pairs for v in pr)
    if flat != list(range(1, q)):
        print(f"FAIL: pairs do not partition F_q^* ({len(pairs)} pairs)"); return 1
    diffs = []
    for (a, b) in pairs:
        diffs.append(sub(a, b)); diffs.append(sub(b, a))
    if sorted(diffs) != list(range(1, q)):
        print("FAIL: differences do not cover F_q^* exactly once"); return 1

    def factor_partner(i):
        partner = [-1] * (q + 1)
        partner[i] = INF; partner[INF] = i
        for (a, b) in pairs:
            x, y = add(a, i), add(b, i)
            partner[x] = y; partner[y] = x
        return partner

    factors = [factor_partner(i) for i in range(q)]
    # edge partition check: every unordered pair of vertices in exactly one factor
    count = {}
    for pi in factors:
        for v in range(q + 1):
            w = pi[v]
            if w < 0 or w == v or pi[w] != v:
                print(f"FAIL: a factor is not a perfect matching at {v}"); return 1
            if v < w:
                count[(v, w)] = count.get((v, w), 0) + 1
    total_edges = (q + 1) * q // 2
    if len(count) != total_edges or any(c != 1 for c in count.values()):
        print(f"FAIL: factors do not partition edges of K_{q+1} "
              f"(distinct edges {len(count)}, expected {total_edges})"); return 1
    checked = 0
    for i, j in combinations(range(q), 2):
        pi, pj = factors[i], factors[j]
        v = 0; seen = 0
        while True:
            v = pi[v]; seen += 1
            if v == 0: break
            v = pj[v]; seen += 1
            if v == 0: break
            if seen > 2 * (q + 1):
                print(f"FAIL: walk for factors {i},{j} did not close"); return 1
        if seen != q + 1:
            print(f"FAIL: F_{i} union F_{j} cycle through 0 has length {seen}, not {q+1}")
            return 1
        checked += 1
    print(f"OK: q={q} p={p} poly=x^2+{ca}x+{cb} U=<{uelem}> |U|={len(U)} "
          f"reps={len(reps)} pairs={len(pairs)} factor-pairs checked={checked}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
