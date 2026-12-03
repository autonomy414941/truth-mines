#!/usr/bin/env python3
"""Controls for sylv_verify.py.  Exact integer arithmetic only.

Usage: python3 -I sylv_controls.py POINTS WEIGHTS [--quick]

1. Brute force: on random small inputs, compare the verifier with an
   independent ordered-tuple enumeration that searches the line directions
   v_b +- v_c at every centre.
2. Real-data subsets: compare brute force and verifier on prefixes of the given files.
3. Arc geometry: place actual parabolic arcs (integer-scaled eps, delta) at
   the verifier's witness directions and check that the exact convexity of
   sampled 4-tuples matches the limit rules.
4. Negative controls: non-flat arcs, flipped rules, collinear and duplicate
   inputs, and a wrong weight count must all be detected.
"""
import os
import random
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sylv_verify as sv  # noqa: E402

FAILURES = []


def check(cond, msg):
    print(("  ok    " if cond else "  FAIL  ") + msg)
    if not cond:
        FAILURES.append(msg)


# ---------- independent brute-force reference ----------

def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def convex_position(P):
    """True/False for four points; None if some three are collinear."""
    for a, b, c in combinations(P, 3):
        if orient(a, b, c) == 0:
            return None
    for i in range(4):
        a, b, c = [P[j] for j in range(4) if j != i]
        s = (orient(a, b, P[i]) > 0, orient(b, c, P[i]) > 0, orient(c, a, P[i]) > 0)
        if s[0] == s[1] == s[2]:
            return False
    return True


def in_general_position(pts):
    if len(set(pts)) != len(pts):
        return False
    return all(orient(a, b, c) != 0 for a, b, c in combinations(pts, 3))


def side(C, a, d, q):
    c = d[0] * (C[q][1] - C[a][1]) - d[1] * (C[q][0] - C[a][0])
    return (c > 0) - (c < 0)


def pattern_of(labels):
    cnt = Counter(labels)
    return tuple(sorted(cnt.values(), reverse=True)), cnt


def limit_rule(labels, C, dirs, bends, rule="correct"):
    pat, cnt = pattern_of(labels)
    if pat == (1, 1, 1, 1):
        return convex_position([C[l] for l in labels])
    if pat == (4,):
        return True
    if pat == (2, 2):
        return rule != "22-nonconvex"
    a = max(cnt, key=cnt.get)
    rest = [l for l in cnt if l != a]
    if pat == (3, 1):
        ok = side(C, a, dirs[a], rest[0]) == bends[a]
        return (not ok) if rule == "31-flipped" else ok
    return side(C, a, dirs[a], rest[0]) == side(C, a, dirs[a], rest[1])


def candidate_directions(C, a):
    vs = [(C[q][0] - C[a][0], C[q][1] - C[a][1]) for q in range(len(C)) if q != a]
    cands = set()
    for v, u in combinations(vs, 2):
        cands.add((v[0] + u[0], v[1] + u[1]))
        cands.add((v[0] - u[0], v[1] - u[1]))
    if len(vs) == 1:
        cands.add((-vs[0][1], vs[0][0]))
    good = []
    for d in cands:
        if d != (0, 0) and all(side(C, a, d, q) != 0 for q in range(len(C)) if q != a):
            good.append(d)
    return good


def brute_optimum(pts, ws):
    """Optimal limit probability by enumerating all ordered label 4-tuples."""
    S = [i for i, w in enumerate(ws) if w > 0]
    C = [pts[i] for i in S]
    Wt = [ws[i] for i in S]
    m = len(S)
    fixed = 0
    per = [[] for _ in range(m)]
    for labels in product(range(m), repeat=4):
        wt = prod(Wt[l] for l in labels)
        pat, cnt = pattern_of(labels)
        if pat in ((2, 1, 1), (3, 1)):
            per[max(cnt, key=cnt.get)].append((wt, labels))
        else:
            fixed += wt * limit_rule(labels, C, None, None)
    total = fixed
    for a in range(m):
        if not per[a]:
            continue
        best = None
        for d in candidate_directions(C, a):
            for s in (1, -1):
                val = sum(wt for wt, lab in per[a] if limit_rule(lab, C, {a: d}, {a: s}))
                best = val if best is None else min(best, val)
        total += best
    return sv.Fraction(total, sum(Wt) ** 4)


def brute_given(C, Wt, dirs, bends):
    """Limit probability for fixed directions and bends, by ordered-tuple enumeration."""
    num = sum(prod(Wt[l] for l in lab) * limit_rule(lab, C, dirs, bends)
              for lab in product(range(len(C)), repeat=4))
    return sv.Fraction(num, sum(Wt) ** 4)


def brute_c4(pts, ws):
    tot = 0
    for quad in combinations(range(len(pts)), 4):
        c = convex_position([pts[i] for i in quad])
        assert c is not None
        if c:
            tot += prod(ws[i] for i in quad)
    return tot


def random_instance(rng, n, big):
    while True:
        if big:
            pts = [(rng.getrandbits(300) - (1 << 299), rng.getrandbits(300) - (1 << 299)) for _ in range(n)]
        else:
            pts = [(rng.randint(-25, 25), rng.randint(-25, 25)) for _ in range(n)]
        if in_general_position(pts):
            ws = [0 if rng.random() < 0.2 else rng.randint(1, 6) for _ in range(n)]
            return pts, ws


# ---------- actual arcs ----------

def arc_check(C, Wt, dirs, bends, E, D, T, rng, n_random, rule="correct", grid=None):
    """Compare exact convexity of points on real arcs with the limit rules.

    Arc point at centre a, parameter i/T:  a + (i/T) d / E + (i/T)^2 n / (D E),
    scaled by M = E D T^2 to integers.  Returns {pattern: [agree, disagree, degenerate]}.
    """
    M = E * D * T * T
    nrm = [(b * -d[1], b * d[0]) for d, b in zip(dirs, bends)]

    def point(a, i):
        return (M * C[a][0] + i * T * D * dirs[a][0] + i * i * nrm[a][0],
                M * C[a][1] + i * T * D * dirs[a][1] + i * i * nrm[a][1])

    stats = {}

    def run(labels, params):
        pts = [point(l, i) for l, i in zip(labels, params)]
        actual = convex_position(pts)
        pat = pattern_of(labels)[0]
        st = stats.setdefault(pat, [0, 0, 0])
        if actual is None:
            st[2] += 1
        elif actual == limit_rule(labels, C, dirs, bends, rule):
            st[0] += 1
        else:
            st[1] += 1

    m = len(C)
    grid = grid or [-T, -3 * T // 4, -T // 3, -T // 10, 0, T // 5, T // 2, 7 * T // 8, T]
    for ms in combinations_with_replacement(range(m), 4):
        cnt = Counter(ms)
        reps = [l for l in cnt if cnt[l] > 1]
        singles = [l for l in cnt if cnt[l] == 1]
        if not reps:
            for _ in range(2):
                run(list(ms), [rng.randint(-T, T) for _ in ms])
            continue
        choices = [list(combinations(grid, cnt[l])) for l in reps]
        for combo in product(*choices):
            labels, params = [], []
            for l, vals in zip(reps, combo):
                labels += [l] * len(vals)
                params += list(vals)
            for l in singles:
                labels.append(l)
                params.append(rng.randint(-T, T))
            run(labels, params)
    for _ in range(n_random):
        labels = rng.choices(range(m), weights=Wt, k=4)
        params = []
        used = {}
        for l in labels:
            while True:
                i = rng.randint(-T, T)
                if i not in used.setdefault(l, set()):
                    used[l].add(i)
                    params.append(i)
                    break
        run(labels, params)
    return stats


def summarize(stats):
    names = {(1, 1, 1, 1): "1+1+1+1", (2, 1, 1): "2+1+1", (2, 2): "2+2", (3, 1): "3+1", (4,): "4"}
    return ", ".join(f"{names[p]}: {s[0]} agree/{s[1]} disagree/{s[2]} degenerate"
                     for p, s in sorted(stats.items(), key=lambda kv: names[kv[0]]))


def main(argv):
    quick = "--quick" in argv
    args = [a for a in argv[1:] if a != "--quick"]
    rng = random.Random(20261203)

    print("== 1. brute force vs verifier on random small inputs ==")
    trials = 12 if quick else 40
    agree = 0
    for t in range(trials):
        n = rng.randint(4, 8)
        pts, ws = random_instance(rng, n, big=(t % 3 == 2))
        if sum(1 for w in ws if w > 0) < 1:
            ws[0] = 1
        _, res = sv.weighted_limit(pts, ws, certify=True)
        bf = brute_optimum(pts, ws)
        sup = [i for i, w in enumerate(ws) if w > 0]
        c4ok = res.c4 == brute_c4([pts[i] for i in sup], [ws[i] for i in sup])
        if res.probability == bf and c4ok:
            agree += 1
        else:
            print(f"  mismatch on trial {t}: verifier {res.probability}, brute {bf}, c4 ok {c4ok}")
    check(agree == trials, f"{agree}/{trials} random inputs: optimal probability and convex 4-set mass identical")

    if len(args) == 2:
        with open(args[0]) as fh:
            P_all = sv.parse_points(fh.read())
        with open(args[1]) as fh:
            W_all = sv.parse_weights(fh.read(), len(P_all))
        print("== 2. real-data prefixes ==")
        sizes = (7, 9) if quick else (7, 9, 11)
        for sz in sizes:
            pts, ws = P_all[:sz], W_all[:sz]
            _, res = sv.weighted_limit(pts, ws, certify=True)
            check(res.probability == brute_optimum(pts, ws),
                  f"first {sz} centres (masses as given): verifier == ordered-tuple brute force")
        sz = 30 if quick else 45
        pts, ws = P_all[:sz], W_all[:sz]
        sup = [i for i, w in enumerate(ws) if w > 0]
        _, res = sv.weighted_limit(pts, ws, certify=False)
        check(res.c4 == brute_c4([pts[i] for i in sup], [ws[i] for i in sup]),
              f"first {sz} centres: weighted convex 4-set mass == 4-subset enumeration")
        uni = sv.analyze(pts, [1] * sz)
        check(uni.c4 == brute_c4(pts, [1] * sz),
              f"first {sz} centres: unweighted convex 4-sets == 4-subset enumeration ({uni.c4})")
        real_small = (P_all[:8], W_all[:8])
    else:
        real_small = None

    print("== 3. actual arcs at the verifier's witness directions ==")
    pts, ws = random_instance(rng, 7, big=False)
    ws = [w or 1 for w in ws]
    _, res = sv.weighted_limit(pts, ws, certify=True)
    dirs = [d for d, _ in res.witnesses]
    bends = [b for _, b in res.witnesses]
    check(brute_given(pts, ws, dirs, bends) == res.probability,
          "witness directions and bends reproduce the optimum under ordered-tuple enumeration")
    st = arc_check(pts, ws, dirs, bends, E=10 ** 9, D=10 ** 6, T=10 ** 6, rng=rng,
                   n_random=1000 if quick else 4000)
    print("   ", summarize(st))
    check(all(s[1] == 0 and s[2] == 0 for s in st.values()),
          "small flat arcs (eps=1e-9, delta=1e-6): every sampled 4-tuple matches the limit rule")
    if real_small:
        rp, rw = real_small
        sup = [i for i, w in enumerate(rw) if w > 0]
        C = [rp[i] for i in sup]
        Wt = [rw[i] for i in sup]
        _, r2 = sv.weighted_limit(rp, rw, certify=True)
        st = arc_check(C, Wt, [d for d, _ in r2.witnesses], [b for _, b in r2.witnesses],
                       E=1 << 1500, D=1 << 1500, T=10 ** 6, rng=rng, n_random=300 if quick else 1000)
        print("   ", summarize(st))
        check(all(s[1] == 0 and s[2] == 0 for s in st.values()),
              "real first 8 centres, eps=delta=2^-1500: every sampled 4-tuple matches the limit rule")

    print("== 4. negative controls (each must be detected) ==")
    st = arc_check(pts, ws, dirs, bends, E=10 ** 9, D=1, T=10 ** 6, rng=rng, n_random=1000)
    bad = st.get((2, 1, 1), [0, 0, 0])[1] + st.get((3, 1), [0, 0, 0])[1]
    print("   ", summarize(st))
    check(bad > 0, f"fixed-shape (non-flat, delta=1) arcs break the flat-limit rules ({bad} disagreements)")
    st = arc_check(pts, ws, dirs, bends, E=10 ** 9, D=10 ** 6, T=10 ** 6, rng=rng, n_random=0, rule="31-flipped")
    check(st[(3, 1)][1] > 0, f"flipped 3+1 rule is refuted by the arc geometry ({st[(3, 1)][1]} disagreements)")
    st = arc_check(pts, ws, dirs, bends, E=10 ** 9, D=10 ** 6, T=10 ** 6, rng=rng, n_random=0, rule="22-nonconvex")
    check(st[(2, 2)][1] > 0, f"'2+2 is non-convex' rule is refuted by the arc geometry ({st[(2, 2)][1]} disagreements)")
    flipped = [-b for b in bends]
    check(brute_given(pts, ws, dirs, flipped) > res.probability,
          "bending every arc towards the heavier side gives a strictly larger value")
    for name, bad_pts in (("collinear triple", [(0, 0), (2, 1), (4, 2), (1, 5), (7, -3)]),
                          ("duplicate point", [(0, 0), (2, 1), (0, 0), (1, 5), (7, -3)])):
        try:
            sv.analyze(bad_pts, [1] * 5)
            check(False, f"{name} rejected")
        except sv.InputError as exc:
            check(True, f"{name} rejected ({exc})")
    try:
        sv.parse_weights("1 2 3", 4)
        check(False, "wrong weight count rejected")
    except sv.InputError:
        check(True, "wrong weight count rejected")
    collinear_zero = [(0, 0), (2, 1), (4, 2), (1, 5), (7, -3)]
    _, r0 = sv.weighted_limit(collinear_zero, [1, 0, 1, 1, 1], certify=True)
    check(r0.m == 4, "a collinear zero-mass centre is ignored by the weighted analysis")

    print()
    if FAILURES:
        print(f"CONTROLS: {len(FAILURES)} FAILED")
        return 1
    print("CONTROLS: ALL PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
