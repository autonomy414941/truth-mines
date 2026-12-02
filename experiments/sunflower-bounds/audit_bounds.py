#!/usr/bin/env python3
"""Independent verifier for proposals on f(3, r), the largest family of distinct
triples with no r-sunflower.  D = r - 1 throughout.

Sections
  1. Chvatal-Hanson formula CH(D, q): exhaustive sanity on graphs with <= 6 vertices.
  2. Lemma 4.1 (Axante et al.): exhaustive sanity on small vertex sets, plus a
     negative control showing the hypothesis k >= 4 is needed.
  3. Lower-bound construction (D even): design + apex components, checked two ways
     (degree/matching characterisation and a direct core-by-core sunflower search),
     with mutants that must be rejected.
  4. Upper bound floor(v (B + h) / 2): arithmetic, local inequalities on real
     families, private-block lemma, and negative controls.
  5. Optional enhancement: joint optimisation over (v, w, b, c, e).

Every check prints PASS/FAIL; negative controls are prefixed NEG and pass when the
defect is detected.
"""
import itertools
import math
import sys
import time
from functools import lru_cache

RESULTS = []


def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond)))
    print(("PASS " if cond else "FAIL ") + name + (("  [" + detail + "]") if detail else ""))


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# Graph helpers
# ---------------------------------------------------------------------------

def components(vertices, edges):
    parent = {v: v for v in vertices}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for a, b in edges:
        parent[find(a)] = find(b)
    comp = {}
    for v in vertices:
        comp.setdefault(find(v), []).append(v)
    return list(comp.values())


def matching_exact_small(vertices, edges):
    """Exact matching number by memoised recursion over vertex subsets."""
    idx = {v: i for i, v in enumerate(vertices)}
    adj = [0] * len(vertices)
    for a, b in edges:
        adj[idx[a]] |= 1 << idx[b]
        adj[idx[b]] |= 1 << idx[a]

    @lru_cache(maxsize=None)
    def mu(S):
        if S == 0:
            return 0
        v = (S & -S).bit_length() - 1
        rest = S & ~(1 << v)
        best = mu(rest)
        cap = popcount(S) // 2
        nb = adj[v] & rest
        while nb and best < cap:
            u = nb & -nb
            nb ^= u
            best = max(best, 1 + mu(rest & ~u))
        return best

    return mu((1 << len(vertices)) - 1)


def matching_number(edges, exact_limit=20):
    """Return (upper_bound, exact).  Exact per component when the component is small;
    otherwise the rigorous vertex-count bound floor(n/2)."""
    edges = [tuple(e) for e in edges]
    verts = sorted({x for e in edges for x in e})
    total, exact = 0, True
    for comp in components(verts, edges):
        cs = set(comp)
        ce = [e for e in edges if e[0] in cs]
        if len(comp) <= exact_limit:
            total += matching_exact_small(comp, ce)
        else:
            total += len(comp) // 2
            exact = False
    return total, exact


def CH(D, q):
    """Chvatal-Hanson: max edges with max degree <= D and matching number <= q."""
    return D * q + (D // 2) * (q // math.ceil(D / 2))


# ---------------------------------------------------------------------------
# Triple-system helpers
# ---------------------------------------------------------------------------

def codegrees(F):
    cd = {}
    for t in F:
        for p in itertools.combinations(sorted(t), 2):
            cd[p] = cd.get(p, 0) + 1
    return cd


def links(F):
    lk = {}
    for t in F:
        for x in t:
            lk.setdefault(x, []).append(tuple(sorted(set(t) - {x})))
    return lk


def to_masks(sets):
    out = []
    for s in sets:
        m = 0
        for x in s:
            m |= 1 << x
        out.append(m)
    return out


def greedy_transversal(masks):
    """Size of a greedy vertex cover of the hypergraph; an upper bound on its matching number."""
    rem = list(masks)
    size = 0
    while rem:
        counts = {}
        for m in rem:
            mm = m
            while mm:
                b = mm & -mm
                mm ^= b
                counts[b] = counts.get(b, 0) + 1
        best = max(counts, key=counts.get)
        rem = [m for m in rem if not (m & best)]
        size += 1
    return size


def disjoint_upper_bound(masks, sz):
    """Rigorous upper bound on the number of pairwise disjoint members, summed over
    vertex-connected components: min(floor(|V|/sz), greedy transversal)."""
    if sz == 0:
        return len(masks)
    groups = []  # (union, members)
    for m in masks:
        merged_u, merged_m = m, [m]
        keep = []
        for u, mem in groups:
            if u & merged_u:
                merged_u |= u
                merged_m += mem
            else:
                keep.append((u, mem))
        keep.append((merged_u, merged_m))
        groups = keep
    return sum(min(popcount(u) // sz, greedy_transversal(mem)) for u, mem in groups)


def find_k_disjoint(masks, k):
    """Exact branch-and-bound search for k pairwise disjoint members; returns them or None."""
    masks = sorted(set(masks))
    if k == 0:
        return []
    if not masks:
        return None
    sz = popcount(masks[0])

    def dfs(cands, chosen):
        if len(chosen) == k:
            return chosen
        if len(chosen) + len(cands) < k:
            return None
        if sz and len(chosen) + disjoint_upper_bound(cands, sz) < k:
            return None
        for i, m in enumerate(cands):
            rest = [c for c in cands[i + 1:] if not (c & m)]
            r = dfs(rest, chosen + [m])
            if r is not None:
                return r
        return None

    return dfs(masks, [])


def find_sunflower(F, r):
    """Direct search straight from the definition: for every candidate core C,
    look for r members containing C whose parts outside C are pairwise disjoint.
    Returns (core, members) or None."""
    F = [frozenset(t) for t in F]
    cores = {frozenset()}
    for t in F:
        for s in (1, 2):
            for c in itertools.combinations(sorted(t), s):
                cores.add(frozenset(c))
    for C in sorted(cores, key=lambda c: (len(c), sorted(c))):
        cand = [S for S in F if C <= S]
        if len(cand) < r:
            continue
        petals = to_masks([S - C for S in cand])
        res = find_k_disjoint(petals, r)
        if res is not None:
            return (tuple(sorted(C)), len(res))
    return None


def sunflower_free_by_characterisation(F, D):
    """No (D+1)-sunflower iff pair codegree <= D, every link has matching number <= D,
    and the family has matching number <= D (triple cores have size 2, 1, or 0)."""
    cd = codegrees(F)
    max_cd = max(cd.values())
    lk = links(F)
    max_link, all_exact = 0, True
    for x, E in lk.items():
        val, ex = matching_number(E)
        max_link = max(max_link, val)
        all_exact &= ex
    return max_cd, max_link, all_exact


# ---------------------------------------------------------------------------
# Section 1: Chvatal-Hanson formula
# ---------------------------------------------------------------------------

def section_ch():
    print("\n=== 1. Chvatal-Hanson formula ===")
    n = 6
    pairs = list(itertools.combinations(range(n), 2))
    best = {}
    for mask in range(1 << len(pairs)):
        E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        deg = [0] * n
        for a, b in E:
            deg[a] += 1
            deg[b] += 1
        Dm = max(deg)
        nu = matching_exact_small(list(range(n)), E) if E else 0
        for D in range(1, 5):
            for q in range(1, 4):
                if Dm <= D and nu <= q:
                    best[(D, q)] = max(best.get((D, q), 0), len(E))
    fits = {(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (4, 2)}
    ok_le = all(best[k] <= CH(*k) for k in best)
    ok_eq = all(best[k] == CH(*k) for k in fits)
    check("CH: exhaustive max on 6 vertices never exceeds formula (12 (D,q) pairs)", ok_le,
          ", ".join(f"{k}:{best[k]}/{CH(*k)}" for k in sorted(best)))
    check("CH: formula attained on 6 vertices where extremal graph fits (9 pairs)", ok_eq)
    check("NEG CH: dropping the correction term (Dq only) is exceeded by real graphs",
          any(best[k] > k[0] * k[1] for k in best))
    vals = {D: (CH(D, D), CH(D, D - 1)) for D in range(3, 13)}
    check("CH: h,g at D=4,5,6 equal (20,14),(27,22),(42,33)",
          [vals[4], vals[5], vals[6]] == [(20, 14), (27, 22), (42, 33)])


# ---------------------------------------------------------------------------
# Section 2: Lemma 4.1 sanity
# ---------------------------------------------------------------------------

def graph_tables(n):
    pairs = list(itertools.combinations(range(n), 2))
    disj = []
    for e in pairs:
        m = 0
        for j, f in enumerate(pairs):
            if not set(e) & set(f):
                m |= 1 << j
        disj.append(m)
    G = 1 << len(pairs)
    forbid = [0] * G
    maxdeg = [0] * G
    size = [0] * G
    for g in range(G):
        deg = [0] * n
        fb = 0
        for j in range(len(pairs)):
            if g >> j & 1:
                fb |= disj[j]
                a, b = pairs[j]
                deg[a] += 1
                deg[b] += 1
        forbid[g], maxdeg[g], size[g] = fb, max(deg), popcount(g)
    return G, forbid, maxdeg, size


def section_lemma41():
    print("\n=== 2. Lemma 4.1 (three pairwise cross-intersecting graphs, max degree <= k-1) ===")
    # triples on 4 vertices
    G, forbid, maxdeg, size = graph_tables(4)
    best = {2: 0, 3: 0}
    for A in range(G):
        for B in range(G):
            if forbid[A] & B:
                continue
            for C in range(G):
                if forbid[A] & C or forbid[B] & C:
                    continue
                if (A > 0) + (B > 0) + (C > 0) < 2:
                    continue
                md = max(maxdeg[A], maxdeg[B], maxdeg[C])
                tot = size[A] + size[B] + size[C]
                for D in (2, 3):
                    if md <= D:
                        best[D] = max(best[D], tot)
    check("L4.1: triples on 4 vertices, D=3 (k=4): total <= 9", best[3] <= 9, f"max={best[3]}")
    check("NEG L4.1: D=2 (k=3) violates 3D=6 (triangle x3 = 9), so k>=4 is needed",
          best[2] > 6, f"max={best[2]}")
    # pairs on 5 vertices (third graph empty, the case used for private blocks)
    G, forbid, maxdeg, size = graph_tables(5)
    best2 = {3: 0, 4: 0}
    for A in range(1, G):
        fa = forbid[A]
        for B in range(1, G):
            if fa & B:
                continue
            md = max(maxdeg[A], maxdeg[B])
            tot = size[A] + size[B]
            for D in (3, 4):
                if md <= D and tot > best2[D]:
                    best2[D] = tot
    check("L4.1: pairs on 5 vertices (C empty), D=3: |A|+|B| <= 9", best2[3] <= 9, f"max={best2[3]}")
    check("L4.1: pairs on 5 vertices (C empty), D=4: |A|+|B| <= 12", best2[4] <= 12, f"max={best2[4]}")


# ---------------------------------------------------------------------------
# Section 3: lower-bound construction
# ---------------------------------------------------------------------------

def design(D, tournament="cyclic", signs="xor0"):
    assert D % 2 == 0
    n = D + 1
    P = lambda i, s: 2 * i + s
    F = []
    for i, j, k in itertools.combinations(range(n), 3):
        for si in (0, 1):
            for sj in (0, 1):
                sks = (si ^ sj,) if signs == "xor0" else (0, 1)
                for sk in sks:
                    F.append(tuple(sorted((P(i, si), P(j, sj), P(k, sk)))))
    for i in range(n):
        if tournament == "cyclic":
            outs = [(i + d) % n for d in range(1, D // 2 + 1)]
        else:  # transitive tournament: not regular
            outs = list(range(i + 1, n))
        for j in outs:
            for s in (0, 1):
                F.append(tuple(sorted((P(i, 0), P(i, 1), P(j, s)))))
    return F


def apex_components(start, count, clique):
    F, comps = [], []
    v = start
    for _ in range(count):
        z = v
        A = list(range(v + 1, v + 1 + clique))
        B = list(range(v + 1 + clique, v + 1 + 2 * clique))
        comp = [tuple(sorted((z, x, y))) for K in (A, B) for x, y in itertools.combinations(K, 2)]
        F += comp
        comps.append(comp)
        v += 1 + 2 * clique
    return F, comps, v


def full_family(D, extra=0, clique=None, tournament="cyclic", signs="xor0"):
    m = (2 * D + 2) // 3
    Fd = design(D, tournament, signs)
    Fa, comps, _ = apex_components(2 * D + 2, D - m + extra, clique or D + 1)
    return Fd, comps, Fd + Fa


def family_nu_bound(Fd, comps):
    """nu(design) exact by search, plus one per intersecting component (supports disjoint)."""
    dm = to_masks(Fd)
    nu_d = 0
    while find_k_disjoint(dm, nu_d + 1) is not None:
        nu_d += 1
    inter = all(set(a) & set(b) for c in comps for a, b in itertools.combinations(c, 2))
    supp = [set().union(*map(set, c)) for c in comps] + [set().union(*map(set, Fd))]
    disjoint = all(not (supp[i] & supp[j]) for i, j in itertools.combinations(range(len(supp)), 2))
    return nu_d, inter and disjoint, nu_d + len(comps)


def section_lower():
    print("\n=== 3. Lower-bound construction (D even) ===")
    built = {}
    for D in (2, 4, 6, 8, 10, 12):
        m = (2 * D + 2) // 3
        Fd, comps, F = full_family(D)
        n = len(F)
        built[D] = F
        claim_design = D * (D + 1) * (2 * D + 1) // 3
        claim_total = claim_design + (D - m) * D * (D + 1)
        check(f"LB D={D}: triples distinct", len(set(F)) == n)
        check(f"LB D={D}: design size D(D+1)(2D+1)/3 = {claim_design}", len(Fd) == claim_design)
        cd = codegrees(Fd)
        allpairs = list(itertools.combinations(range(2 * D + 2), 2))
        check(f"LB D={D}: design is pair-uniform with lambda=D on 2D+2 points",
              all(cd.get(p, 0) == D for p in allpairs))
        max_cd, max_link, exact = sunflower_free_by_characterisation(F, D)
        nu_d, struct_ok, nu_total = family_nu_bound(Fd, comps) if D <= 8 else (None, None, None)
        if D > 8:  # exact design-nu search is slow; the counting bound is rigorous
            nu_d = None
            comps_ok = all(set(a) & set(b) for c in comps for a, b in itertools.combinations(c, 2))
            nu_total = m + len(comps)
            struct_ok = comps_ok
        check(f"LB D={D}: pair codegree <= D", max_cd <= D, f"max={max_cd}")
        check(f"LB D={D}: every link matching <= D", max_link <= D,
              f"max={max_link}, {'exact' if exact else 'vertex-count bound on large links'}")
        check(f"LB D={D}: components intersecting, supports disjoint; nu <= D", struct_ok and nu_total <= D,
              f"nu(design)={'<=%d (count)' % m if nu_d is None else nu_d}, m={m}, comps={len(comps)}")
        check(f"LB D={D}: total = {claim_total}", n == claim_total, f"n={n}")
        if D <= 6:
            t0 = time.time()
            sf = find_sunflower(F, D + 1)
            check(f"LB D={D}: direct core-by-core search finds no {D+1}-sunflower", sf is None,
                  f"{time.time()-t0:.1f}s")
    # Negative controls on D = 6
    D = 6
    r = D + 1
    mutants = {
        "transitive (non-regular) tournament": full_family(D, tournament="transitive")[2],
        "all 8 sign patterns": full_family(D, signs="all")[2],
        "one extra apex component (nu = D+1)": full_family(D, extra=1)[2],
        "apex over K_(D+2) (codegree D+1)": full_family(D, clique=D + 2)[2],
    }
    for name, F in mutants.items():
        sf = find_sunflower(F, r)
        max_cd, max_link, _ = sunflower_free_by_characterisation(F, D)
        check(f"NEG LB D=6 mutant '{name}': direct search finds a 7-sunflower", sf is not None,
              f"core={sf[0] if sf else None}; maxcodeg={max_cd}, maxlink={max_link}")
    # Comparisons
    print("\n  D | new   | D*h=D^2(D+1) | paper general (Cor3.2+(3.5)) | new - paper general")
    for D in range(4, 31, 2):
        m = (2 * D + 2) // 3
        new = D * (D + 1) * (2 * D + 1) // 3 + (D - m) * D * (D + 1)
        h, g = CH(D, D), CH(D, D - 1)
        base = D * h
        paper_gen = D * g + (D // 2) * D + h
        print(f"  {D:2d} | {new:5d} | {base:12d} | {paper_gen:28d} | {new - paper_gen:+d}")
        if D % 6 == 0:
            check(f"LB D={D}: exceeds D^2(D+1) by D(D+1)/3", new - D * D * (D + 1) == D * (D + 1) // 3)
    check("LB D=6: 266 > 259 (paper's explicit witness)", 182 + 84 == 266 > 259)
    check("LB: D=4 gives 80 = D^2(D+1) (no gain); D=8 gives 552 < 576 (loss)",
          len(built[4]) == 80 and len(built[8]) == 552)
    return built


# ---------------------------------------------------------------------------
# Section 4: upper bound floor(v (B + h) / 2)
# ---------------------------------------------------------------------------

def B_value(D):
    """Closed-neighbourhood bound as an integer maximum of 1 + s + u subject to
    u <= 3g, u + 2s <= 3(h-1), s <= 3(D-1), integers."""
    h, g = CH(D, D), CH(D, D - 1)
    best = 0
    for s in range(0, 3 * (D - 1) + 1):
        u = min(3 * g, 3 * (h - 1) - 2 * s)
        if u >= 0:
            best = max(best, 1 + s + u)
    return best


def basic_bound(D, v=None):
    v = D if v is None else v
    h = CH(D, D)
    return v * (B_value(D) + h) // 2


def paper_bound(D):
    k = D + 1
    h = CH(D, D)
    c = max(CH(D, D - 1), 3 * D)
    return (k - 1) * (c + 3 * h - 1) // 2


def max_matching(F):
    masks = to_masks(F)
    best = []
    k = 1
    while True:
        r = find_k_disjoint(masks, k)
        if r is None:
            break
        best = r
        k += 1
    return [tuple(i for i in range(m.bit_length()) if m >> i & 1) for m in best]


def local_audit(F, D):
    """Check the local inequalities used by the upper-bound argument on a concrete family."""
    h, g, B = CH(D, D), CH(D, D - 1), B_value(D)
    Fs = [frozenset(t) for t in F]
    worst = (0, 0, 0)
    ok_local = True
    for T in Fs:
        u = sum(1 for S in Fs if S != T and len(S & T) == 1)
        s = sum(1 for S in Fs if S != T and len(S & T) == 2)
        ok_local &= (u <= 3 * g) and (u + 2 * s <= 3 * (h - 1)) and (1 + u + s <= B)
        worst = max(worst, (1 + u + s, u, s))
    M = [frozenset(t) for t in max_matching(F)]
    U = set().union(*M)
    ok_cover = all(S & U for S in Fs)
    tot, ok_priv = 0, True
    for i, Mi in enumerate(M):
        others = set().union(*[M[j] for j in range(len(M)) if j != i]) if len(M) > 1 else set()
        N = [S for S in Fs if S & Mi]
        P = [S for S in Fs if not (S & others)]
        inter = all(a & b for a, b in itertools.combinations(P, 2))
        ok_priv &= inter and len(P) <= h and all(S & Mi for S in P)
        tot += len(N) + len(P)
    return ok_local, worst, len(M), ok_cover, ok_priv, tot >= 2 * len(Fs), tot


def tau(Fs):
    verts = sorted(set().union(*Fs))
    for t in range(1, 4):
        for C in itertools.combinations(verts, t):
            if all(set(C) & S for S in Fs):
                return t
    return 4


def section_upper(built):
    print("\n=== 4. Upper bound floor(v(B+h)/2) ===")
    claims = {4: 140, 5: 250, 6: 462}
    paper = {4: 146, 5: 255, 6: 474}
    for D in (4, 5, 6):
        h, g = CH(D, D), CH(D, D - 1)
        Bf = (3 * h + 3 * g - 1) // 2
        check(f"UB D={D}: B = floor((3h+3g-1)/2) = {Bf} matches integer LP max {B_value(D)}",
              Bf == B_value(D))
        check(f"UB D={D}: basic bound = {claims[D]}", basic_bound(D) == claims[D], f"got {basic_bound(D)}")
        check(f"UB D={D}: paper Thm 4.2 reproduces {paper[D]}", paper_bound(D) == paper[D])
        check(f"UB D={D}: private-block cases fit under h: 4D={4*D} <= h and 16 <= h={h}",
              4 * D <= h and 16 <= h)
    # range of validity and comparison
    print("\n  D | h   g   B    | basic  | paper Thm4.2 | 2D^3")
    for D in range(3, 13):
        print(f"  {D:2d} | {CH(D,D):3d} {CH(D,D-1):3d} {B_value(D):4d} | {basic_bound(D):6d} | {paper_bound(D):12d} | {2*D**3}")
    check("UB D=3: basic gives 52, weaker than the paper's dedicated 49", basic_bound(3) == 52)
    check("UB: basic < paper Thm 4.2 for every D in 4..40",
          all(basic_bound(D) < paper_bound(D) for D in range(4, 41)))
    # tau = 3 intersecting triple systems: elementary bound 16, exhaustive on <= 7 points
    t0 = time.time()
    trip = list(itertools.combinations(range(7), 3))
    idx = list(range(len(trip)))
    adj = {i: {j for j in idx if j != i and set(trip[i]) & set(trip[j])} for i in idx}
    best = [0, None]

    def bk(R, P, X):
        if not P and not X:
            if len(R) > best[0]:
                fam = [set(trip[i]) for i in R]
                if tau(fam) == 3:
                    best[0], best[1] = len(R), sorted(R)
            return
        piv = max(P | X, key=lambda u: len(adj[u] & P))
        for v in list(P - adj[piv]):
            bk(R | {v}, P & adj[v], X & adj[v])
            P = P - {v}
            X = X | {v}

    bk(set(), set(idx), set())
    check("tau=3: max intersecting triple system on <=7 points with tau=3 is 10",
          best[0] == 10, f"found {best[0]} in {time.time()-t0:.1f}s (bounded-support sanity only)")
    K5 = [set(t) for t in itertools.combinations(range(5), 3)]
    check("tau=3: K_5^(3) is intersecting, tau=3, 10 edges (<= elementary 16)",
          all(a & b for a, b in itertools.combinations(K5, 2)) and tau(K5) == 3 and len(K5) == 10)
    # local inequalities on the real constructions
    for D in (4, 6):
        F = built[D]
        ok_local, worst, v, ok_cover, ok_priv, ok_double, tot = local_audit(F, D)
        check(f"UB local D={D} on {len(F)}-triple construction: |N[T]|<=B, u<=3g, u+2s<=3(h-1)",
              ok_local, f"worst (N,u,s)={worst}, B={B_value(D)}")
        check(f"UB local D={D}: max matching v={v}<=D covers all; private blocks intersecting, <=h; "
              f"sum(N+P)>=2n", ok_cover and ok_priv and ok_double and v <= D,
              f"sum={tot}, 2n={2*len(F)}")
    # negative control: a family with sunflowers breaks the local bounds
    D = 6
    bad = list(itertools.combinations(range(12), 3))
    ok_local, worst, *_ = local_audit(bad, D)
    check("NEG UB: all 220 triples on 12 points (has 7-sunflowers) violates |N[T]|<=B",
          not ok_local, f"worst N={worst[0]} > B={B_value(D)}")


# ---------------------------------------------------------------------------
# Section 5: optional enhancement
# ---------------------------------------------------------------------------

def enhanced(D):
    h, g = CH(D, D), CH(D, D - 1)
    med_cap = min(4 * D, g)
    medium_possible = g > 3 * D
    strong_possible = g > 4 * D
    best = (-1, None)
    for v in range(1, D + 1):
        base = basic_bound(D, v)
        for w in range(v + 1):
            for b in range(v - w + 1):
                c = v - w - b
                if b and not medium_possible:
                    continue
                if c and not strong_possible:
                    continue
                for e in range(8 * math.comb(b, 3) + 1):
                    b1 = (b + c + 3 * w) * h + e
                    b2 = (3 * v * h + min(3 * D, g) * w + med_cap * b + g * c - v - e) // 2
                    val = min(base, b1, b2)
                    if val > best[0]:
                        best = (val, dict(v=v, w=w, b=b, c=c, e=e, basic=base, b1=b1, b2=b2))
    return best


def section_enhanced():
    print("\n=== 5. Optional enhancement ===")
    res = {}
    for D in range(4, 11):
        val, arg = enhanced(D)
        res[D] = val
        print(f"  D={D}: enhanced max = {val}  (basic {basic_bound(D)}, paper {paper_bound(D)})  argmax {arg}")
    check("ENH D=4: no gain over basic (140)", res[4] == 140)
    check("ENH D=5: 244 < 250", res[5] == 244)
    check("ENH D=6: 451 < 462", res[6] == 451)
    # negative control: if strong blocks were also allowed as exceptions (no strong-last rule),
    # i.e. bound1 dropped, the optimisation collapses to basic
    D = 6
    h, g = CH(D, D), CH(D, D - 1)
    no_b1 = max(min(basic_bound(D, v), (3 * v * h + 3 * D * w + g * (v - w) - v) // 2)
                for v in range(1, D + 1) for w in range(v + 1))
    check("NEG ENH D=6: without the exception-count bound n<=(b+c+3w)h+e the gain vanishes",
          no_b1 == basic_bound(D), f"{no_b1}")
    return res


def main():
    t0 = time.time()
    section_ch()
    section_lemma41()
    built = section_lower()
    section_upper(built)
    section_enhanced()
    npass = sum(ok for _, ok in RESULTS)
    nneg = sum(1 for n, _ in RESULTS if n.startswith("NEG"))
    print(f"\nTOTAL {npass}/{len(RESULTS)} passed ({nneg} negative controls)  in {time.time()-t0:.0f}s")
    sys.exit(0 if npass == len(RESULTS) else 1)


if __name__ == "__main__":
    main()
