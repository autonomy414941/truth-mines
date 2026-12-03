#!/usr/bin/env python3
"""Checks the contour geometry behind |F| >= U - P - Z/2 on explicit configurations.

For each independent set I with even boundary condition outside a radius-N
diamond (or box, with --domain box), the script builds every component R of
the unblocked odd stars (I'_O)^+, the BGRT edge contour gamma (holes removed)
and the medial cycle Gamma with the BGRT square rule, orients Gamma
counterclockwise, and checks:

  E5   every edge leaving R goes from an unoccupied even vertex in R to an odd
       vertex outside I'
  CYC  Gamma is 2-regular, its links are symmetric and land on gamma, and it
       is a single cycle; |Gamma| is a multiple of 4
  JOR  the vertex interior of Gamma (point in polygon) is R plus its holes
  TAXI no two consecutive turns; same sense after an odd gap, opposite after an
       even gap; every turn wraps a lattice vertex; convex - concave = 4
  CVX  a convex turn wraps an even vertex of R whose three wrapped neighbours
       are exterior
  CCV  a concave turn wraps an exterior odd q whose three wrapped neighbours
       are in R; the fourth neighbour e is exterior, even, occupied, the only
       occupied neighbour of q, all its neighbours are exterior, and e lies in
       the free region (the radius-N diamond)
  LEAF at most 3 leaves per witness e; leaves at e + d and e + rot_cw(d) are
       consecutive turns with gap 3 (in counterclockwise order); two opposite
       leaves with no other leaf both have previous and next gap 2
  BOUND 2|F| >= 2U - 2P - Z

Prints one summary with counts of every case met, and every failure.
"""
import argparse
import random
import sys
from collections import Counter, defaultdict, deque


def nbrs(v):
    x, y = v
    return [(x + 1, y), (x, y + 1), (x - 1, y), (x, y - 1)]


def is_even(v):
    return (v[0] + v[1]) % 2 == 0


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def rot_ccw(d):
    return (-d[1], d[0])


def rot_cw(d):
    return (d[1], -d[0])


class Domain:
    def __init__(self, N, kind):
        self.N = N
        self.kind = kind

    def norm(self, v):
        if self.kind == "diamond":
            return abs(v[0]) + abs(v[1])
        return max(abs(v[0]), abs(v[1]))

    def inside(self, v):
        return self.norm(v) <= self.N

    def ball(self, rad):
        out = []
        for x in range(-rad, rad + 1):
            for y in range(-rad, rad + 1):
                if self.norm((x, y)) <= rad:
                    out.append((x, y))
        return out


class Config:
    """Occupied set I inside the domain; even sites outside are occupied."""

    def __init__(self, dom, occ_inside):
        self.dom = dom
        self.I = set(occ_inside)

    def occ(self, v):
        return v in self.I or (is_even(v) and not self.dom.inside(v))


def check_independent(cfg):
    for v in cfg.I:
        if not cfg.dom.inside(v):
            return False
        for w in nbrs(v):
            if cfg.occ(w):
                return False
    return True


# ---------------------------------------------------------------------------
# Configuration generators
# ---------------------------------------------------------------------------
def gen_glauber(dom, lam, sweeps, init, rng):
    sites = dom.ball(dom.N)
    I = set()
    if init == "odd":
        I = {v for v in sites if not is_even(v) and dom.norm(v) <= dom.N - 1}
    elif init == "even":
        I = {v for v in sites if is_even(v)}
    cfg = Config(dom, I)
    if init == "random":
        for v in rng.sample(sites, len(sites)):
            if rng.random() < 0.5 and not any(cfg.occ(w) for w in nbrs(v)):
                cfg.I.add(v)
    p = lam / (1 + lam)
    for _ in range(sweeps * len(sites)):
        v = sites[rng.randrange(len(sites))]
        cfg.I.discard(v)
        if rng.random() < p and not any(cfg.occ(w) for w in nbrs(v)):
            cfg.I.add(v)
    return cfg


def config_from_odd_set(dom, A):
    """I = A plus every even site of the domain with no neighbour in A."""
    A = set(A)
    I = set(A)
    for v in dom.ball(dom.N):
        if is_even(v) and not any(w in A for w in nbrs(v)):
            I.add(v)
    return Config(dom, I)


def gen_islands(dom, p, rng):
    A = [v for v in dom.ball(dom.N - 2) if not is_even(v) and rng.random() < p]
    return config_from_odd_set(dom, A)


def gen_blob(dom, steps, rng):
    """Odd set grown by a lazy random walk on the odd sublattice (steps of 2 or diagonal)."""
    moves = [(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 0), (-2, 0), (0, 2), (0, -2)]
    v = (1, 0)
    A = {v}
    for _ in range(steps):
        w = add(v, moves[rng.randrange(len(moves))])
        if dom.norm(w) <= dom.N - 2:
            v = w
            A.add(v)
        if rng.random() < 0.1:
            v = rng.choice(sorted(A))
    return config_from_odd_set(dom, A)


def gen_corridor(dom, rng):
    """Solid odd island cut by straight exterior corridors three columns (or rows) wide.

    Every even site on a corridor's centre line then has two opposite leaves;
    random deletions and corridor ends add the other cases nearby.
    """
    core = [v for v in dom.ball(dom.N - 2) if not is_even(v)]
    A = set(core)
    for _ in range(rng.randint(1, 3)):
        c = rng.randint(-dom.N + 3, dom.N - 3)
        stop = rng.randint(-dom.N + 2, dom.N - 2)
        vertical = rng.random() < 0.5
        upward = rng.random() < 0.5
        for v in core:
            a, b = (v[0], v[1]) if vertical else (v[1], v[0])
            if abs(a - c) <= 1 and (b >= stop if upward else b <= stop):
                A.discard(v)
    p = rng.choice([0.0, 0.0, 0.02, 0.05, 0.1])
    A = {v for v in A if rng.random() >= p}
    return config_from_odd_set(dom, A)


HAND = {
    # e = (0,0) gets opposite leaves (1,0), (-1,0); e = (0,2) gets three leaves.
    "opposite_and_three": [(2, 1), (2, -1), (-2, 1), (-2, -1), (2, 3), (1, 4), (-1, 4), (-2, 3)],
    # e = (0,0) gets adjacent leaves (0,1) and (1,0).
    "adjacent": [(1, 2), (2, 1), (-1, 2), (2, -1)],
}


# ---------------------------------------------------------------------------
# Contour construction and checks
# ---------------------------------------------------------------------------
class Stats:
    def __init__(self):
        self.c = Counter()
        self.fail = []
        self.slack = Counter()

    def bad(self, tag, msg):
        self.c["FAIL_" + tag] += 1
        if len(self.fail) < 30:
            self.fail.append(f"{tag}: {msg}")


def components_of_R(cfg):
    dom = cfg.dom
    odd_ip = set()
    for v in dom.ball(dom.N + 1):
        if is_even(v):
            continue
        if cfg.occ(v) or not any(cfg.occ(w) for w in nbrs(v)):
            odd_ip.add(v)
    plus = set(odd_ip)
    for v in odd_ip:
        plus.update(nbrs(v))
    comps = []
    seen = set()
    for v in plus:
        if v in seen:
            continue
        comp = {v}
        seen.add(v)
        q = deque([v])
        while q:
            u = q.popleft()
            for w in nbrs(u):
                if w in plus and w not in seen:
                    seen.add(w)
                    comp.add(w)
                    q.append(w)
        comps.append(comp)
    return odd_ip, comps


def point_in_polygon(px2, py2, poly):
    inside = False
    n = len(poly)
    for i in range(n):
        a, b = poly[i]
        c, d = poly[(i + 1) % n]
        if (b > py2) != (d > py2):
            t = (a - px2) * (d - b) + (py2 - b) * (c - a)
            if t * (d - b) > 0:
                inside = not inside
    return inside


def analyse(cfg, R, odd_ip, st):
    dom = cfg.dom
    rad = dom.N + 3
    box = set(dom.ball(rad))
    ring = [v for v in box if dom.norm(v) == rad]
    ext = set()
    q = deque()
    for v in ring:
        if v not in R:
            ext.add(v)
            q.append(v)
    while q:
        u = q.popleft()
        for w in nbrs(u):
            if w in box and w not in R and w not in ext:
                ext.add(w)
                q.append(w)

    def exterior(v):
        return v not in box or v in ext

    # (5)
    for u in R:
        for v in nbrs(u):
            if v in R:
                continue
            if not (is_even(u) and not cfg.occ(u) and not is_even(v) and v not in odd_ip):
                st.bad("E5", f"edge {u}->{v}")

    gamma = [(u, v) for u in R for v in nbrs(u) if v not in R and exterior(v)]
    mids = {add(u, v): (u, v) for u, v in gamma}
    links = defaultdict(list)
    for u, v in gamma:
        m = add(u, v)
        dl = sub(v, u)
        for p in (rot_ccw(dl), rot_cw(dl)):
            s, t = add(v, p), add(u, p)
            partner = add(v, s) if s in R else add(t, u)
            links[m].append(partner)
    for m, ps in links.items():
        if len(set(ps)) != 2:
            st.bad("CYC", f"medial vertex {m} has partners {ps}")
            return
        for p in ps:
            if p not in mids or m not in links.get(p, []):
                st.bad("CYC", f"asymmetric or off-gamma link {m}-{p}")
                return
    start = min(links)
    seq = [start]
    prev, cur = None, start
    while True:
        a, b = links[cur]
        nxt = a if a != prev else b
        if nxt == start:
            break
        seq.append(nxt)
        prev, cur = cur, nxt
        if len(seq) > len(links):
            break
    if len(seq) != len(links):
        st.bad("CYC", f"not a single cycle: {len(seq)} of {len(links)}")
        return
    n = len(seq)
    if n % 4:
        st.bad("CYC", f"length {n} not a multiple of 4")
    area2 = sum(seq[i][0] * seq[(i + 1) % n][1] - seq[(i + 1) % n][0] * seq[i][1] for i in range(n))
    if area2 < 0:
        seq.reverse()
    st.c["contours"] += 1
    st.c["contour_edges"] += n

    # Jordan: vertex interior = R plus holes = box minus ext
    for v in box:
        if dom.norm(v) > dom.N + 2:
            continue
        inside = point_in_polygon(2 * v[0], 2 * v[1], seq)
        if inside != (v not in ext):
            st.bad("JOR", f"vertex {v} polygon-inside={inside} interior={v not in ext}")

    # turns
    dirs = [sub(seq[(i + 1) % n], seq[i]) for i in range(n)]
    turns = []  # (index, sense +1 left/-1 right, wrapped vertex)
    for i in range(n):
        d0, d1 = dirs[i - 1], dirs[i]
        if d0 == d1:
            continue
        cross = d0[0] * d1[1] - d0[1] * d1[0]
        q2 = (seq[i][0] + (d1[0] - d0[0]) // 2, seq[i][1] + (d1[1] - d0[1]) // 2)
        if q2[0] % 2 or q2[1] % 2:
            st.bad("TAXI", f"turn at {seq[i]} wraps a face, not a vertex")
            continue
        q = (q2[0] // 2, q2[1] // 2)
        wrapped = [sub(seq[(i + k) % n], q) for k in (-1, 0, 1)]
        turns.append((i, 1 if cross > 0 else -1, q, wrapped))
    k = len(turns)
    if k == 0:
        st.bad("TAXI", "no turns")
        return
    nl = sum(1 for t in turns if t[1] > 0)
    nr = k - nl
    if nl - nr != 4:
        st.bad("TAXI", f"convex - concave = {nl - nr}")
    gaps_next = []
    for j in range(k):
        i0, i1 = turns[j][0], turns[(j + 1) % k][0]
        g = (i1 - i0) % n if k > 1 else n
        gaps_next.append(g)
        if g == 1:
            st.bad("TAXI", "two consecutive turns")
        same = turns[j][1] == turns[(j + 1) % k][1]
        if same != (g % 2 == 1):
            st.bad("TAXI", f"parity rule fails at gap {g}")
    gaps_prev = [gaps_next[j - 1] for j in range(k)]

    U = P = Z = 0
    F = set()
    leaves = defaultdict(dict)  # e -> {direction: turn number}
    for j, (i, sense, q, wrapped) in enumerate(turns):
        if sense > 0:
            st.c["convex"] += 1
            if not (is_even(q) and q in R and all(exterior(w) and not is_even(w) for w in wrapped)):
                st.bad("CVX", f"convex turn at {q}")
            continue
        st.c["concave"] += 1
        U += 1
        if gaps_next[j] == 3:
            P += 1
        if gaps_prev[j] == 2 and gaps_next[j] == 2:
            Z += 1
        if not (not is_even(q) and exterior(q) and all(w in R for w in wrapped)):
            st.bad("CCV", f"concave turn at {q}: q odd/exterior/three-in-R fails")
            continue
        rest = [w for w in nbrs(q) if w not in wrapped]
        if len(rest) != 1:
            st.bad("CCV", f"concave turn at {q}: wrapped set wrong")
            continue
        e = rest[0]
        occ_nb = [w for w in nbrs(q) if cfg.occ(w)]
        if not (is_even(e) and exterior(e) and cfg.occ(e) and occ_nb == [e]
                and all(exterior(w) for w in nbrs(e))):
            st.bad("CCV", f"witness {e} of {q} fails")
        if not dom.inside(e):
            st.bad("FREE", f"witness {e} of {q} lies outside the {dom.kind} of radius {dom.N}")
        F.add(e)
        dl = sub(q, e)
        leaves[e][dl] = j

    for e, ls in leaves.items():
        kk = len(ls)
        st.c[f"witness_with_{kk}_leaves"] += 1
        if kk > 3:
            st.bad("LEAF", f"{kk} leaves at {e}")
        for dl, j in ls.items():
            d2 = rot_cw(dl)
            if d2 in ls:
                st.c["adjacent_pairs"] += 1
                j2 = ls[d2]
                if (j + 1) % k != j2 or gaps_next[j] != 3:
                    st.bad("LEAF", f"adjacent leaves at {e}: {dl}->{d2} not consecutive with gap 3")
        if kk == 2:
            (d1, j1), (d2, j2) = ls.items()
            if d2 == (-d1[0], -d1[1]):
                st.c["opposite_isolated_pairs"] += 1
                for jj in (j1, j2):
                    if gaps_prev[jj] != 2 or gaps_next[jj] != 2:
                        st.bad("LEAF", f"opposite leaves at {e}: gaps {gaps_prev[jj]},{gaps_next[jj]}")
    lhs, rhs = 2 * len(F), 2 * U - 2 * P - Z
    if lhs < rhs:
        st.bad("BOUND", f"2|F|={lhs} < 2U-2P-Z={rhs}")
    st.slack[lhs - rhs] += 1
    st.c["U"] += U
    st.c["P"] += P
    st.c["Z"] += Z
    st.c["F"] += len(F)


def run_config(cfg, st):
    if not check_independent(cfg):
        st.bad("INPUT", "configuration not independent")
        return
    st.c["configs"] += 1
    odd_ip, comps = components_of_R(cfg)
    for R in comps:
        analyse(cfg, R, odd_ip, st)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--n-random", type=int, default=300, help="random configurations per generator")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--domain", choices=["diamond", "box"], default="diamond")
    ap.add_argument("--N-min", type=int, default=6)
    ap.add_argument("--N-max", type=int, default=12)
    args = ap.parse_args(argv)
    rng = random.Random(args.seed)
    st = Stats()

    for name, A in HAND.items():
        dom = Domain(10, args.domain)
        hs = Stats()
        cfg = config_from_odd_set(dom, A)
        run_config(cfg, hs)
        print(f"HAND {name}: contours={hs.c['contours']} "
              f"leaves={{{', '.join(f'{k}: {v}' for k, v in sorted(hs.c.items()) if k.startswith('witness'))}}} "
              f"adjacent_pairs={hs.c['adjacent_pairs']} opposite_isolated={hs.c['opposite_isolated_pairs']} "
              f"U={hs.c['U']} P={hs.c['P']} Z={hs.c['Z']} F={hs.c['F']} "
              f"failures={sum(v for k, v in hs.c.items() if k.startswith('FAIL'))}")
        for f in hs.fail:
            print("  " + f)
        st.c.update(hs.c)
        st.fail.extend(hs.fail)
        st.slack.update(hs.slack)

    for _ in range(args.n_random):
        N = rng.randint(args.N_min, args.N_max)
        dom = Domain(N, args.domain)
        kind = rng.randrange(4)
        if kind == 3:
            cfg = gen_corridor(dom, rng)
        elif kind == 0:
            cfg = gen_glauber(dom, rng.choice([0.5, 1, 2, 3, 5, 8]), rng.choice([0, 1, 3, 10, 30]),
                              rng.choice(["odd", "even", "empty", "random"]), rng)
        elif kind == 1:
            cfg = gen_islands(dom, rng.choice([0.1, 0.25, 0.4, 0.55, 0.7, 0.85]), rng)
        else:
            cfg = gen_blob(dom, rng.randint(3, 4 * N * N), rng)
        run_config(cfg, st)

    print("SUMMARY " + " ".join(f"{k}={v}" for k, v in sorted(st.c.items())))
    print("SLACK 2|F|-(2U-2P-Z) histogram: " +
          " ".join(f"{k}:{v}" for k, v in sorted(st.slack.items())))
    nfail = sum(v for k, v in st.c.items() if k.startswith("FAIL"))
    for f in st.fail:
        print("FAILURE " + f)
    print("GEOMETRY " + ("ok" if nfail == 0 else f"FAIL ({nfail})"))
    return 0 if nfail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
