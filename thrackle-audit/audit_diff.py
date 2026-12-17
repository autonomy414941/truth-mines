"""Differential audit: independent genus evaluator vs brian-egra BaseThrackleModel.

Independent evaluator coded directly from dart/rotation definitions.
Conventions (mine): orders[e] lists crossing partners from edges[e][0] to
edges[e][1]; sign[(i,j)]=+1 -> CCW dart cycle [iF,jF,iB,jB], -1 -> [iF,jB,iB,jF];
vrot[v] = CCW cyclic list of incident edges (outgoing darts in list order).
Their decoder: before_var true iff a precedes b; sign_var true iff my sign=-1
(their True cycle is (e1_fwd,e2_bwd,e1_bwd,e2_fwd) = my -1); vrot: [ref]+rest.
"""
import itertools, random, sys
import os as _os; _here=_os.path.dirname(_os.path.abspath(__file__)); sys.path.insert(0,_here); sys.path.insert(0,_os.path.join(_here,"upstream"))
import thrackle_encoder as te


def my_genus(n, edges, orders, signs, vrots, subset=None):
    m = len(edges)
    S = sorted(subset) if subset is not None else list(range(m))
    Sset = set(S)
    # darts: (e, seg, d) d=0 fwd (u->v), 1 bwd; index dict
    dart_id = {}
    darts = []
    segs = {}
    for e in S:
        c = [f for f in orders[e] if f in Sset]
        segs[e] = c
        for s in range(len(c) + 1):
            for d in (0, 1):
                dart_id[(e, s, d)] = len(darts)
                darts.append((e, s, d))
    D = len(darts)
    def alpha(x):
        e, s, d = darts[x]
        return dart_id[(e, s, 1 - d)]
    # outgoing dart at original vertex v along e
    def out_at(v, e):
        u, w = edges[e]
        if v == u:
            return dart_id[(e, 0, 0)]
        else:
            return dart_id[(e, len(segs[e]), 1)]
    # outgoing darts at crossing {i,j}: toward edges[i][1] (iF) / edges[i][0] (iB)
    def cross_out(e, f, toward_head):
        q = segs[e].index(f)  # crossing boundary p=q+1
        if toward_head:
            return dart_id[(e, q + 1, 0)]
        else:
            return dart_id[(e, q, 1)]
    nxt = [-1] * D
    # original vertices
    inc = {}
    for e in S:
        u, w = edges[e]
        inc.setdefault(u, []).append(e)
        inc.setdefault(w, []).append(e)
    for v, es in inc.items():
        if len(es) == 1:
            d = out_at(v, es[0]); nxt[d] = d
        elif len(es) == 2:
            a, b = out_at(v, es[0]), out_at(v, es[1])
            nxt[a] = b; nxt[b] = a
        else:
            cyc = [e for e in vrots[v] if e in Sset]
            L = len(cyc)
            for t in range(L):
                nxt[out_at(v, cyc[t])] = out_at(v, cyc[(t + 1) % L])
    # crossings
    pairs = set()
    for e in S:
        for f in segs[e]:
            pairs.add((min(e, f), max(e, f)))
    for (i, j) in pairs:
        iF = cross_out(i, j, True); iB = cross_out(i, j, False)
        jF = cross_out(j, i, True); jB = cross_out(j, i, False)
        cyc = [iF, jF, iB, jB] if signs[(i, j)] == 1 else [iF, jB, iB, jF]
        for t in range(4):
            nxt[cyc[t]] = cyc[(t + 1) % 4]
    # faces
    vis = [False] * D
    F = 0
    for x in range(D):
        if not vis[x]:
            F += 1
            cur = x
            while not vis[cur]:
                vis[cur] = True
                cur = nxt[alpha(cur)]
    V = len(inc) + len(pairs)
    E = D // 2
    # components of planarization via dart connectivity (alpha + nxt generate)
    parent = list(range(D))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb: parent[ra] = rb
    for x in range(D):
        union(x, alpha(x)); union(x, nxt[x])
    c = len(set(find(x) for x in range(D))) if D else 0
    chi = V - E + F
    g = (2 * c - chi) // 2
    return g, V, E, F, c


def to_model_set(model, orders, signs, vrots):
    ms = set()
    for (e, a, b), vid in model.before_var.items():
        if orders[e].index(a) < orders[e].index(b):
            ms.add(vid)
    for (i, j), vid in model.sign_var.items():
        if signs[(i, j)] == -1:
            ms.add(vid)
    for (v, a, b), vid in model.vrot_var.items():
        cyc = vrots[v]
        ref = model.adj_v[v][0]
        r = cyc.index(ref)
        rest = cyc[r + 1:] + cyc[:r]
        if rest.index(a) < rest.index(b):
            ms.add(vid)
    return ms


def random_pattern(rng, n, edges, model):
    orders = {}
    for e in range(len(edges)):
        na = model.nonadj_sorted[e][:]
        rng.shuffle(na)
        orders[e] = na
    signs = {(i, j): rng.choice([1, -1]) for (i, j) in model.cross_pairs}
    vrots = {}
    for v in range(n):
        es = model.adj_v[v][:]
        if len(es) >= 3:
            rng.shuffle(es)
            vrots[v] = es
    return orders, signs, vrots


def run_case(name, n, edges, trials, rng, subsets=False, exhaustive_orders_signs=False):
    model = te.BaseThrackleModel(n, edges, use_symmetry=False)
    bad = 0; tested = 0; g0 = 0
    if exhaustive_orders_signs:
        # only feasible for tiny cases: enumerate all order/sign combos (vrot trivial: cycles)
        per_edge = []
        for e in range(len(edges)):
            per_edge.append(list(itertools.permutations(model.nonadj_sorted[e])))
        for combo in itertools.product(*per_edge):
            orders = {e: list(combo[e]) for e in range(len(edges))}
            for sm in range(1 << len(model.cross_pairs)):
                signs = {}
                for t, (i, j) in enumerate(model.cross_pairs):
                    signs[(i, j)] = 1 if (sm >> t) & 1 else -1
                vrots = {}
                ms = to_model_set(model, orders, signs, vrots)
                g_mine = my_genus(n, edges, orders, signs, vrots)[0]
                g_theirs = model.eval_map_genus(ms, list(range(len(edges))))[0]
                tested += 1
                if g_mine == 0: g0 += 1
                if g_mine != g_theirs:
                    bad += 1
                    if bad <= 3:
                        print(f"  MISMATCH {name}: mine={g_mine} theirs={g_theirs}")
        print(f"{name}: exhaustive tested={tested} genus0={g0} mismatches={bad}")
        return bad
    for _ in range(trials):
        orders, signs, vrots = random_pattern(rng, n, edges, model)
        ms = to_model_set(model, orders, signs, vrots)
        cand = [list(range(len(edges)))]
        if subsets:
            for _ in range(3):
                cand.append(sorted(rng.sample(range(len(edges)), 4)))
        for S in cand:
            g_mine, V, E, F, c = my_genus(n, edges, orders, signs, vrots, subset=S)
            if c != 1:
                continue  # their evaluator assumes connected planarization
            g_theirs = model.eval_map_genus(ms, S)[0]
            tested += 1
            if g_mine == 0: g0 += 1
            if g_mine != g_theirs:
                bad += 1
                if bad <= 3:
                    print(f"  MISMATCH {name} S={S}: mine={g_mine} theirs={g_theirs}")
    print(f"{name}: tested={tested} genus0={g0} mismatches={bad}")
    return bad


def main():
    rng = random.Random(20261217)
    total_bad = 0
    # C5 exhaustive (1024 patterns)
    total_bad += run_case("C5", 5, te.cycle_edges(5), 0, rng, exhaustive_orders_signs=True)
    # C6 random + subsets
    total_bad += run_case("C6", 6, te.cycle_edges(6), 4000, rng, subsets=True)
    # C7 random
    total_bad += run_case("C7", 7, te.cycle_edges(7), 2000, rng, subsets=True)
    # DB(6,6,0): degree-4 vertex
    n1, e1 = te.build_graph_from_spec(("DB", 6, 6, 0))
    total_bad += run_case("DB(6,6,0)", n1, e1, 1500, rng, subsets=True)
    # Theta(2,3,4): two degree-3 vertices
    n2, e2 = te.build_graph_from_spec(("Theta", 2, 3, 4))
    total_bad += run_case("Theta(2,3,4)", n2, e2, 1500, rng, subsets=True)
    # DB(6,8,0)
    n3, e3 = te.build_graph_from_spec(("DB", 6, 8, 0))
    total_bad += run_case("DB(6,8,0)", n3, e3, 800, rng, subsets=True)
    print("TOTAL mismatches:", total_bad)

if __name__ == "__main__":
    main()
