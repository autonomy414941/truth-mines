"""Every cubic graph on at most 10 vertices satisfies the List Edge Colouring Conjecture.  G8, three cubic graphs
on 10 vertices and a cubic graph of girth 5 on 12 vertices have list chromatic index 3 but edge-paintability
index 4.

Graphs are graph6 strings; edge i of a graph is the i-th edge in graph6 order and vertex i of its line graph.

Checks:
  1. GRAPHS lists 1, 2, 5 and 19 connected cubic graphs on 4, 6, 8 and 10 vertices, the counts in OEIS A002851,
     and the graphs of each order have pairwise distinct invariants, so the lists are complete;
  2. each graph is 3-edge-colourable (class 1) or not (class 2), by exhaustive search;
  3. class 1: the coefficient of prod_e x_e^2 in the graph polynomial of L(G) is computed by a frontier dynamic
     program; it is +-6 times the signed one-factorization sum.  When it is nonzero, G is 3-edge-choosable
     (Alon-Tarsi).  It vanishes for exactly seven graphs;
     for each of them cubic-choosability-witnesses.txt gives Nullstellensatz witnesses that rule out every colour
     class outside a short listed set (which therefore contains every admissible class), and every list
     assignment built from listed sets is colourable;
  4. class 2: some exponent vector d <= 3 has a nonzero coefficient, so G is 4-edge-choosable;
  5. cubic-lister-strategies.txt holds winning Lister strategies on the line graphs, with three tokens, for the
     three class 1 graphs on 10 vertices that are not edge 3-paintable and for GIRTH_FIVE, a cubic graph on 12
     vertices of girth 5 without nontrivial 3-edge cuts, whose 3-edge-choosability is checked as in 3 (no list
     assignment can be built from its listed classes); lister-strategy.txt does the same for G8.  For these
     four graphs an exponent vector d <= 3 with a nonzero coefficient gives edge 4-paintability (Schauz).
Run: python3 -E -B -O verify_small_cubic_graphs.py"""

import itertools
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))

GRAPHS = {
    4: ["C~"],
    6: ["EFz_", "EUxo"],
    8: ["G?zTb_", "GCrb`o", "GCZJd_", "GCXmd_", "GCY^B_"],
    10: ["I?BeeOwM?", "I?Bcu`gM?", "I?bFB_wF?", "I?bEHow[?", "I?`bfAWF?", "I?`cu`oJ?", "I?`cspoX?",
         "I?`bM_we?", "I?`cm`gM?", "I?`cmPoM?", "I?`amQoM?", "I?`c]`oM?", "ICOfBaKF?", "ICOf@pSb?",
         "ICOef?kF?", "ICOedPKL?", "ICOedO[X?", "ICQRD_kQ_", "ICQRD_iR?"],
}
CONNECTED_CUBIC_COUNTS = {4: 1, 6: 2, 8: 5, 10: 19}   # OEIS A002851
GIRTH_FIVE = "K?ABEagE`gH_"   # a cubic graph on 12 vertices with the same behaviour, of girth 5
NAMES = {
    "EFz_": "K_{3,3}",
    "GCY^B_": "G8 (K_{3,3} with one vertex truncated)",
    "I?BeeOwM?": "bipartite, order 10",
    "I?bEHow[?": "non-bipartite, order 10",
    "I?`bfAWF?": "K_{3,3} with a vertex replaced by a prism minus a vertex",
    "I?`amQoM?": "K_{3,3} with two vertices truncated on opposite sides",
    "ICOedO[X?": "K_{3,3} with two vertices truncated on the same side",
    GIRTH_FIVE: "girth 5, cyclically 4-edge-connected, order 12",
}
ZERO_COEFFICIENT = set(NAMES) - {GIRTH_FIVE}
NOT_PAINTABLE = {"I?`bfAWF?", "I?`amQoM?", "ICOedO[X?"}
CLASS_TWO = {"I?`cspoX?", "ICOf@pSb?"}   # a graph with a bridge, and the Petersen graph
G8_README = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]


def fail(message):
    raise RuntimeError(message)


def parse(s):
    n = ord(s[0]) - 63
    bits = [((ord(ch) - 63) >> (5 - k)) & 1 for ch in s[1:] for k in range(6)]
    if len(bits) < n * (n - 1) // 2:
        fail("short graph6 string " + s)
    E, b = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[b]:
                E.append((i, j))
            b += 1
    return n, E


def line_graph(E):
    return [(i, j) for i, j in itertools.combinations(range(len(E)), 2) if set(E[i]) & set(E[j])]


def neighbour_masks(m, HE):
    nb = [0] * m
    for i, j in HE:
        nb[i] |= 1 << j; nb[j] |= 1 << i
    return nb


# ---------------------------------------------------------------- 1. the graph lists

def invariant(n, E):
    """sorted per-vertex data: closed walks of lengths 2..9 and the distance distribution"""
    A = [[0] * n for _ in range(n)]
    for a, b in E:
        A[a][b] = A[b][a] = 1
    P = [row[:] for row in A]
    walks = [[] for _ in range(n)]
    for _ in range(2, 10):
        P = [[sum(P[i][k] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        for v in range(n):
            walks[v].append(P[v][v])
    data = []
    for v in range(n):
        dist = {v: 0}
        frontier = [v]
        while frontier:
            nxt = []
            for x in frontier:
                for y in range(n):
                    if A[x][y] and y not in dist:
                        dist[y] = dist[x] + 1
                        nxt.append(y)
            frontier = nxt
        if len(dist) != n:
            return None
        data.append((tuple(walks[v]), tuple(sorted(dist.values()))))
    return tuple(sorted(data))


def check_lists():
    for n, gs in GRAPHS.items():
        if len(gs) != CONNECTED_CUBIC_COUNTS[n]:
            fail("wrong number of graphs on %d vertices" % n)
        seen = set()
        for g in gs:
            nn, E = parse(g)
            if nn != n or any(sum(v in e for e in E) != 3 for v in range(n)):
                fail(g + " is not cubic on %d vertices" % n)
            inv = invariant(n, E)
            if inv is None:
                fail(g + " is disconnected")
            if inv in seen:
                fail("two graphs on %d vertices share an invariant" % n)
            seen.add(inv)
    print("connected cubic graphs: %s on %s vertices, pairwise distinct invariants (OEIS A002851)"
          % ([len(GRAPHS[n]) for n in GRAPHS], list(GRAPHS)))


def replace_vertex(n, E, x, gadget_n, gadget_E, ports):
    """replace vertex x of a cubic graph by a gadget whose port vertices take over x's three edges"""
    nbrs = sorted(b if a == x else a for a, b in E if x in (a, b))
    keep = [e for e in E if x not in e]
    relabel = {v: i for i, v in enumerate(v for v in range(n) if v != x)}
    off = n - 1
    new = [(relabel[a], relabel[b]) for a, b in keep]
    new += [(a + off, b + off) for a, b in gadget_E]
    new += [(relabel[w], p + off) for w, p in zip(nbrs, ports)]
    return n - 1 + gadget_n, new


def check_names():
    """the named graphs are the listed graphs with the same invariant (the lists are complete)"""
    K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    triangle = (3, [(0, 1), (1, 2), (0, 2)], [0, 1, 2])
    prism_minus_vertex = (5, [(0, 1), (1, 2), (0, 2), (1, 3), (2, 4), (3, 4)], [0, 3, 4])
    petersen = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
               [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    n1, T1 = replace_vertex(6, K33, 0, *triangle)              # u1, u2 = old 1, 2 after relabelling
    same = replace_vertex(n1, T1, 0, *triangle)                # truncate another vertex of the same side
    opposite = replace_vertex(n1, T1, 2, *triangle)            # truncate a vertex of the other side
    built = {
        "EFz_": (6, K33),
        "GCY^B_": (8, G8_README),
        "ICOedO[X?": same,
        "I?`amQoM?": opposite,
        "I?`bfAWF?": replace_vertex(6, K33, 0, *prism_minus_vertex),
        "ICOf@pSb?": (10, petersen),
    }
    if invariant(*replace_vertex(6, K33, 0, *triangle)) != invariant(8, G8_README):
        fail("G8 is not K_{3,3} with one vertex truncated")
    lookup = {invariant(*parse(g)): g for n in GRAPHS for g in GRAPHS[n]}
    for g, (n, E) in built.items():
        if any(sum(v in e for e in E) != 3 for v in range(n)) or lookup.get(invariant(n, E)) != g:
            fail("the construction named for %s gives another graph" % g)
    def bipartite(n, E):
        side = {0: 0}
        frontier = [0]
        while frontier:
            x = frontier.pop()
            for a, b in E:
                for p, q in ((a, b), (b, a)):
                    if p == x:
                        if q not in side:
                            side[q] = 1 - side[x]
                            frontier.append(q)
                        elif side[q] == side[x]:
                            return False
        return True
    def has_bridge(n, E):
        return any(invariant(n, [f for f in E if f != e]) is None for e in E)
    if not bipartite(*parse("I?BeeOwM?")) or bipartite(*parse("I?bEHow[?")) or not has_bridge(*parse("I?`cspoX?")):
        fail("a named property fails")
    print("the named graphs match their constructions: K_{3,3}, G8, the three order-10 K_{3,3} modifications, "
          "the Petersen graph (ICOf@pSb?); I?BeeOwM? is bipartite and I?`cspoX? has a bridge")


# ---------------------------------------------------------------- 2. edge colouring

def edge_colourable(E, k):
    m = len(E)
    nb = neighbour_masks(m, line_graph(E))
    col = [-1] * m
    def rec(i):
        if i == m:
            return True
        for c in range(k):
            if all(col[j] != c for j in range(i) if nb[i] >> j & 1):
                col[i] = c
                if rec(i + 1):
                    return True
        col[i] = -1
        return False
    return rec(0)


def signed_sum(n, E):
    """sum over one-factorizations {A, B, C} of the product of the matchings' crossing signs (Pfaffian terms)"""
    def crossing_sign(M):
        sign = 1
        for (a, b), (c, d) in itertools.combinations(M, 2):
            if a < c < b < d or c < a < d < b:
                sign = -sign
        return sign
    pms = []
    def rec(left, M):
        if not left:
            pms.append(frozenset(M))
            return
        v = min(left)
        for e in E:
            w = e[0] if e[1] == v else e[1] if e[0] == v else None
            if w is not None and w in left:
                rec(left - {v, w}, M + [e])
    rec(frozenset(range(n)), [])
    total = 0
    for A, B, C in itertools.combinations(pms, 3):
        if len(A | B | C) == len(E):
            total += crossing_sign(sorted(A)) * crossing_sign(sorted(B)) * crossing_sign(sorted(C))
    return total


# ---------------------------------------------------------------- 3. coefficients

def coefficient(m, HE, removed, d):
    """coefficient of x^d in the product over edges uv (u < v) of H - removed of (x_u - x_v).  Edges are taken
    in the given order; a vertex enters the frontier at its first edge and leaves at its last, where its
    exponent must equal d_v."""
    edges = [(u, v) for u, v in HE if not (removed >> u & 1 or removed >> v & 1)]
    if any(removed >> v & 1 and d[v] for v in range(m)):
        fail("witness exponent on a removed vertex")
    if sum(d) != len(edges):
        return 0
    last = {}
    for i, (u, v) in enumerate(edges):
        last[u] = i; last[v] = i
    if any(d[v] for v in range(m) if v not in last):
        return 0
    active, states = [], {(): 1}
    for i, (u, v) in enumerate(edges):
        for w in (u, v):
            if w not in active:
                active.append(w)
                states = {key + (0,): c for key, c in states.items()}
        pu, pv = active.index(u), active.index(v)
        new = {}
        for key, c in states.items():
            if key[pu] < d[u]:
                t = list(key); t[pu] += 1; t = tuple(t)
                new[t] = new.get(t, 0) + c
            if key[pv] < d[v]:
                t = list(key); t[pv] += 1; t = tuple(t)
                new[t] = new.get(t, 0) - c
        states = new
        for w in (u, v):
            if last[w] == i:
                p = active.index(w)
                states = {key[:p] + key[p + 1:]: c for key, c in states.items() if key[p] == d[w]}
                active.pop(p)
        states = {key: c for key, c in states.items() if c}
        if not states:
            return 0
    return states.get((), 0)


def expansion(m, HE, removed, cap):
    """the product over edges of H - removed, expanded with exponents capped at cap, as a dict"""
    poly = {tuple([0] * m): 1}
    for u, v in HE:
        if removed >> u & 1 or removed >> v & 1:
            continue
        new = {}
        for e, c in poly.items():
            for w, s in ((u, 1), (v, -1)):
                if e[w] < cap:
                    f = list(e); f[w] += 1; f = tuple(f)
                    new[f] = new.get(f, 0) + s * c
        poly = {e: c for e, c in new.items() if c}
    return poly


def four_witness(m, HE):
    """an exponent vector d <= 3 with a nonzero coefficient on L(G): d = 2 except 3 on a set A and 1 on a set B,
    |A| = |B| <= 2.  It gives edge 4-choosability (Alon-Tarsi) and edge 4-paintability (Schauz)."""
    for r in (1, 2):
        for A in itertools.combinations(range(m), r):
            for B in itertools.combinations([v for v in range(m) if v not in A], r):
                d = [2] * m
                for v in A:
                    d[v] = 3
                for v in B:
                    d[v] = 1
                if coefficient(m, HE, 0, d):
                    return A, B
    fail("no exponent vector of the form searched has a nonzero coefficient")


def read_blocks(name, kinds):
    blocks, cur = {}, None
    with open(os.path.join(HERE, name)) as f:
        for line in f:
            p = line.split()
            if not p or p[0].startswith("#"):
                continue
            if p[0] == "graph":
                cur = blocks.setdefault(p[1], [])
            elif p[0] in kinds and cur is not None:
                cur.append(p)
            else:
                fail("malformed line in %s: %s" % (name, line.strip()))
    return blocks


def check_covers(m, HE, adm, k=3, name="H"):
    """every multiset of admissible classes covering each vertex exactly k times has a proper colouring;
    returns the number of such multisets"""
    nb = neighbour_masks(m, HE)
    def colourable(classes):
        col = [-1] * m
        def rec(v):
            if v == m:
                return True
            for c, S in enumerate(classes):
                if S >> v & 1 and all(col[u] != c for u in range(v) if nb[v] >> u & 1):
                    col[v] = c
                    if rec(v + 1):
                        return True
            col[v] = -1
            return False
        return rec(0)

    cnt = [0] * m
    by_low = [[S for S in adm if (S & -S).bit_length() - 1 == v] for v in range(m)]
    chosen = []
    covers = [0]
    def rec():
        v = next((u for u in range(m) if cnt[u] < k), None)
        if v is None:
            covers[0] += 1
            if not colourable(chosen):
                fail(name + ": uncolourable list assignment " + str(chosen))
            return
        def pick(j0, need):
            if need == 0:
                rec(); return
            for j in range(j0, len(by_low[v])):
                S = by_low[v][j]
                if any(cnt[u] >= k for u in range(m) if S >> u & 1):
                    continue
                for u in range(m):
                    if S >> u & 1:
                        cnt[u] += 1
                chosen.append(S)
                pick(j, need - 1)
                chosen.pop()
                for u in range(m):
                    if S >> u & 1:
                        cnt[u] -= 1
        pick(0, k - cnt[v])
    rec()
    return covers[0]


def check_reduction(g, block, k=3):
    """witnesses rule out every non-admissible colour class; every exact k-cover by admissible classes is
    colourable.  Returns (admissible classes, witnesses, covers)."""
    n, E = parse(g)
    m = len(E)
    HE = line_graph(E)
    nb = neighbour_masks(m, HE)
    full = (1 << m) - 1
    adm = None
    ruled = bytearray(1 << m)
    ruled[0] = 1
    nw = 0
    for p in block:
        if p[0] == "admissible":
            adm = [int(x) for x in p[1:]]
            continue
        I = int(p[1]); d = [int(x) for x in p[2:]]
        if I == 0 or I & ~full or len(d) != m or any(nb[v] & I for v in range(m) if I >> v & 1):
            fail(g + ": witness set is not a nonempty independent set")
        if any(x < 0 or x > k - 1 for x in d) or coefficient(m, HE, I, d) == 0:
            fail(g + ": witness coefficient vanishes")
        NI = 0
        for v in range(m):
            if I >> v & 1:
                NI |= nb[v]
        cap = sum(1 << v for v in range(m) if NI >> v & 1 and d[v] == k - 1)
        free = full & ~I & ~cap
        sub = free
        while True:
            ruled[I | sub] = 1
            if sub == 0:
                break
            sub = (sub - 1) & free
        nw += 1
    if adm is None:
        fail(g + ": no admissible line")
    adm_set = set(adm)
    for S in range(1, full + 1):
        if not ruled[S] and S not in adm_set:
            fail(g + ": colour class %d is neither ruled out nor admissible" % S)

    covers = check_covers(m, HE, adm, k, g)
    return len(adm), nw, covers


def check_girth_five():
    """GIRTH_FIVE is cubic, 3-edge-colourable, of girth 5, and every vertex set S with 2 <= |S| <= n - 2 sends at
    least four edges across, so it has no triangle, no 4-cycle, no twins and no nontrivial 3-edge cut"""
    n, E = parse(GIRTH_FIVE)
    adj = [set() for _ in range(n)]
    for a, b in E:
        adj[a].add(b); adj[b].add(a)
    if any(len(adj[v]) != 3 for v in range(n)) or invariant(n, E) is None or not edge_colourable(E, 3):
        fail("the girth-five graph is not a connected class 1 cubic graph")
    girth = n + 1
    for s in range(n):
        dist, parent, queue = {s: 0}, {s: -1}, [s]
        for x in queue:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1; parent[y] = x; queue.append(y)
                elif parent[x] != y:
                    girth = min(girth, dist[x] + dist[y] + 1)
    if girth != 5:
        fail("the girth is %d" % girth)
    for S in range(1, 1 << n):
        size = bin(S).count("1")
        if 2 <= size <= n - 2 and sum(1 for a, b in E if (S >> a & 1) != (S >> b & 1)) < 4:
            fail("a nontrivial 3-edge cut")
    m = len(E)
    if coefficient(m, line_graph(E), 0, [2] * m) != 0 or signed_sum(n, E) != 0:
        fail("the girth-five graph is not zero-sum")
    print("%s: cubic, class 1, girth 5, cyclically 4-edge-connected, signed one-factorization sum 0" % GIRTH_FIVE)


def check_choosability():
    blocks = read_blocks("cubic-choosability-witnesses.txt", ("admissible", "witness"))
    # calibration: the dynamic program against direct expansion on L(G8) and L(K_{3,3})
    rng = random.Random(0)
    checked = 0
    for g in ("GCY^B_", "EFz_"):
        n, E = parse(g)
        m, HE = len(E), line_graph(E)
        nb = neighbour_masks(m, HE)
        indep = [I for I in range(1 << m) if all(not nb[v] & I for v in range(m) if I >> v & 1)]
        for I in [0] + rng.sample(indep, 12):
            poly = expansion(m, HE, I, 2)
            tests = list(poly)
            for _ in range(200):
                tests.append(tuple(0 if I >> v & 1 else rng.randint(0, 2) for v in range(m)))
            for d in tests:
                if coefficient(m, HE, I, list(d)) != poly.get(d, 0):
                    fail("dynamic program disagrees with expansion on " + g)
                checked += 1
    print("frontier dynamic program agrees with direct expansion on %d coefficients of L(G8) and L(K_{3,3})" % checked)
    zero, class2 = set(), set()
    for n in GRAPHS:
        for g in GRAPHS[n]:
            nn, E = parse(g)
            m, HE = len(E), line_graph(E)
            if edge_colourable(E, 3):
                c = coefficient(m, HE, 0, [2] * m)
                if abs(c) != 6 * abs(signed_sum(nn, E)):
                    fail(g + ": coefficient is not 6 times the signed one-factorization sum")
                if c != 0:
                    continue
                zero.add(g)
                if g not in blocks:
                    fail(g + ": zero coefficient and no witnesses")
                na, nw, nc = check_reduction(g, blocks[g])
                print("%-10s %-58s %2d listed classes, %3d witnesses, %6d covers, all colourable"
                      % (g, NAMES.get(g, ""), na, nw, nc))
            else:
                if not edge_colourable(E, 4):
                    fail(g + " is not 4-edge-colourable")
                class2.add(g)
                found = four_witness(m, HE)
                print("%-10s class 2; d = 2 except 3 on %s and 1 on %s has a nonzero coefficient: 4-edge-choosable"
                      % (g, list(found[0]), list(found[1])))
    if zero != ZERO_COEFFICIENT or class2 != CLASS_TWO:
        fail("unexpected classification: zero %s, class 2 %s" % (sorted(zero), sorted(class2)))
    print("every cubic graph on at most 10 vertices has list chromatic index equal to its chromatic index")
    na, nw, nc = check_reduction(GIRTH_FIVE, blocks[GIRTH_FIVE])
    print("%-12s %-52s %2d listed classes, %3d witnesses, %d covers: 3-edge-choosable"
          % (GIRTH_FIVE, NAMES[GIRTH_FIVE], na, nw, nc))


# ---------------------------------------------------------------- 5. Lister strategies

def independent_subsets(verts, nb):
    """all independent subsets (as masks) of the given vertices"""
    out = []
    def rec(i, I):
        if i == len(verts):
            out.append(I)
            return
        rec(i + 1, I)
        v = verts[i]
        if not nb[v] & I:
            rec(i + 1, I | 1 << v)
    rec(0, 0)
    return out


def check_lister_strategy(m, HE, lines, k=3):
    """'R U W t': the substate on W (same tokens) is certified.  'M U X t': Lister marks X; every independent I
    inside X either leaves a vertex of X - I without tokens, or extends to a maximal independent J inside X with
    the state after I restricted to U - J certified.  Every step lowers |U| + sum t."""
    nb = neighbour_masks(m, HE)
    cert = {}
    for p in lines:
        kind, U, X = p[0], int(p[1]), int(p[2])
        t = tuple(int(x) for x in p[3:])
        if kind not in ("R", "M") or len(t) != m or any((t[v] > 0) != bool(U >> v & 1) for v in range(m)):
            fail("malformed certificate line")
        if (U, t) in cert:
            fail("repeated certificate state")
        cert[(U, t)] = (kind, X)
    for (U, t), (kind, X) in cert.items():
        if X == 0 or X & ~U:
            fail("certificate move outside its state")
        if kind == "R":
            if X == U or (X, tuple(t[v] if X >> v & 1 else 0 for v in range(m))) not in cert:
                fail("restriction not certified")
            continue
        verts = [v for v in range(m) if X >> v & 1]
        for Im in independent_subsets(verts, nb):
            if any(t[v] == 1 for v in verts if not Im >> v & 1):
                continue
            J = Im
            for v in verts:
                if not J >> v & 1 and not nb[v] & J:
                    J |= 1 << v
            U2 = U & ~J
            t2 = tuple((t[v] - (1 if X >> v & 1 else 0)) if U2 >> v & 1 else 0 for v in range(m))
            if U2 == 0 or (U2, t2) not in cert:
                fail("Painter escapes the certificate")
    if ((1 << m) - 1, (k,) * m) not in cert:
        fail("the initial state is not certified")
    return len(cert)


def check_strategies():
    blocks = read_blocks("cubic-lister-strategies.txt", ("R", "M"))
    if set(blocks) != NOT_PAINTABLE | {GIRTH_FIVE}:
        fail("strategies are given for %s" % sorted(blocks))
    for g in sorted(blocks):
        n, E = parse(g)
        m, HE = len(E), line_graph(E)
        size = check_lister_strategy(m, HE, blocks[g])
        four_witness(m, HE)
        print("%-10s %-58s Lister wins with 3 tokens (%d states); 4 tokens suffice" % (g, NAMES[g], size))
    with open(os.path.join(HERE, "lister-strategy.txt")) as f:
        size = check_lister_strategy(len(G8_README), line_graph(G8_README), [l.split() for l in f if l.strip()])
    n, E = parse("GCY^B_")
    four_witness(len(E), line_graph(E))
    print("%-10s %-58s Lister wins with 3 tokens (%d states); 4 tokens suffice" % ("GCY^B_", NAMES["GCY^B_"], size))
    print("so these five graphs have list chromatic index 3 and edge-paintability index 4")


def main():
    check_lists()
    check_names()
    check_girth_five()
    check_choosability()
    check_strategies()
    print("all checks passed")


if __name__ == "__main__":
    main()
