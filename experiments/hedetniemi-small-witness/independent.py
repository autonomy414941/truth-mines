#!/usr/bin/env python3
"""Independent verifier for two explicit counterexamples to Hedetniemi's conjecture.

Written from the textual specification only; no author code was consulted.

For c in {4, 5} the specification gives a source graph W = W(s, t) and a list of
columns f_0, ..., f_{m-1} : V(W) -> {0, ..., c-1}.  From them:

  G = image of W under v -> row(v) = (f_0(v), ..., f_{m-1}(v)); the edges of G
      are the images of the edges of W.
  H = graph on the column indices; i ~ j iff i != j and f_i(u) != f_j(v) for
      every ordered pair (u, v) of adjacent vertices of W (both orientations of
      every source edge).

Chain of claims and what this script does with each:
  (1) No edge of W collapses to a loop, so v -> row(v) is a homomorphism W -> G
      and G is a simple graph.                                       [computed]
  (2) G has an explicit (c+1)-colouring given by the certificate in the spec.
                                                                     [computed]
      chi(G) >= c+1 follows from (1) and the cited theorem
      chi(W(s, t)) = t = c+1.                       [NOT computed; cited theorem]
  (3) Columns 0..c-1 are the constants 0..c-1, so they span K_c in H. [computed]
  (4) H has no c-colouring and has a (c+1)-colouring, so chi(H) = c+1.
      Exhaustive search, two independent search procedures.         [computed]
  (5) (row, j) -> row[j] is a proper c-colouring of G x H.         [computed]
      chi(G x H) >= chi(G x K_c) >= c because chi(G) >= c: a (c-1)-colouring of
      G x K_c repeats a colour in every fibre {g} x K_c; choosing one repeated
      colour per fibre properly colours G.                    [proof, not code]

Usage:
  python3 independent.py                  # both cases, official parameters
  python3 independent.py --case 4         # one case
  python3 independent.py --json out.json  # also dump G rows, H edges, colourings
  python3 independent.py --w-sanity       # small-case check of chi(W(s,t)) = t
  python3 independent.py --case 4 --s 3   # smoke run with non-official s
Exit status 0 iff every theorem check and every count check passes.
"""

import argparse
import itertools
import json
import operator
import sys
import time

sys.setrecursionlimit(20000)

# Counts stated in the specification: |W|, |E W|, |G|, |E G|, |H|, |E H|.
EXPECTED = {
    4: {"W": 5525, "EW": 21970, "G": 2001, "EG": 7918, "H": 34, "EH": 159},
    5: {"W": 4686, "EW": 36015, "G": 1176, "EG": 8835, "H": 30, "EH": 153},
}
OFFICIAL_S = {4: 7, 5: 4}
T_OF_C = {4: 5, 5: 6}


# ---------------------------------------------------------------- bitsets

def members(x):
    """Indices of the set bits of a non-negative int, ascending."""
    return [k for k, ch in enumerate(bin(x)[:1:-1]) if ch == "1"]


def bits_of(flags):
    """Bitset whose bit k is set iff flags[k] is true."""
    return int("0" + "".join("1" if f else "0" for f in reversed(flags)), 2)


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------- source graph

def w_adjacent(u, v, s):
    """Adjacency rule of W(s, t): every coordinate differs by 1 or both equal s."""
    return all(abs(a - b) == 1 or a == b == s for a, b in zip(u, v))


class SourceGraph:
    """W(s, t): v in {0..s}^t with exactly one 0 and at least one 1."""

    def __init__(self, s, t):
        self.s, self.t = s, t
        self.verts = [v for v in itertools.product(range(s + 1), repeat=t)
                      if v.count(0) == 1 and 1 in v]
        self.n = len(self.verts)
        index = {v: k for k, v in enumerate(self.verts)}
        self.nbrs = []
        for v in self.verts:
            options = []
            for x in v:
                o = [y for y in (x - 1, x + 1) if 0 <= y <= s]
                if x == s:
                    o.append(s)
                options.append(o)
            self.nbrs.append(sorted(index[u] for u in itertools.product(*options)
                                    if u in index))
        self.edges = [(a, b) for a in range(self.n) for b in self.nbrs[a] if a < b]
        self.adj = [0] * self.n
        for a, nb in enumerate(self.nbrs):
            x = 0
            for b in nb:
                x |= 1 << b
            self.adj[a] = x
        self.zero = [v.index(0) for v in self.verts]
        self.all = (1 << self.n) - 1

    def nbhd(self, S):
        """Union of open neighbourhoods of the vertices in bitset S."""
        out = 0
        adj = self.adj
        for k in members(S):
            out |= adj[k]
        return out

    def self_check(self, brute):
        """Neighbour lists obey the rule, are symmetric, and have no loops."""
        problems = []
        for a, nb in enumerate(self.nbrs):
            for b in nb:
                if a == b:
                    problems.append(("loop", a))
                if not w_adjacent(self.verts[a], self.verts[b], self.s):
                    problems.append(("rule", a, b))
                if not (self.adj[b] >> a) & 1:
                    problems.append(("asym", a, b))
        if brute:
            count = sum(1 for a in range(self.n) for b in range(a + 1, self.n)
                        if w_adjacent(self.verts[a], self.verts[b], self.s))
            if count != len(self.edges):
                problems.append(("brute-count", count, len(self.edges)))
        return problems


# ---------------------------------------------------------------- columns

class ColumnBuilder:
    def __init__(self, W):
        self.W = W
        self.cols = []
        self.labels = []

    def add(self, label, parts, default):
        """Column with value `value` on each disjoint bitset in parts, else default."""
        vals = bytearray([default]) * self.W.n
        seen = 0
        for bits, value in parts:
            if bits & seen:
                raise AssertionError(f"overlapping parts in column {label!r}")
            seen |= bits
            for k in members(bits):
                vals[k] = value
        self.cols.append(bytes(vals))
        self.labels.append(label)


def c4_columns(W):
    """Constants, root, then the tree ((0,1),(2,(3,4))) visited in preorder."""
    c = 4
    if W.t != 5:
        raise ValueError("c=4 construction needs t=5")
    cb = ColumnBuilder(W)
    for a in range(c):
        cb.add(f"const {a}", [], a)
    A = bits_of([z in (0, 1) for z in W.zero])
    cb.add("root: 0 on A else 1", [(A, 0)], 1)
    root = len(cb.cols) - 1

    def visit(block, L, a, b, S):
        if a == b:
            raise AssertionError("visit called with a == b")
        d, e = [x for x in range(c) if x not in (a, b)]
        B = W.nbhd(S)
        if len(block) == 1:
            i = block[0]
            NB = W.nbhd(B)
            cb.add(f"leaf {i}: {d} on B else {a}", [(B, d)], a)
            cb.add(f"leaf {i}: {b} on N(B) else {d}", [(NB, b)], d)
            cb.add(f"leaf {i}: {e} on B else {a}", [(B, e)], a)
            cb.add(f"leaf {i}: {b} on N(B) else {e}", [(NB, b)], e)
            return
        i, R = block[0], block[1:]
        P = B & bits_of([v[i] <= L + 1 and (v[i] - (L + 1)) % 2 == 0 for v in W.verts])
        Q = B & ~P
        cb.add(f"split {block} L={L}: {d} on P, {e} on Q, else {a}", [(P, d), (Q, e)], a)
        for D, color, U in (((i,), d, P), (R, e, Q)):
            T = W.nbhd(U)
            cb.add(f"bridge {block}->{D}: {b} on N(U) else {color}", [(T, b)], color)
            visit(D, L + 2, b, color, T)

    visit((0, 1), 0, 0, 1, A)
    visit((2, 3, 4), 0, 1, 0, W.all & ~A)
    return cb.cols, cb.labels, root


def c5_row(v):
    row = [0, 1, 2, 3, 4, v.index(0) // 2]
    for q in range(3):
        x, y = v[2 * q], v[2 * q + 1]
        in_b = 1 in (x, y)
        in_d = x in (0, 2) or y in (0, 2)
        r = (q + 2) % 3
        row += [3 if in_b else q, 4 if in_b else q, 4 if in_d else 3,
                3 if in_d else 4, r if in_d else 4]
        for w in (3, 4, r):
            row.append(q if x in (1, 3) else ((q + 1) % 3 if y in (1, 3) else w))
    return row


def c5_columns(W):
    if W.t != 6:
        raise ValueError("c=5 construction needs t=6")
    rows = [c5_row(v) for v in W.verts]
    m = len(rows[0])
    cols = [bytes(r[k] for r in rows) for k in range(m)]
    labels = [f"const {a}" for a in range(5)] + ["root: zero//2"]
    for q in range(3):
        r = (q + 2) % 3
        labels += [f"q{q}: 3 if B else {q}", f"q{q}: 4 if B else {q}",
                   f"q{q}: 4 if D else 3", f"q{q}: 3 if D else 4",
                   f"q{q}: {r} if D else 4"]
        labels += [f"q{q}: outside w={w}" for w in (3, 4, r)]
    return cols, labels, 5


# ---------------------------------------------------------------- colouring search

class BudgetExceeded(Exception):
    pass


def dsatur_colouring(n, adj, k, pins, budget=None):
    """Exhaustive DSATUR backtracking. adj: list of int bitmasks.

    pins maps vertices to colours 0..p-1 (all used).  Unused colours are
    interchangeable, so a vertex may take at most one new colour; this keeps
    the search complete.  Returns a colour list or None.  With a node budget,
    raises BudgetExceeded instead of answering when the budget runs out.
    """
    nodes = [0]
    colour = [-1] * n
    cls = [0] * k
    for v, col in pins.items():
        if col >= k or adj[v] & cls[col]:
            return None
        colour[v] = col
        cls[col] |= 1 << v
    used = len(set(pins.values()))
    if set(pins.values()) != set(range(used)):
        raise ValueError("pins must use colours 0..p-1")
    uncoloured = ((1 << n) - 1) & ~sum(1 << v for v in pins)

    def rec(unc, used):
        if not unc:
            return True
        nodes[0] += 1
        if budget is not None and nodes[0] > budget:
            raise BudgetExceeded
        best, best_key, best_forb = -1, None, 0
        for v in members(unc):
            forb = 0
            for col in range(k):
                if adj[v] & cls[col]:
                    forb |= 1 << col
            sat = popcount(forb)
            if sat == k:
                return False
            key = (sat, popcount(adj[v] & unc))
            if best_key is None or key > best_key:
                best, best_key, best_forb = v, key, forb
        v = best
        for col in range(min(k, used + 1)):
            if not (best_forb >> col) & 1:
                colour[v] = col
                cls[col] |= 1 << v
                if rec(unc & ~(1 << v), max(used, col + 1)):
                    return True
                cls[col] &= ~(1 << v)
        colour[v] = -1
        return False

    return colour if rec(uncoloured, used) else None


def static_colouring(n, nbrs, k, first):
    """Second, independent search: fixed vertex order, first-occurrence colours.

    `first` lists vertices placed first (a clique, so they get 0, 1, ...).
    The rest follow greedily by most neighbours already placed.
    """
    order = list(first)
    placed = set(order)
    rest = [v for v in range(n) if v not in placed]
    while rest:
        v = max(rest, key=lambda x: (sum(1 for u in nbrs[x] if u in placed),
                                     len(nbrs[x]), -x))
        order.append(v)
        placed.add(v)
        rest.remove(v)
    colour = [-1] * n

    def rec(p, used):
        if p == n:
            return True
        v = order[p]
        forb = 0
        for u in nbrs[v]:
            if colour[u] >= 0:
                forb |= 1 << colour[u]
        for col in range(min(k, used + 1)):
            if not (forb >> col) & 1:
                colour[v] = col
                if rec(p + 1, max(used, col + 1)):
                    return True
        colour[v] = -1
        return False

    return colour if rec(0, 0) else None


def is_proper(colouring, edges, k):
    return (all(0 <= x < k for x in colouring)
            and all(colouring[a] != colouring[b] for a, b in edges))


def induced(n, edges, keep):
    """Induced subgraph on the vertex list keep, relabelled 0..len(keep)-1."""
    pos = {v: i for i, v in enumerate(keep)}
    sub = [(pos[a], pos[b]) for a, b in edges if a in pos and b in pos]
    return len(keep), sub


def adjacency(n, edges):
    adj = [0] * n
    nbrs = [[] for _ in range(n)]
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
        nbrs[a].append(b)
        nbrs[b].append(a)
    return adj, nbrs


# ---------------------------------------------------------------- one case

class Report:
    def __init__(self):
        self.items = []

    def check(self, kind, name, ok, detail=""):
        self.items.append((kind, name, bool(ok), detail))
        tag = "PASS" if ok else "FAIL"
        print(f"  [{tag}] ({kind}) {name}" + (f": {detail}" if detail else ""))
        return ok

    def note(self, text):
        print(f"  [info] {text}")

    def failed(self, kinds):
        return [it for it in self.items if it[0] in kinds and not it[2]]


def h_edges_by_lists(W, cols):
    """Method A: scan both orientations of every source edge explicitly."""
    src = [bytes(col[u] for u, _ in W.edges) for col in cols]
    dst = [bytes(col[v] for _, v in W.edges) for col in cols]
    m = len(cols)
    out = []
    for i in range(m):
        for j in range(i + 1, m):
            if not any(map(operator.eq, src[i], dst[j])) and \
               not any(map(operator.eq, dst[i], src[j])):
                out.append((i, j))
    return out


def h_edges_by_bitsets(W, cols, c):
    """Method B: i ~ j iff N({f_i = a}) and {f_j = a} are disjoint for all a."""
    m = len(cols)
    level = [[bits_of([x == a for x in col]) for a in range(c)] for col in cols]
    nlevel = [[W.nbhd(level[i][a]) for a in range(c)] for i in range(m)]
    ordered = {(i, j) for i in range(m) for j in range(m) if i != j
               and all(nlevel[i][a] & level[j][a] == 0 for a in range(c))}
    symmetric = all((j, i) in ordered for i, j in ordered)
    return sorted((i, j) for i, j in ordered if i < j), symmetric


def verify_case(c, s, report_json, run_criticality):
    t = T_OF_C[c]
    official = (s == OFFICIAL_S[c])
    rep = Report()
    started = time.time()
    print(f"\n=== case c={c}: source W({s},{t}){'' if official else ' [NON-OFFICIAL s]'} ===")

    W = SourceGraph(s, t)
    problems = W.self_check(brute=W.n <= 400)
    rep.check("theorem", "source graph W: neighbour lists obey the rule, symmetric, loopless",
              not problems, f"|W|={W.n}, |E W|={len(W.edges)}" if not problems else str(problems[:5]))

    cols, labels, root = (c4_columns if c == 4 else c5_columns)(W)
    m = len(cols)
    rep.check("theorem", "every column value lies in [0,c)",
              all(max(col) < c for col in cols), f"{m} columns")
    rep.check("theorem", "columns 0..c-1 are the constants 0..c-1",
              all(set(cols[a]) == {a} for a in range(c)))
    rep.check("brief", "root column sits at index c", root == c, f"root index {root}")
    rep.note(f"distinct columns as functions on V(W): {len(set(cols))} of {m}")

    # G: image of W under the row map.
    rows = list(zip(*cols))
    gid_of_row = {}
    gid = [gid_of_row.setdefault(r, len(gid_of_row)) for r in rows]
    grows = list(gid_of_row)
    collapsed = sum(1 for u, v in W.edges if gid[u] == gid[v])
    rep.check("theorem", "no source edge collapses (G loopless; W -> G homomorphism)",
              collapsed == 0, f"collapsed edges: {collapsed}")
    gedges = sorted({(min(gid[u], gid[v]), max(gid[u], gid[v]))
                     for u, v in W.edges if gid[u] != gid[v]})

    # (c+1)-colouring certificate for G.
    if c == 4:
        fibre_zero = [set() for _ in grows]
        for v in range(W.n):
            fibre_zero[gid[v]].add(W.zero[v])
        determined = all(len(z) == 1 for z in fibre_zero)
        rep.check("theorem", "c=4 certificate: all preimages of each row share one zero index",
                  determined)
        gcol = [min(z) for z in fibre_zero]
    else:
        def cert(row):
            q = row[5]
            return 2 * q + int(row[6 + 8 * q + 5] == q)
        qs_ok = all(r[5] in (0, 1, 2) for r in grows)
        rep.check("theorem", "c=5 certificate: row[5] in {0,1,2}", qs_ok)
        gcol = [cert(r) for r in grows] if qs_ok else [0] * len(grows)
        fibre_zero = [set() for _ in grows]
        for v in range(W.n):
            fibre_zero[gid[v]].add(W.zero[v])
        rep.note("zero index is a function of the row: "
                 f"{all(len(z) == 1 for z in fibre_zero)}")
    rep.check("theorem", f"certificate is a proper {c + 1}-colouring of G",
              is_proper(gcol, gedges, c + 1), f"colours used: {len(set(gcol))}")
    rep.note(f"chi(G) >= {c + 1} is NOT computed here; it follows from the checked "
             f"homomorphism W({s},{t}) -> G and the cited theorem chi(W(s,t)) = t")

    # H by two methods.
    h_a = h_edges_by_lists(W, cols)
    h_b, sym = h_edges_by_bitsets(W, cols, c)
    rep.check("theorem", "H: bitset relation is symmetric", sym)
    rep.check("theorem", "H: explicit edge-list method and bitset method agree",
              h_a == h_b, f"|H|={m}, |E H|={len(h_a)}")
    hedges = h_a
    hset = set(hedges)
    rep.check("theorem", "anchor columns 0..c-1 span K_c in H",
              all((i, j) in hset for i in range(c) for j in range(i + 1, c)))

    adj, nbrs = adjacency(m, hedges)
    pins = {a: a for a in range(c)}
    col_c_d = dsatur_colouring(m, adj, c, pins)
    col_c_s = static_colouring(m, nbrs, c, list(range(c)))
    rep.check("theorem", f"H has no {c}-colouring (DSATUR, anchors pinned)", col_c_d is None)
    rep.check("theorem", f"H has no {c}-colouring (static order, independent search)",
              col_c_s is None)
    col_c1 = dsatur_colouring(m, adj, c + 1, pins)
    col_c1_s = static_colouring(m, nbrs, c + 1, list(range(c)))
    rep.check("theorem", f"H has a {c + 1}-colouring (verified edge by edge)",
              col_c1 is not None and is_proper(col_c1, hedges, c + 1)
              and col_c1_s is not None and is_proper(col_c1_s, hedges, c + 1))
    if col_c_d is None and col_c_s is None and col_c1 is not None:
        rep.note(f"chi(H) = {c + 1} exactly")

    # Brief: deleting the root column makes H c-colourable.
    keep = [v for v in range(m) if v != root]
    n2, e2 = induced(m, hedges, keep)
    a2, _ = adjacency(n2, e2)
    sub = dsatur_colouring(n2, a2, c, {a: a for a in range(c)})
    rep.check("brief", f"H minus root column {root} is {c}-colourable (verified)",
              sub is not None and is_proper(sub, e2, c))

    # Column criticality: which single columns can go while chi(H) stays c+1.
    removable = []
    if run_criticality and col_c_d is not None:
        rep.note(f"criticality scan skipped: H itself is {c}-colourable")
    elif run_criticality:
        for x in range(m):
            keep = [v for v in range(m) if v != x]
            n3, e3 = induced(m, hedges, keep)
            a3, nb3 = adjacency(n3, e3)
            anchors = [keep.index(a) for a in range(c) if a != x]
            got = dsatur_colouring(n3, a3, c, {v: i for i, v in enumerate(anchors)})
            if got is not None:
                if not is_proper(got, e3, c):
                    rep.check("theorem", f"criticality colouring for column {x} is proper", False)
                continue
            confirm = static_colouring(n3, nb3, c, anchors)
            removable.append(x)
            restricted = list(zip(*[cols[k] for k in keep]))
            rid = {}
            rg = [rid.setdefault(r, len(rid)) for r in restricted]
            rcoll = sum(1 for u, v in W.edges if rg[u] == rg[v])
            rep.note(f"column {x} ({labels[x]}) is removable: H-{x} still not {c}-colourable"
                     f" (static search agrees: {confirm is None}); image of W on the other"
                     f" columns has {len(rid)} rows, {rcoll} collapsed source edges")
        rep.note("H is vertex-critical (every single column deletion makes it "
                 f"{c}-colourable): {not removable}")

    # Product colouring (row, j) -> row[j].
    ga = [bytes(grows[a][k] for a, _ in gedges) for k in range(m)]
    gb = [bytes(grows[b][k] for _, b in gedges) for k in range(m)]
    bad = sum(1 for i, j in hedges
              if any(map(operator.eq, ga[i], gb[j])) or any(map(operator.eq, gb[i], ga[j])))
    rep.check("theorem", f"(row, j) -> row[j] properly {c}-colours G x H",
              bad == 0, f"|E(GxH)|={2 * len(gedges) * len(hedges)}, bad H edges: {bad}")

    counts = {"W": W.n, "EW": len(W.edges), "G": len(grows), "EG": len(gedges),
              "H": m, "EH": len(hedges)}
    if official:
        for key, want in EXPECTED[c].items():
            rep.check("count", f"{key}", counts[key] == want, f"got {counts[key]}, spec {want}")
    else:
        rep.note(f"counts (no comparison for non-official s): {counts}")

    elapsed = time.time() - started
    rep.note(f"case time {elapsed:.1f}s")
    out = {
        "c": c, "s": s, "t": t, "official": official, "counts": counts,
        "column_labels": labels, "root_column": root,
        "H_edges": hedges, "H_colouring_c_plus_1": col_c1,
        "removable_columns": removable if run_criticality else None,
        "G_rows": sorted("".join(map(str, r)) for r in grows) if report_json else None,
        "failed": [it[:2] for it in rep.failed({"theorem", "count", "brief"})],
    }
    return rep, out


# ---------------------------------------------------------------- W sanity

W_SANITY = [(1, 3), (2, 3), (3, 3), (7, 3), (1, 4), (2, 4), (3, 4), (4, 4),
            (1, 5), (2, 5)]
def w_sanity(budget):
    """Small cases of chi(W(s,t)) = t, as a check on the transcribed definition.

    This does not cover W(7,5) or W(4,6); those rest on the cited theorem.
    Plain backtracking is weak on these graphs, so cases that exceed the node
    budget are reported as undecided, not as failures.
    """
    print("\n=== sanity: chi(W(s,t)) = t on small cases (not part of the proof) ===")
    ok_all = True
    for s, t in W_SANITY:
        W = SourceGraph(s, t)
        problems = W.self_check(brute=W.n <= 400)
        upper = is_proper(W.zero, W.edges, t)
        try:
            found = dsatur_colouring(W.n, W.adj, t - 1, {}, budget=budget)
            lower = "yes" if found is None else "NO, colouring found"
        except BudgetExceeded:
            found, lower = None, f"undecided after {budget} nodes"
        ok = not problems and upper and not lower.startswith("NO")
        ok_all &= ok
        print(f"  [{'PASS' if ok else 'FAIL'}] W({s},{t}): |W|={W.n}, |E|={len(W.edges)}, "
              f"zero-index colouring proper={upper}, no {t - 1}-colouring: {lower}")
    return ok_all


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--case", type=int, choices=(4, 5), action="append",
                    help="run only this case (repeatable); default both")
    ap.add_argument("--s", type=int, help="override s (smoke runs; disables count checks)")
    ap.add_argument("--json", help="write G rows, H edges and colourings to this file")
    ap.add_argument("--no-criticality", action="store_true",
                    help="skip the single-column deletion scan of H")
    ap.add_argument("--w-sanity", action="store_true",
                    help="also check chi(W(s,t)) = t on small (s,t)")
    ap.add_argument("--w-sanity-budget", type=int, default=50000,
                    help="search nodes per small case before reporting undecided")
    args = ap.parse_args()

    cases = args.case or [4, 5]
    failures = []
    dump = []
    for c in cases:
        s = args.s if args.s is not None else OFFICIAL_S[c]
        rep, out = verify_case(c, s, args.json is not None, not args.no_criticality)
        failures += [(c,) + it[:2] for it in rep.failed({"theorem", "count", "brief"})]
        dump.append(out)
    if args.w_sanity and not w_sanity(args.w_sanity_budget):
        failures.append(("sanity", "W", "chi(W(s,t)) = t small cases"))
    if args.json:
        with open(args.json, "w") as fh:
            json.dump(dump, fh, indent=1)
    print("\n=== summary ===")
    if failures:
        for f in failures:
            print("  FAIL", f)
    else:
        print("  all checks passed")
    print("  not computed: chi(W(s,t)) >= t for the official (s,t) (cited theorem);"
          " chi(G x H) >= c by the fibre argument in the docstring")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
