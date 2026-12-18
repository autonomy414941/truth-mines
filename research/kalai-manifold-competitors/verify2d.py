# Standalone check of the 2D same-graph pairs (no shared helpers).
import itertools
def parse(s): return [tuple(int(c) for c in w) for w in s.split()]
def is_closed_surface(F):
    from collections import defaultdict
    edges = defaultdict(int)
    for f in F:
        for e in itertools.combinations(sorted(f), 2): edges[e] += 1
    if any(c != 2 for c in edges.values()): return False
    for v in {x for f in F for x in f}:
        link = [tuple(sorted(set(f) - {v})) for f in F if v in f]
        adj = defaultdict(list)
        for a, b in link: adj[a].append(b); adj[b].append(a)
        start = link[0][0]; seen = {start}; st = [start]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b not in seen: seen.add(b); st.append(b)
        if len(seen) != len(adj) or any(len(x) != 2 for x in adj.values()): return False
    return True
def chi(F):
    V = {x for f in F for x in f}; E = {e for f in F for e in itertools.combinations(sorted(f), 2)}
    return len(V) - len(E) + len(F)
def orientable(F):
    # try to orient: sign s[f] in {+1,-1}; adjacent triangles must induce opposite orientations on the shared edge
    def edge_sign(f, e):
        a, b, c = f; cyc = [(a, b), (b, c), (c, a)]
        return 1 if e in cyc else -1
    s = {0: 1}; st = [0]
    while st:
        i = st.pop()
        for j in range(len(F)):
            sh = set(F[i]) & set(F[j])
            if j == i or len(sh) != 2: continue
            x, y = sorted(sh)
            need = -s[i] * edge_sign(F[i], (x, y)) * edge_sign(F[j], (x, y))
            if j in s:
                if s[j] != need: return False
            else: s[j] = need; st.append(j)
    return True
def adj(F, i, j): return i != j and len(set(F[i]) & set(F[j])) == 2
for A, B in [("012 013 024 035 045 125 134 146 156 246 257 267 347 356 367 457",
              "045 035 024 013 012 456 357 347 346 247 256 267 157 136 167 125"),
             ("012 013 024 034 125 136 145 147 167 235 237 248 278 347 356 458 567 578",
              "024 034 012 013 246 349 268 368 389 467 167 125 157 136 479 258 789 578")]:
    A, B = parse(A), parse(B)
    m = len(A)
    same = all(adj(A, i, j) == adj(B, i, j) for i in range(m) for j in range(m))
    print('facets', m, 'graph-identical under listed order:', same,
          '| A: surface', is_closed_surface(A), 'chi', chi(A), 'orientable', orientable(A),
          '| B: surface', is_closed_surface(B), 'chi', chi(B), 'orientable', orientable(B),
          '| distinct facets', len(set(A)) == m and len(set(B)) == m)
