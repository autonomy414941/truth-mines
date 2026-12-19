"""Certify an actual 3-sphere containing a non-star induced stacked dual."""
from itertools import combinations
from collections import Counter, defaultdict

ROOTED = [[0,1,2,4],[0,5,3,1],[1,6,4,0],[1,5,6,0],[6,5,4,1],[7,8,6,3],[7,0,5,8],[7,3,0,8],[0,3,5,7],[8,9,5,7],[8,6,9,7],[8,4,6,9],[8,5,4,9],[4,5,6,8],[2,10,3,0],[2,4,10,0],[2,6,11,10],[2,3,6,10],[6,3,11,2],[10,7,4,2],[10,11,7,2],[7,11,4,10],[3,12,7,6],[3,11,12,6],[3,4,11,12],[3,7,4,12],[4,7,11,3]]
PORTS = [[0,1,2],[0,1,3],[0,2,3]]
CONTRACTIONS = [[2,3,4],[6,7,8],[11,12,13],[9,10,32],[5,31,33],[1,30,34],[16,17,18],[19,20,21],[24,25,26],[22,23,38],[27,28,29],[0,35,40],[14,15,41]]
K = lambda f: tuple(sorted(f))


def faces(tets, size):
    return {s for t in tets for s in combinations(K(t), size)}


def incidences(tets):
    f = defaultdict(list)
    for i, t in enumerate(tets):
        assert len(set(t)) == 4
        for s in combinations(K(t), 3):
            f[s].append(i)
    return f


def dual(tets):
    g = {i: set() for i in range(len(tets))}
    for ids in incidences(tets).values():
        assert 1 <= len(ids) <= 2
        if len(ids) == 2:
            i, j = ids
            g[i].add(j)
            g[j].add(i)
    return g


def component(g, start):
    reached, stack = {start}, [start]
    while stack:
        u = stack.pop()
        for v in g[u]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    return reached


def graph(edges):
    result = defaultdict(set)
    for u, v in edges:
        result[u].add(v)
        result[v].add(u)
    return result


def boundary(tets):
    return sorted(f for f, ids in incidences(tets).items() if len(ids) == 1)


def vertex_link(tets, v):
    return [K(x for x in t if x != v) for t in tets if v in t]


def verify_2sphere(tris):
    es = Counter(e for t in tris for e in combinations(t, 2))
    g = graph(es)
    assert all(n == 2 for n in es.values())
    assert len(component(g, min(g))) == len(g)
    assert len(g) - len(es) + len(tris) == 2
    for v in g:
        h = graph(tuple(u for u in t if u != v) for t in tris if v in t)
        assert all(len(a) == 2 for a in h.values())
        assert len(component(h, min(h))) == len(h)


def collapse_at_first_facet(tets):
    cells = set.union(*(faces(tets, d) for d in range(1, 5)))
    cells.remove(K(tets[0]))
    steps = 0
    while len(cells) > 1:
        free = {}
        for c in cells:
            if len(c) >= 2:
                for a in combinations(c, len(c) - 1):
                    free[a] = c if a not in free else None
        # A face with a unique codimension-one coface is free.
        pair = min(((-len(a), a, b) for a, b in free.items() if b is not None), default=None)
        assert pair is not None
        _, a, b = pair
        cells.remove(a)
        cells.remove(b)
        steps += 1
    return steps


def matrix_rank(cols):
    piv = {}
    for x in cols:
        while x:
            h = x.bit_length()
            if h not in piv:
                piv[h] = x
                break
            x ^= piv[h]
    return len(piv)


def boundary_matrix_rank(tets, d):
    cols, rows = faces(tets, d + 1), {f:i for i, f in enumerate(sorted(faces(tets, d)))}
    return matrix_rank(sum(1 << rows[s] for s in combinations(c, d)) for c in cols)


def trivial_group(tets):
    es = sorted(faces(tets, 2))
    reached = {min(min(e) for e in es)}
    tree = set()
    while len(reached) < len({x for e in es for x in e}):
        e = next(e for e in es if len(set(e) & reached) == 1)
        tree.add(e)
        reached.update(e)
    gen = {e:i for i, e in enumerate((e for e in es if e not in tree), start=1)}
    rel = [[gen.get((a,b), 0), gen.get((b,c), 0), -gen.get((a,c), 0)]
           for a,b,c in faces(tets, 3)]
    left = set(gen.values())
    while left:
        reduced = []
        for w in rel:
            r = []
            for x in w:
                if abs(x) in left:
                    if r and r[-1] == -x:
                        r.pop()
                    else:
                        r.append(x)
            reduced.append(r)
        j = next(abs(r[0]) for r in reduced if len(r) == 1)
        left.remove(j)
        rel = reduced
    return len(gen)


P = [K(t) for t in ROOTED] + [K((*t,13)) for t in PORTS]
assert len(P) == len(set(P)) == 30
assert not set.intersection(*(set(t) for t in P))
G = dual(P)
assert all(len(a) == 3 for a in G.values())
assert len(component(G, 0)) == 30
for j, triple in enumerate(CONTRACTIONS, start=30):
    outside = [G[i] - set(triple) for i in triple]
    assert all(set(triple) - {i} <= G[i] for i in triple)
    assert all(len(a) == 1 for a in outside)
    assert len(set.union(*outside)) == 3
    G[j] = set.union(*outside)
    for i, a in zip(triple, outside):
        v = next(iter(a))
        G[v].remove(i)
        G[v].add(j)
        del G[i]
assert len(G) == 4 and all(len(a) == 3 for a in G.values())

M = P.copy()
ring_bounds = []
new = 14
for v in [5, 3, 11]:
    E = [K(u for u in f if u != v) for f in boundary(M) if v in f]
    g = graph(E)
    assert all(len(a) == 2 for a in g.values())
    a = component(g, min(g))
    b = set(g) - a
    assert b and component(g, min(b)) == b
    for part in [a,b]:
        first = len(M) - 30
        M.extend(K((v,new,*e)) for e in E if set(e) <= part)
        ring_bounds.append((first, len(M) - 30, new))
        new += 1
assert len(M) == 55
B = boundary(M)
verify_2sphere(B)
X = M + [K((*f,new)) for f in B]
assert len(X) == len(set(X)) == 85
assert all(len(ids) == 2 for ids in incidences(X).values())
assert [len(faces(X, d)) for d in range(1,5)] == [21,106,170,85]
for v, in faces(X, 1):
    verify_2sphere(vertex_link(X, v))
G = dual(X)
assert len(component(G, 0)) == 85
outside = {i:{j for j in G[i] if j >= 30} for i in range(30,85)}
assert len(component(outside, 30)) == 55
assert all(len(G[i] & set(range(30))) == 3 for i in range(30))
assert len(faces(X, 3)) - boundary_matrix_rank(X, 2) - boundary_matrix_rank(X, 3) == 0
assert trivial_group(X) == 86
assert collapse_at_first_facet(X) == 190
print("85-tetrahedron sphere; 30-tetrahedron non-star with stacked cubic induced dual and connected complement")

# Recover the minimal vertex chart imposed by outside face gluings. A
# copy of v in a tetrahedron can identify with another copy only along
# a path across glued faces containing v.
O = X[30:]
old_o = O.copy()
new = max(x for t in X for x in t) + 1
out_dual = dual(O)
split_counts = []
for v in sorted({x for t in old_o for x in t}):
    holders = {i for i,t in enumerate(old_o) if v in t}
    h = {i: a & holders for i,a in out_dual.items() if i in holders}
    comps = []
    while holders:
        a = component(h, min(holders))
        holders -= a
        comps.append(a)
    if len(comps) > 1:
        split_counts.append((v, sorted(map(len, comps))))
    for a in comps[1:]:
        for i in a:
            O[i] = K(new if x == v else x for x in O[i])
        new += 1
assert split_counts == [(3,[4,8]), (5,[3,5]), (11,[4,5])]
assert dual(O) == out_dual
ob = boundary(O)
verify_2sphere(ob)
def count_triangles(H):
    return sum(j in H[i] and l in H[i] and l in H[j]
               for i,j,l in combinations(sorted(H),3))
od = {i:{j for j,g in enumerate(ob) if i != j and len(set(f) & set(g)) == 2}
      for i,f in enumerate(ob)}
assert len(ob) == 30 and all(len(a) == 3 for a in od.values())
assert (count_triangles(dual(P)), count_triangles(od)) == (7,3)
print("fixed exterior corner maps forbid replacement by a genuine stacked star (7 versus 3 boundary-dual triangles)")

# Starting at the 30 cone tetrahedra, all six surrounding rings can be
# recovered in reverse order from already-known free faces.
for s,e,u in reversed(ring_bounds):
    H = range(s,e)
    D = vertex_link(O[e:],u)
    mult = Counter(f for t in D for f in combinations(t,2))
    rim = {f for f,n in mult.items() if n == 1}
    assert len(rim) == e-s
    assert len(component(graph(rim), min(graph(rim)))) == len(rim)
    assert all(len(a) == 2 for a in graph(rim).values())
    verify_2sphere(D + [K((*f,100)) for f in rim])
    exposed = []
    for i in H:
        assert len(out_dual[i] & set(H)) == 2
        anchors = out_dual[i] & set(range(e,len(O)))
        assert len(anchors) == 1
        j, = anchors
        assert len(out_dual[j] & set(range(e,len(O)))) == 3
        f = set(O[i]) & set(O[j])
        assert len(f) == 3 and u in f
        exposed.append(K(f - {u}))
    assert len(exposed) == len(set(exposed)) and set(exposed) == rim
print("all six outside rings recover consecutively from the fixed central cone")
