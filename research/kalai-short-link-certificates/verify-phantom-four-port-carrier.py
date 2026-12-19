"""A fixed four-port cap can have a phantom colored cubic carrier."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

cal = run_path(str(Path(__file__).with_name("verify-stacked-sphere-counterexample.py")))
K, dual, faces, inc, boundary = (cal[k] for k in ("K", "dual", "faces", "incidences", "boundary"))
X = list(cal["X"])
P = set(cal["P"])
new = 1 + max(v for t in X for v in t)
F = next(f for f, ii in inc(X).items() if sum(X[i] in P for i in ii) == 1)
a, = set(next(t for t in P if set(F) <= set(t))) - set(F)
b, = set(next(t for t in X if t not in P and set(F) <= set(t))) - set(F)


def split_interface(face):
    global new
    w = new
    new += 1
    old = [t for t in X if set(face) <= set(t)]
    assert len(old) == 2
    for t in old:
        outer, = set(t) - set(face)
        q = [K((*e, w, outer)) for e in combinations(face, 2)]
        X.remove(t)
        X.extend(q)
        if t in P:
            P.remove(t)
            P.update(q)
    return w


u, v, z = F
w = split_interface(F)
x = split_interface((u, v, w))
center = K((u, w, x))
for leaf in [(u, w, z), (v, w, x), (u, v, x)]:
    split_interface(leaf)

central_tet = K((*center, a))
leaves = sorted(t for t in P if len(set(t) & set(central_tet)) == 3)
patch = [center] + [K(y for y in t if y != a) for t in leaves]
assert len(patch) == 4 and len(set.union(*map(set, patch))) == 6
excision = [K((*t, b)) for t in patch]
assert all(t in X and t not in P for t in excision)
ball = sorted(P)
for t in X:
    if t in P or t in excision:
        continue
    ball.extend(K((*f, new)) for f in combinations(t, 3))
    new += 1
BS = boundary(excision)
BV = {v for f in BS for v in f}
assert boundary(ball) == BS
for d in [2, 3, 4]:
    assert {f for f in faces(ball, d) if set(f) <= BV} == faces(BS, d)

# Construct an independent solid-torus collar carrying the fixed
# four-face boundary patch. The patch prism is coned as a single ball.
base = [K((i+d) % 7 for d in range(4)) for i in range(7)]
ports = set(boundary(base))
central_port = (1, 2, 4)
port_patch = [central_port] + sorted(f for f in ports if len(set(f) & set(central_port)) == 2)
assert len(port_patch) == 4
collar = [K(v+7 for v in t) for t in base]


def side(edge):
    u, v = K(edge)
    return [K((u, v, v+7)), K((u, u+7, v+7))]


def prism_boundary(tris):
    c = Counter(e for t in tris for e in combinations(t, 2))
    return list(tris) + [K(v+7 for v in t) for t in tris] + [
        q for e, count in c.items() if count == 1 for q in side(e)
    ]


tip = 14
for i, tri in enumerate(sorted(ports - set(port_patch)), 15):
    collar.extend(K((*f, i)) for f in prism_boundary([tri]))
collar.extend(K((*f, tip)) for f in prism_boundary(port_patch) if f not in port_patch)

renaming = dict(zip(center, central_port))
renaming[b] = tip
for t in patch[1:]:
    e = {renaming[v] for v in t if v in center}
    target, = [f for f in port_patch[1:] if e <= set(f)]
    u, = set(t) - set(center)
    v, = set(target) - e
    renaming[u] = v
assert set(renaming) == BV
assert {K(renaming[v] for v in f) for f in BS} == {
    K((*f, tip)) for f, c in Counter(
        e for t in port_patch for e in combinations(t, 2)
    ).items() if c == 1
} | set(port_patch)
for i, v in enumerate(sorted({v for t in ball for v in t} - BV), 25):
    renaming[v] = i
out = [K(renaming[v] for v in t) for t in ball] + collar
assert len(out) == len(set(out))
assert set(boundary(out)) == ports
G = dual(out)
S = set(range(len(P)))
assert all(len(G[i] & S) == 3 for i in S)
assert not set.intersection(*(set(out[i]) for i in S))
assert all(all(y in G[x] for x, y in combinations(G[j] & S, 2)) for j in G if j not in S)
anchors = [(i, p) for p in ports for i in inc(out)[p] if i in S]
assert {p for _, p in anchors} == set(port_patch)
real_apex, = set.intersection(*(set(out[i]) - set(p) for i, p in anchors))
real = {i for i, t in enumerate(out) if real_apex in t}
assert real != S

for v in sorted({v for t in out for v in t}):
    L = cal["vertex_link"](out, v)
    if v < 7:
        d = Counter(e for t in L for e in combinations(t, 2))
        L += [K((*e, 10000)) for e, c in d.items() if c == 1]
    cal["verify_2sphere"](L)

print(f"{len(out)} tetrahedra; fixed four-port cap; phantom carrier {len(S)}, actual carrier {len(real)}")
