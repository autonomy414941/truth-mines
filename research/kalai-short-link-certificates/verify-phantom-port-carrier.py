"""A planar cubic port carrier passing the local tests but having no apex."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

V = run_path(str(Path(__file__).with_name("verify-stacked-sphere-counterexample.py")))
K, boundary, dual, incidences = (V[k] for k in ("K", "boundary", "dual", "incidences"))
source = V["X"]
size = len(V["P"])


def subdivide(tet, apex):
    return [K((*f, apex)) for f in combinations(tet, 3)]


# Preserve the false stacked carrier and refine everything outside it.
next_v = 1 + max(v for t in source for v in t)
refined = source[:size] + [
    u for i, t in enumerate(source[size:]) for u in subdivide(t, next_v + i)
]
P = set(range(size))
H0 = dual(refined)
q = next(j for j in range(size, len(refined)) if H0[j] & P)
anchor, = H0[q] & P
interface = set(refined[q]) & set(refined[anchor])
missing = refined[q]
ball = refined[:q] + refined[q+1:]
assert boundary(ball) == sorted(combinations(missing, 3))

# The seven-window solid torus, stellarly subdivided to separate its ports.
base = [K((i+d) % 7 for d in range(4)) for i in range(7)]
torus = [u for i, t in enumerate(base) for u in subdivide(t, 7+i)]
tports = set(boundary(torus))
r = next(i for i, t in enumerate(torus) if (1, 2, 4) in combinations(t, 3))
recipient = torus[r]
port, = (f for f in combinations(recipient, 3) if f in tports)

# Replace this tetrahedron by the punctured sphere ball, with the
# false carrier's exposed face at the unchanged torus boundary.
m = dict(zip(sorted(interface), port))
m[next(v for v in missing if v not in interface)] = next(v for v in recipient if v not in port)
for v in sorted({v for t in ball for v in t} - set(m)):
    m[v] = 14 + sum(w >= 14 for w in m.values())
out = [K(m[v] for v in t) for t in ball] + torus[:r] + torus[r+1:]
assert len(out) == len(set(out)) == 276
assert set(boundary(out)) == tports
H = dual(out)
assert len(V["component"](H, 0)) == len(out)
assert not set.intersection(*(set(out[i]) for i in P))
assert all(len(H[i] & P) == 3 for i in P)
assert all(
    all(b in H[a] for a, b in combinations(H[j] & P, 2))
    for j in range(len(out)) if j not in P
)
exterior = {j: H[j] - P for j in range(len(out)) if j not in P}
assert len(V["component"](exterior, min(exterior))) == len(exterior)
assert [(i, t) for t in tports for i in incidences(out)[t] if i in P] == [(anchor, port)]

# Check every link independently of the ball replacement argument.
bdv = {v for t in tports for v in t}
apex = 1 + max(v for t in out for v in t)
for v in sorted({v for t in out for v in t}):
    L = V["vertex_link"](out, v)
    if v in bdv:
        counts = Counter(e for t in L for e in combinations(t, 2))
        r = [e for e, c in counts.items() if c == 1]
        assert r
        L += [K((*e, apex)) for e in r]
    V["verify_2sphere"](L)

tip, = set(out[anchor]) - set(port)
real = {i for i, t in enumerate(out) if tip in t}
assert anchor in real and P != real
print(f"276 tetrahedra; same anchor {port}, phantom carrier {len(P)}, actual carrier {len(real)}")
