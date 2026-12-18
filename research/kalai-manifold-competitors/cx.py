"""Simplicial complex utilities: parsing Lutz-format facet lists, dual graphs,
canonical forms via dreadnaut, and basic manifold checks."""
import re, subprocess, itertools
from collections import defaultdict


def parse_lutz(path):
    txt = open(path, encoding='latin-1').read()
    # keep only non-comment part
    lines = [l for l in txt.splitlines() if not l.startswith('#')]
    body = '\n'.join(lines)
    out = []
    for m in re.finditer(r'(\w+)\s*:?=\s*\[(.*?)\]\s*\]', body, re.S):
        name = m.group(1)
        inner = m.group(2) + ']'
        facets = [tuple(sorted(int(x) for x in f.split(','))) for f in re.findall(r'\[([^\[\]]*)\]', inner)]
        out.append((name, facets))
    return out


def relabel(facets):
    verts = sorted({v for f in facets for v in f})
    idx = {v: i for i, v in enumerate(verts)}
    return [tuple(sorted(idx[v] for v in f)) for f in facets], len(verts)


def dual_graph(facets):
    """Return nb[u][i] = facet across the ridge opposite to facets[u][i]."""
    ridge = defaultdict(list)
    for u, f in enumerate(facets):
        for i in range(len(f)):
            r = f[:i] + f[i + 1:]
            ridge[r].append((u, i))
    nb = [[None] * len(f) for f in facets]
    for r, lst in ridge.items():
        assert len(lst) == 2, ("not a pseudomanifold", r, lst)
        (u, i), (v, j) = lst
        nb[u][i] = (v, j)
        nb[v][j] = (u, i)
    return nb


def dreadnaut_canon(facets, nverts):
    """Canonical form of vertex-facet incidence graph (vertices first)."""
    m = len(facets)
    n = nverts + m
    adj = [[] for _ in range(n)]
    for k, f in enumerate(facets):
        for v in f:
            adj[v].append(nverts + k)
    s = [f"n={n} g"]
    for v in range(n):
        s.append(f"{v}: " + ' '.join(map(str, adj[v])) + ';')
    s[-1] = s[-1][:-1] + '.'
    s.append(f"f=[0:{nverts-1}|{nverts}:{n-1}]")
    s.append("c -a -m x z q")
    inp = '\n'.join(s) + '\n'
    out = subprocess.run(['dreadnaut'], input=inp, capture_output=True, text=True).stdout
    h = re.findall(r'\[(\S+ \S+ \S+)\]', out)
    assert h, out
    return h[-1]


def fvector(facets):
    fv = [set() for _ in range(4)]
    for f in facets:
        for k in range(1, 5):
            for c in itertools.combinations(f, k):
                fv[k - 1].add(c)
    return tuple(len(x) for x in fv)


def vertex_links_are_spheres(facets):
    """Each vertex link is a connected closed surface with Euler char 2."""
    link = defaultdict(list)
    for f in facets:
        for i, v in enumerate(f):
            link[v].append(f[:i] + f[i + 1:])
    for v, tris in link.items():
        V = {x for t in tris for x in t}
        E = {e for t in tris for e in itertools.combinations(t, 2)}
        if len(V) - len(E) + len(tris) != 2:
            return False
        # each edge in exactly two triangles
        cnt = defaultdict(int)
        for t in tris:
            for e in itertools.combinations(t, 2):
                cnt[e] += 1
        if any(c != 2 for c in cnt.values()):
            return False
        # connectivity
        par = {x: x for x in V}
        def fd(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for t in tris:
            a, b, c = t
            par[fd(a)] = fd(b); par[fd(b)] = fd(c)
        if len({fd(x) for x in V}) != 1:
            return False
    return True
