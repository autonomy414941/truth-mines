import sys, json, itertools, random
sys.path.insert(0, "/tmp/fas")
from cegar2 import cegar2
from cegar import undirected_cycles, get_graph
import networkx as nx

def build(spec, seed=0):
    if spec.startswith("triring") and len(spec) > 7 and spec[7].isdigit():
        k = int(spec[7:]); edges = []; 
        def V(i, j): return 4 * i + j  # 0=a,1=b,2=c,3=d ; K4 minus a-b
        for i in range(k):
            for (x, y) in [(0,2),(0,3),(1,2),(1,3),(2,3)]:
                edges.append((V(i,x), V(i,y)))
            edges.append((V(i,0), V((i+1) % k,0))); edges.append((V(i,1), V((i+1) % k,1)))
        return 4 * k, edges
    if spec.startswith("subdiv:"):
        n, edges = build(spec[7:], seed)
        ne = []; nxt = n
        for (u, v) in edges:
            ne.append((u, nxt)); ne.append((nxt, v)); nxt += 1
        return nxt, ne
    if spec.startswith("hex"):
        m, nn = [int(x) for x in spec[3:].split("x")]
        G = nx.generators.lattice.hexagonal_lattice_graph(m, nn, periodic=True)
        nodes = sorted(G.nodes(), key=str); mp = {x: i for i, x in enumerate(nodes)}
        return len(nodes), [(mp[u], mp[v]) for u, v in G.edges()]
    if spec.startswith("trirand"):
        # random cubic with many triangles: sample 200 keep max
        n = int(spec[7:]); best = None; rng = random.Random(seed)
        for t in range(300):
            G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
            if not nx.is_connected(G): continue
            tri = sum(nx.triangles(G).values()) // 3
            if best is None or tri > best[0]: best = (tri, G)
        print("trirand triangles", best[0], flush=True)
        return n, list(best[1].edges())
    if spec.startswith("rand5reg"):
        n = int(spec[8:]); rng = random.Random(seed)
        G = nx.random_regular_graph(5, n, seed=rng.randrange(10**9))
        while not nx.is_connected(G):
            G = nx.random_regular_graph(5, n, seed=rng.randrange(10**9))
        return n, list(G.edges())
    if spec == "K55":
        return 10, [(i, 5 + j) for i in range(5) for j in range(5)]
    if spec.startswith("circ5_"):
        n = int(spec[6:]); edges = set()
        for i in range(n):
            for d in (1, 2, n // 2):
                j = (i + d) % n; edges.add((min(i, j), max(i, j)))
        return n, sorted(edges)
    if spec.startswith("apollonian"):
        # stacked triangulation: start K4, insert vertex into random face
        n_target = int(spec[10:]); rng = random.Random(seed)
        edges = set()
        for i in range(4):
            for j in range(i + 1, 4): edges.add((i, j))
        faces = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
        nxt = 4
        while nxt < n_target:
            fi = rng.randrange(len(faces)); (x,y,z) = faces.pop(fi)
            v = nxt; nxt += 1
            for w in (x,y,z): edges.add((min(v,w), max(v,w)))
            faces += [(x,y,v),(y,z,v),(x,z,v)]
        return nxt, sorted(edges)
    if spec == "icosa2":
        # icosahedron subdivided once: 42 vertices
        import itertools as _it
        # icosahedron vertices via networkx
        G = nx.generators.small.icosahedral_graph()
        nodes = sorted(G.nodes()); mp = {x:i for i,x in enumerate(nodes)}
        e0 = [(mp[u], mp[v]) for u,v in G.edges()]
        # faces: triangles of icosahedron
        tris = []
        adjset = {i:set() for i in range(12)}
        for (u,v) in e0: adjset[u].add(v); adjset[v].add(u)
        for a,b,c in _it.combinations(range(12),3):
            if b in adjset[a] and c in adjset[a] and c in adjset[b]: tris.append((a,b,c))
        mid = {}; edges = set(); nxt = 12
        def M(u,v):
            nonlocal nxt
            k = (min(u,v), max(u,v))
            if k not in mid: mid[k] = nxt; nxt += 1
            return mid[k]
        for (u,v) in e0:
            m = M(u,v); edges.add((min(u,m),max(u,m))); edges.add((min(v,m),max(v,m)))
        for (a,b,c) in tris:
            for (u,v) in [(a,b),(b,c),(a,c)]:
                pass
            ms = [M(a,b), M(b,c), M(a,c)]
            for (u,v) in [(ms[0],ms[1]),(ms[1],ms[2]),(ms[0],ms[2])]:
                edges.add((min(u,v),max(u,v)))
        return nxt, sorted(edges)
    if spec.startswith("triringX"):
        k = int(spec[8:]); edges = []
        def V(i, j): return 4 * i + j
        for i in range(k):
            for (x, y) in [(0,2),(0,3),(1,2),(1,3),(2,3)]:
                edges.append((V(i,x), V(i,y)))
            edges.append((V(i,0), V((i+1) % k,1))); edges.append((V(i,1), V((i+1) % k,0)))
        return 4 * k, edges
    if spec == "cayS4":
        import itertools as _it
        perms = list(_it.permutations(range(4))); idx = {p:i for i,p in enumerate(perms)}
        def compose(p, q): return tuple(p[q[i]] for i in range(4))
        s = (1,0,2,3); g = (1,2,3,0)
        edges = set()
        for p in perms:
            for gen in (s, g):
                q = compose(p, gen)
                u, v = idx[p], idx[q]; edges.add((min(u,v), max(u,v)))
        return 24, sorted(edges)
    return get_graph(spec, seed)

if __name__ == "__main__":
    spec = sys.argv[1]; maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else 500
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    n, edges = build(spec, seed)
    cand = [c for c in undirected_cycles(n, edges, maxlen) if len(c[0]) >= 6]
    tot = 2 * len(cand)
    print(f"{spec} n={n} a={len(edges)} candcycles<={maxlen} {len(cand)} (x2 dirs={tot})", flush=True)
    for frac in [0.5, 0.35, 0.25, 0.18, 0.12, 0.0]:
        mc = int(tot * frac)
        res = cegar2(n, edges, maxlen=maxlen, mincycles=mc, tag=f"{spec}_s{seed}_f{frac}", time_budget=budget)
        if res == "UNSAT0":
            print(f"mincyc {mc} infeasible, lowering", flush=True); continue
        if isinstance(res, dict):
            fn = f"/tmp/fas/FOUND_{spec}_{seed}.json"; open(fn, "w").write(json.dumps(res)); print("SAVED", fn)
        break
