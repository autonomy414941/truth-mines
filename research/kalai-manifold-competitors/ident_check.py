import os, sys, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz, relabel, dual_graph
def sinks_sources(nodes, nb, pos):
    S = set(nodes); snk = src = 0
    for u in nodes:
        ins = outs = 0
        for v, _ in nb[u]:
            if v in S:
                if pos[v] > pos[u]: ins += 1     # orient later -> earlier: edge v->u if v later
                else: outs += 1
        if outs == 0: snk += 1
        if ins == 0: src += 1
    return snk, src
rng = random.Random(1)
lst = parse_lutz(sys.argv[1])
bad = 0
for name, F in rng.sample(lst, 200):
    F, n = relabel(F); nb = dual_graph(F); m = len(F)
    for _ in range(5):
        order = list(range(m)); rng.shuffle(order); pos = {u: i for i, u in enumerate(order)}
        A = B = C = 0
        for x in range(n):
            st = [u for u in range(m) if x in F[u]]
            a, b = sinks_sources(st, nb, pos); A += a - 1; B += b - 1
        E = {e for f in F for e in itertools.combinations(f, 2)}
        for e in E:
            cyc = [u for u in range(m) if set(e) <= set(F[u])]
            c, _ = sinks_sources(cyc, nb, pos); C += c - 1
        gs, gr = sinks_sources(list(range(m)), nb, pos)
        if A + B != 2 * C or C - A != gr - gs: bad += 1; print('FAIL', name, A, B, C, gs, gr)
print('checked, failures', bad)
