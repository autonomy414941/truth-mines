import os, sys, itertools, subprocess, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import relabel, dual_graph, dreadnaut_canon
from recon2 import run, fvec, links_ok
A = "{1,2,6}, {1,2,4}, {1,3,7}, {1,5,7}, {1,5,6}, {4,6,7}, {4,5,7}, {2,4,5}, {2,3,5}, {3,5,6}, {2,3,7}, {2,6,7}, {1,3,8}, {3,4,8}, {1,8,a}, {1,4,a}, {4,8,a}, {3,4,9}, {3,6,9}, {4,9,b}, {6,9,b}, {4,6,b}"
B = "{1,2,6}, {1,2,4}, {1,3,7}, {2,3,7}, {2,6,7}, {3,5,6}, {2,3,5}, {2,4,5}, {4,5,7}, {4,6,7}, {1,5,7}, {1,5,6}, {1,3,8}, {3,4,8}, {1,8,a}, {1,4,a}, {4,8,a}, {3,4,9}, {4,6,9}, {3,9,b}, {6,9,b}, {3,6,b}"
def parse(s):
    m = {'a': 10, 'b': 11}
    return [tuple(sorted(int(x) if x.isdigit() else m[x] for x in t.split(','))) for t in re.findall(r'\{([^}]*)\}', s)]
def graph_canon(F):
    nb = dual_graph(F)
    m = len(F)
    s = [f"n={m} g"]
    for u in range(m):
        s.append(f"{u}: " + ' '.join(str(v) for v, _ in nb[u]) + ';')
    s[-1] = s[-1][:-1] + '.'
    s.append("c -a -m x z q")
    out = subprocess.run(['dreadnaut'], input='\n'.join(s) + '\n', capture_output=True, text=True).stdout
    grp = re.findall(r'grpsize=([0-9.e+]+)', out)
    return re.findall(r'\[(\S+ \S+ \S+)\]', out)[-1], grp[-1] if grp else '?'
def aut_complex(F):
    Fr, n = relabel(F)
    m = len(Fr); N = n + m
    adj = [[] for _ in range(N)]
    for k, f in enumerate(Fr):
        for v in f: adj[v].append(n + k)
    s = [f"n={N} g"] + [f"{v}: " + ' '.join(map(str, adj[v])) + ';' for v in range(N)]
    s[-1] = s[-1][:-1] + '.'
    s.append(f"f=[0:{n-1}|{n}:{N-1}]"); s.append("x q")
    out = subprocess.run(['dreadnaut'], input='\n'.join(s) + '\n', capture_output=True, text=True).stdout
    return re.findall(r'grpsize=([0-9.e+]+)', out)[-1]
def product(X, L, order=None):
    order = order or {}
    T = []
    for t in X:
        a, b, c = sorted(t, key=lambda v: order.get(v, v))
        for i in range(L):
            j = (i + 1) % L
            P = lambda v, k: v * 100 + k
            T += [(P(a,i),P(b,i),P(c,i),P(c,j)), (P(a,i),P(b,i),P(b,j),P(c,j)), (P(a,i),P(a,j),P(b,j),P(c,j))]
    return [tuple(sorted(t)) for t in T]
FA, FB = parse(A), parse(B)
print('2D: A', len(FA), 'B', len(FB), 'graph canon equal:', graph_canon(FA)[0] == graph_canon(FB)[0], 'complex canon equal:', dreadnaut_canon(*relabel(FA)) == dreadnaut_canon(*relabel(FB)))
print('2D aut: |Aut(G(A))|', graph_canon(FA)[1], '|Aut(A)|', aut_complex(FA))
sols = run(FA, manifold_only=True, maxsol=20)
print('2D SAT competitors of A:', [(s['fvec'], s['iso'], s['links_ok']) for s in sols])
for L in [3, 4]:
    PA, PB = product(FA, L), product(FB, L)
    print(f'L={L}: |PA|={len(PA)} manifold A {links_ok(relabel(PA)[0])} B {links_ok(relabel(PB)[0])}; dual graphs iso: {graph_canon(PA)[0]==graph_canon(PB)[0]}; |Aut G(PA)|={graph_canon(PA)[1]} |Aut PA|={aut_complex(PA)}', flush=True)
