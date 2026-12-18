import os, sys, itertools, subprocess, re, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import relabel, dual_graph
from recon2 import links_ok, fvec
def red(v, a, b, c, d, e, f):
    x, y, z = v
    k = z // f; x -= k * c; y -= k * e; z -= k * f
    k = y // d; x -= k * b; y -= k * d
    x %= a
    return (x, y, z)
def freud(a, b, c, d, e, f):
    E = [(1,0,0),(0,1,0),(0,0,1)]
    T = set()
    for x in range(a):
        for y in range(d):
            for z in range(f):
                for s in itertools.permutations(range(3)):
                    p = [(x, y, z)]
                    cur = (x, y, z)
                    for i in s:
                        cur = tuple(cur[j] + E[i][j] for j in range(3)); p.append(cur)
                    q = tuple(sorted(red(v, a, b, c, d, e, f) for v in p))
                    if len(set(q)) < 4:
                        return None
                    T.add(q)
    if len(T) != 6 * a * d * f:
        return None
    return sorted(T)
def aut_sizes(F):
    Fr, n = relabel(F)
    m = len(Fr)
    try:
        nb = dual_graph(Fr)
    except AssertionError:
        return None
    s = [f"n={m} g"] + [f"{u}: " + ' '.join(str(v) for v, _ in nb[u]) + ';' for u in range(m)]
    s[-1] = s[-1][:-1] + '.'; s.append("x q")
    o1 = subprocess.run(['dreadnaut'], input='\n'.join(s) + '\n', capture_output=True, text=True).stdout
    N = n + m
    adj = [[] for _ in range(N)]
    for k, ff in enumerate(Fr):
        for v in ff: adj[v].append(n + k)
    s = [f"n={N} g"] + [f"{v}: " + ' '.join(map(str, adj[v])) + ';' for v in range(N)]
    s[-1] = s[-1][:-1] + '.'; s.append(f"f=[0:{n-1}|{n}:{N-1}]"); s.append("x q")
    o2 = subprocess.run(['dreadnaut'], input='\n'.join(s) + '\n', capture_output=True, text=True).stdout
    g1 = float(re.findall(r'grpsize=([0-9.e+]+)', o1)[-1]); g2 = float(re.findall(r'grpsize=([0-9.e+]+)', o2)[-1])
    return g1, g2
if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    seen = 0
    for D in range(lo, hi + 1):
        for a in range(1, D + 1):
            if D % a: continue
            for d in range(1, D // a + 1):
                if (D // a) % d: continue
                f = D // a // d
                for b in range(a):
                    for c in range(a):
                        for e in range(d):
                            F = freud(a, b, c, d, e, f)
                            if F is None: continue
                            if not links_ok(relabel(F)[0]): continue
                            r = aut_sizes(F)
                            if r is None: continue
                            seen += 1
                            g1, g2 = r
                            if g1 > g2 + 0.5:
                                print('EXTRA', D, (a, b, c, d, e, f), 'AutG', g1, 'AutM', g2, flush=True)
        print('D', D, 'done, manifolds so far', seen, flush=True)
