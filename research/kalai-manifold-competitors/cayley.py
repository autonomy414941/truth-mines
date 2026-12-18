import os, sys, random, time, subprocess, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from graph_recon import complexes, simple4
def mul(p, q): return tuple(p[i] for i in q)          # (p*q)(i) = p(q(i))
def inv(p):
    r = [0] * len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def group(gens, cap):
    e = tuple(range(len(gens[0]))); els = {e: 0}; L = [e]; i = 0
    while i < len(L):
        g = L[i]; i += 1
        for s in gens:
            h = mul(g, s)
            if h not in els:
                els[h] = len(L); L.append(h)
                if len(L) > cap: return None
    return L, els
def cayley(gens, cap):
    r = group(gens, cap)
    if r is None: return None
    L, els = r
    return [[els[mul(g, s)] for s in gens] for g in L]
def gcanon(adj):
    m = len(adj)
    s = [f"n={m} g"] + [f"{u}: " + ' '.join(map(str, adj[u])) + ';' for u in range(m)]
    s[-1] = s[-1][:-1] + '.'
    s.append("c -a -m x z q")
    out = subprocess.run(['dreadnaut'], input='\n'.join(s) + '\n', capture_output=True, text=True).stdout
    return re.findall(r'\[(\S+ \S+ \S+)\]', out)[-1]
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); cap = int(sys.argv[2]); tries = int(sys.argv[3])
    seen = set(); t0 = time.time()
    for _ in range(tries):
        n = rng.randint(4, 8)
        kind = rng.choice(['aabb', 'aast', 'stuv'])
        def rp(): p = list(range(n)); rng.shuffle(p); return tuple(p)
        def rinv():
            p = list(range(n)); idx = list(range(n)); rng.shuffle(idx)
            for j in range(0, rng.randint(1, n // 2) * 2, 2):
                a, b = idx[j], idx[j + 1]; p[a], p[b] = b, a
            return tuple(p)
        if kind == 'aabb':
            a, b = rp(), rp(); gens = [a, inv(a), b, inv(b)]
        elif kind == 'aast':
            a = rp(); gens = [a, inv(a), rinv(), rinv()]
        else:
            gens = [rinv(), rinv(), rinv(), rinv()]
        if len(set(gens)) < 4 or tuple(range(n)) in gens: continue
        adj = cayley(gens, cap)
        if adj is None or len(adj) < 5 or not simple4(adj): continue
        h = gcanon(adj)
        if h in seen: continue
        seen.add(h)
        tt = time.time()
        cl, ns, st = complexes(adj, maxsol=500, time_limit=120)
        if not cl:
            print('none', kind, len(adj), st, f'{time.time()-tt:.1f}s', flush=True); continue
        summ = [(c['fvec'], c['links_ok'], c['count']) for c in cl.values()]
        flag = 'PAIR' if len(cl) > 1 else ('EXTRA-AUT' if ns > 1 else 'unique')
        print(flag, kind, len(adj), 'classes', len(cl), 'labelings', ns, st, summ, f'{time.time()-tt:.1f}s', flush=True)
    print('done', len(seen), f'{time.time()-t0:.0f}s', flush=True)
