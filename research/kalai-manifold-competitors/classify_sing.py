import os, sys, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from census_normal import load
from recon2 import run
from collections import Counter, defaultdict
lst = load(sys.argv[1], sys.argv[2])
rng = random.Random(int(sys.argv[3])); sample = rng.sample(lst, int(sys.argv[4]))
kinds = Counter(); nsph = 0
for k, (name, F) in enumerate(sample):
    sols = run(F, maxsol=20)
    non = [s for s in sols if not s['iso']]
    if non:
        nsph += 1
        for s in non:
            K = s['facets']; V = sorted({x for f in K for x in f}); comps = []
            for v in V:
                L = [tuple(sorted(set(f) - {v})) for f in K if v in f]
                adj = defaultdict(set)
                for t in L:
                    for a, b in itertools.combinations(t, 2): adj[a].add(b); adj[b].add(a)
                st = [next(iter(adj))]; seen = set(st)
                while st:
                    a = st.pop()
                    for b in adj[a]:
                        if b not in seen: seen.add(b); st.append(b)
                c = 1; rest = set(adj) - seen
                while rest:
                    c += 1; st = [rest.pop()]; seen2 = set(st)
                    while st:
                        a = st.pop()
                        for b in adj[a]:
                            if b not in seen2: seen2.add(b); st.append(b)
                    rest -= seen2
                comps.append(c)
            kinds[(s['nv'], tuple(sorted(Counter(comps).items())))] += 1
    if (k + 1) % 500 == 0:
        print('done', k + 1, 'spheres with competitors', nsph, 'kinds', dict(kinds), flush=True)
print('final', len(sample), 'spheres with competitors', nsph, 'kinds (nverts, {link components: count})', dict(kinds), flush=True)
