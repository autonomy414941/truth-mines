#!/usr/bin/env python3
"""For R-systems, test the 'closer-target shortest path' strategy:
 a = merge point closer to m in D, P ranges over shortest D-paths m -> a,
 transport b backward along P; success if never at e at a c-step (incl. start).
Report how often every shortest path is blocked, and T there.
Also test the relaxed strategy over all D-walks P from m to t in {x,y} with
 the other target transported backward, cost = 2 + len(P) + d(m,h) (or 1+len(P)
 if the companion is spawned inside P), restricted to len(P) <= r-2 or using any
 len with the bound 2r-1."""
import itertools, random, sys
from collections import deque

def analyze(r, gens, x, y, m, e, gam):
    # D-distances from m
    def nbrs(s):
        out = [(g[s], ('g', i)) for i, g in enumerate(gens)]
        if s not in (x, y):
            out.append((gam[s], ('c', None)))
        return out
    d = {m: 0}; dq = deque([m])
    while dq:
        s = dq.popleft()
        for t, _ in nbrs(s):
            if t not in d:
                d[t] = d[s] + 1; dq.append(t)
    if len(d) < r:
        return None
    # T via BFS on hole sets
    start = frozenset(); seen = {start: 0}; dq = deque([start]); T = None
    while dq:
        H = dq.popleft()
        if x in H and y in H:
            T = seen[H]; break
        nxt = [frozenset(g[s] for s in H) for g in gens]
        nxt.append(frozenset([m] + [gam[s] for s in H if s not in (x, y)]))
        for N in nxt:
            if N not in seen:
                seen[N] = seen[H] + 1; dq.append(N)
    if T is None:
        return None
    inv = {gam[s]: s for s in gam}
    best = None
    for a, b in ((x, y), (y, x)):
        cst = target_cost(a, b, d, nbrs, inv, gens, m, e)
        if cst is not None:
            best = cst if best is None else min(best, cst)
    return T, best, d[x], d[y]

def target_cost(a, b, d, nbrs, inv, gens, m, e):
    # enumerate shortest paths m -> a as letter sequences
    paths = []
    def rec(s, seq):
        if s == a:
            paths.append(list(seq)); return
        for t, lab in nbrs(s):
            if d.get(t) == d[s] + 1 and d[t] <= d[a]:
                seq.append(lab); rec(t, seq); seq.pop()
    rec(m, [])
    best = None
    for seq in paths:
        pos = b; ok = True; spawned_inside = False
        for lab in reversed(seq):
            if lab[0] == 'g':
                g = gens[lab[1]]; pos = g.index(pos)
            else:
                if pos == m:
                    spawned_inside = True; break
                if pos == e:
                    ok = False; break
                pos = inv[pos]
        if spawned_inside:
            cost = 1 + len(seq)
        elif ok and pos != e and pos != m:
            h = inv[pos]; cost = 2 + d[h] + len(seq)
        else:
            continue
        best = cost if best is None else min(best, cost)
    return best

def main():
    rng = random.Random(7)
    for r, k, samples in [(4, 1, None), (4, 2, None), (5, 1, None), (5, 2, 200000), (6, 2, 200000), (7, 2, 100000)]:
        perms = list(itertools.permutations(range(r)))
        stats = dict(valid=0, unblocked=0, allblocked=0, allblocked_maxT=-1, viol=0)
        def configs():
            if samples is None:
                for gs in itertools.product(perms, repeat=k):
                    for x, y in itertools.combinations(range(r), 2):
                        for m in range(r):
                            for e in range(r):
                                if e == m: continue
                                dom = [s for s in range(r) if s not in (x, y)]
                                cod = [s for s in range(r) if s not in (m, e)]
                                for img in itertools.permutations(cod):
                                    yield gs, x, y, m, e, dict(zip(dom, img))
            else:
                for _ in range(samples):
                    gs = tuple(rng.choice(perms) for _ in range(k))
                    x, y = rng.sample(range(r), 2); m, e = rng.sample(range(r), 2)
                    dom = [s for s in range(r) if s not in (x, y)]
                    cod = [s for s in range(r) if s not in (m, e)]; rng.shuffle(cod)
                    yield gs, x, y, m, e, dict(zip(dom, cod))
        for gs, x, y, m, e, gam in configs():
            res = analyze(r, gs, x, y, m, e, gam)
            if res is None: continue
            T, best, da, db = res
            stats['valid'] += 1
            if best is not None:
                stats['unblocked'] += 1
                assert T <= best <= 2 * r - 1, (gs, x, y, m, e, gam, T, best)
            else:
                stats['allblocked'] += 1
                stats['allblocked_maxT'] = max(stats['allblocked_maxT'], T)
            if T > 2 * r - 1: stats['viol'] += 1
        print(r, k, 'sampled' if samples else 'exhaustive', stats, flush=True)

main()
