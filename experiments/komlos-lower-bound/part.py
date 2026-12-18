import random, math, sys
# subcube: tuple of length t with entries 0 (free), 1 (+), -1 (-)
def UB(P, t):
    tot = 0.0
    for j in range(t):
        s = 0.0
        for c in P:
            if c[j] != 0:
                k = sum(1 for v in c if v != 0); s += 4.0**(-k)
        tot += math.sqrt(s)
    return tot
def neighbors_split(P, t, rng):
    i = rng.randrange(len(P)); c = P[i]
    free = [j for j in range(t) if c[j] == 0]
    if not free: return None
    j = rng.choice(free)
    a = list(c); b = list(c); a[j] = 1; b[j] = -1
    return P[:i] + P[i+1:] + [tuple(a), tuple(b)]
def neighbors_merge(P, t, rng, tries=30):
    for _ in range(tries):
        i = rng.randrange(len(P)); c = P[i]
        fixed = [j for j in range(t) if c[j] != 0]
        if not fixed: return None
        j = rng.choice(fixed)
        d = list(c); d[j] = -d[j]; d = tuple(d)
        if d in P:
            e = list(c); e[j] = 0; e = tuple(e)
            Q = [x for x in P if x != c and x != d] + [e]
            return Q
    return None
def anneal(t, Rmax, iters, seed):
    rng = random.Random(seed)
    import itertools
    P = [tuple(x) for x in itertools.product([1,-1],repeat=t)] if seed%2==0 else [tuple([0]*t)]
    cur = UB(P, t); best = cur; bestP = P
    T0 = 0.02
    for it in range(iters):
        T = T0*(1-it/iters)+1e-4
        if rng.random() < 0.5 and len(P) < Rmax:
            Q = neighbors_split(P, t, rng)
        else:
            Q = neighbors_merge(P, t, rng)
        if Q is None: continue
        v = UB(Q, t)
        if v >= cur or rng.random() < math.exp((v-cur)/T):
            P, cur = Q, v
            if v > best: best, bestP = v, Q
    return best, bestP
if __name__ == "__main__":
    t = int(sys.argv[1]); Rmax = int(sys.argv[2]); iters = int(sys.argv[3]); seeds = int(sys.argv[4])
    bb = 0
    for s in range(seeds):
        b, P = anneal(t, Rmax, iters, s)
        if b > bb: bb, BP = b, P
    # is it a tree? check some variable fixed in all subcubes recursively
    def is_tree(P, t, used=frozenset()):
        if len(P) == 1: return True
        for j in range(t):
            if j not in used and all(c[j] != 0 for c in P):
                L = [c for c in P if c[j]==1]; R=[c for c in P if c[j]==-1]
                return is_tree(L,t,used|{j}) and is_tree(R,t,used|{j})
        return False
    print(f"t={t} Rmax={Rmax} bestUB={bb:.5f} R={len(BP)} tree={is_tree(BP,t)}", flush=True)
