import random, subprocess, sys
from cegar import CNF
def has_I(nv,adj,cap=3):
    c=CNF(); c.n=nv; x=lambda v:v+1
    for v in range(nv):
        for w in adj[v]:
            if w>v: c.add([-x(v),-x(w)])
    for v in range(nv):
        need=len(adj[v])-cap
        if need<=0: continue
        # x_v or at least `need` of neighbors in I  <=> x_v or atmost(deg-need) of neighbors NOT in I
        sub=CNF(); sub.n=c.n
        sub.atmost([-x(w) for w in adj[v]], len(adj[v])-need)
        c.n=sub.n
        for cl in sub.cl: c.add(cl+[x(v)])
    return c.solve() is not None
def rand_tf(n,maxd,rng,tries=20000):
    # random triangle-free graph process with max degree cap
    adj=[set() for _ in range(n)]
    pairs=[(a,b) for a in range(n) for b in range(a+1,n)]
    rng.shuffle(pairs)
    for a,b in pairs:
        if len(adj[a])<maxd and len(adj[b])<maxd and not (adj[a]&adj[b]):
            adj[a].add(b); adj[b].add(a)
    return adj
if __name__=='__main__':
    rng=random.Random(1)
    bad=0; tot=0
    for n in list(range(10,41))*20:
        adj=rand_tf(n,5,rng)
        tot+=1
        if not has_I(n,[list(s) for s in adj]):
            bad+=1
            if bad<=3: print('no I: n',n,'degs',sorted(len(s) for s in adj),flush=True)
    print('tested',tot,'bad',bad)
