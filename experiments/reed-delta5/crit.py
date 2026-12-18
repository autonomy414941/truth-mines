import random, sys, time
from col import schrijver, colorable
from collections import Counter
def degs(nv,E):
    d=[0]*nv
    for a,b in E: d[a]+=1; d[b]+=1
    return d
def greedy(nv,E,seed):
    rng=random.Random(seed)
    E=list(E); essential=set()
    while True:
        d=degs(nv,E)
        cand=[e for e in E if e not in essential]
        if not cand: break
        # priority: max of endpoint degrees, then sum, random tiebreak
        cand.sort(key=lambda e:(-max(d[e[0]],d[e[1]]),-(d[e[0]]+d[e[1]]),rng.random()))
        e=cand[0]
        E2=[f for f in E if f!=e]
        if not colorable(nv,E2,4): E=E2
        else: essential.add(e)
    return E
n,k=int(sys.argv[1]),int(sys.argv[2]); seeds=int(sys.argv[3])
nv,E0=schrijver(n,k)
best=None
for s in range(seeds):
    t=time.time(); E=greedy(nv,E0,s); d=degs(nv,E)
    print('seed',s,'edges',len(E),'maxdeg',max(d),'degdist',sorted(Counter(d).items()),'%.1fs'%(time.time()-t),flush=True)
