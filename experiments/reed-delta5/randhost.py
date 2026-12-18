import random, sys, time
import cegar
from col import colorable
from isub import rand_tf
cegar.QCOL=4
seed=int(sys.argv[1]); nmin,nmax=int(sys.argv[2]),int(sys.argv[3]); cap=int(sys.argv[4]) if len(sys.argv)>4 else 99
rng=random.Random(seed)
stats={}
t0=time.time()
while time.time()-t0<float(sys.argv[5]) if len(sys.argv)>5 else 600:
    n=rng.randint(nmin,nmax)
    adj=rand_tf(n,cap,rng)
    E=sorted((a,b) for a in range(n) for b in adj[a] if a<b)
    if colorable(n,E,4):
        stats[n]=stats.get(n,[0,0]); stats[n][0]+=1
        if sum(v[0] for v in stats.values())%200==0: print("stats",sorted(stats.items()),flush=True)
        continue
    stats[n]=stats.get(n,[0,0]); stats[n][1]+=1
    md=max(len(s) for s in adj)
    best=None
    for D in range(5,md+1):
        F=cegar.run(n,E,D)
        if F is not None: best=D; break
    print('HOST n',n,'edges',len(E),'maxdeg',md,'min-maxdeg 5-chrom subgraph',best,flush=True)
    if best is not None and best<=6:
        with open('lowdeg_%d_%d.txt'%(seed,n),'w') as f: f.write('\n'.join('%d %d'%e for e in F))
print('stats (n: [4col, not4col])',sorted(stats.items()))
