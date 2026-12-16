"""Independent replay of 585 accepted half-integral eleven-slot orbits."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from subprocess import run
from sys import argv

P={0,1,2}; U={(3,4),(5,6),(7,8),(9,10)}; V=set(range(11))
A=[p+tuple(v for pair,r in zip(q,flip) for v in pair[::1-2*r])
   for p in permutations(sorted(P)) for q in permutations(sorted(U))
   for flip in product(range(2),repeat=4)]
out=run([str(Path(argv[1]).resolve())],check=True,text=True,capture_output=True)
seen=set(); hist=Counter()
for s in out.stdout.splitlines():
    state,*parts=s.split()
    if state!='PASS' or len(parts)!=18:raise ValueError('result record')
    G=[tuple(map(int,w.split(','))) for w in parts[:15]]
    H=G[:11]
    if len(set(G))!=15 or set(G[11:])!=U or any(not 0<=i<j<=10 for i,j in G):
        raise ValueError('support')
    if any(sum(i in g for g in H)!=2 for i in V):raise ValueError('half degree')
    K=min(tuple(sorted((min(p[i],p[j]),max(p[i],p[j])) for i,j in H)) for p in A)
    if K in seen:raise ValueError('duplicate orbit')
    seen.add(K)
    adj={i:set() for i in V}
    for i,j in H:adj[i].add(j);adj[j].add(i)
    left=V.copy(); sizes=[]
    while left:
        R={left.pop()}
        for _ in range(11):R|={j for i in R for j in adj[i]}
        sizes.append(len(R));left-=R
    hist[tuple(sorted(sizes))]+=1
    for m in range(1,1024):
        w=sum((1 if j<11 else 2) for j,(a,b) in enumerate(G) if (m>>a^m>>b)&1)
        if w<(2 if 0<(m&7)<7 else 4):raise ValueError('cut')
    total=[0]*15
    for z,t in enumerate(parts[15:]):
        odd,add=map(int,t.split(','))
        if odd&add or not 0<=odd<1<<15 or not 0<=add<1<<11:raise ValueError('state bitmasks')
        q=[1 if odd>>i&1 else (2 if i>=11 or add>>i&1 else 0) for i in range(15)]
        R={0}
        for _ in range(11):
            for g,w in zip(G,q):
                if w and R.intersection(g):R.update(g)
        if R!=V:raise ValueError('connectedness')
        if any(sum(w for g,w in zip(G,q) if i in g)%2!=(i in P-{z}) for i in V):
            raise ValueError('parity')
        total=[a+b for a,b in zip(total,q)]
    if any(w>(2 if i<11 else 4) for i,w in enumerate(total)):raise ValueError('budget')
if hist!={(11,):308,(3,8):86,(4,7):81,(5,6):70,(3,3,5):17,(3,4,4):23}:
    raise ValueError('accepted orbit counts',hist)
print('PASS 585 distinct eleven-slot half-integral orbits')
