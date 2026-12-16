"""Independent exact replay of every accepted thirteen- or fifteen-slot witness."""
from collections import Counter
from functools import lru_cache
from itertools import accumulate, permutations, product
from pathlib import Path
from subprocess import run
from sys import argv

N=int(argv[2])
if N not in (13,15):raise ValueError("slot count")
P={0,1,2};U={(a,a+1) for a in range(3,N,2)}
W=set(range(N))

@lru_cache(maxsize=None)
def autom(K):
    off=list(accumulate(K,initial=0))
    offsets=[(s,r) for s in range(max(K)) for r in (-1,1)]
    out=[]
    for pp in permutations(range(len(K))):
        if any(K[i]!=K[j] for i,j in enumerate(pp)):continue
        for T in product(*[offsets[:2*k] for k in K]):
            out.append(tuple(off[pp[i]]+(s+r*j)%k
                             for i,((s,r),k) in enumerate(zip(T,K))
                             for j in range(k)))
    return out

def cycle_type(H):
    adj={i:set() for i in W}
    for a,b in H:adj[a].add(b);adj[b].add(a)
    if any(len(T)!=2 for T in adj.values()):raise ValueError('not two-factor')
    cycles=[];R=W.copy()
    while R:
        a=min(R);R.remove(a)
        seq=[a];b=min(adj[a])
        while b!=a:
            R.remove(b);seq.append(b);c=next(i for i in adj[b] if i!=a);a,b=b,c
            if b==seq[0]:break
        cycles.append(seq)
    cycles.sort(key=lambda a:(len(a),a))
    K=tuple(map(len,cycles))
    if N==15:return K,None
    order=sum(cycles,[])
    loc={a:i for i,a in enumerate(order)}
    return K,min(tuple(sorted((min(t[loc[a]],t[loc[b]]),max(t[loc[a]],t[loc[b]]))
                              for a,b in U)) for t in autom(K))

lines=(Path(argv[3]).read_text() if len(argv)==4 else
       run([str(Path(argv[1]).resolve())],check=True,text=True,capture_output=True).stdout)
seen=set(); hist=Counter()
Ulist=sorted(U)
pair_unions=[
    sum(1<<a for i,p in enumerate(Ulist) if m>>i&1 for a in p)
    for m in range(1,1<<len(Ulist))]
for line in lines.splitlines():
    flag,*tokens=line.split()
    if flag!='PASS' or len(tokens)!=N+len(U)+3:raise ValueError('record')
    G=[tuple(map(int,q.split(','))) for q in tokens[:-3]]
    if (len(set(G))!=len(G) or set(G[N:])!=U or
        any(not 0<=i<j<N for i,j in G)):
        raise ValueError('support')
    H=G[:N]
    K,key=cycle_type(H)
    if key is not None:
        if (K,key) in seen:raise ValueError('duplicate orbit')
        seen.add((K,key))
    hist[K]+=1
    edge_bits=[(1<<i)|(1<<j) for i,j in G]
    for Q in pair_unions:
        if sum((b&Q).bit_count()==1 for b in edge_bits[:N])<4:
            raise ValueError('pair-block cut')
    total=[0]*len(G)
    for z,p in enumerate(tokens[-3:]):
        O,B=map(int,p.split(','))
        if O&B or not 0<=O<1<<len(G) or not 0<=B<1<<N:raise ValueError('state masks')
        q=[1 if O>>i&1 else (2 if i>=N or B>>i&1 else 0) for i in range(len(G))]
        R=1; reached=[b for b,v in zip(edge_bits,q) if v]
        old=0
        while old!=R:
            old=R
            for b in reached:
                if R&b:R|=b
        if R!=(1<<N)-1:raise ValueError('connectivity')
        p=0
        for b,v in zip(edge_bits,q):
            if v%2:p^=b
        if p!=7^(1<<z):raise ValueError('odd set')
        total=[a+b for a,b in zip(total,q)]
    if any(v>(2 if i<N else 4) for i,v in enumerate(total)):raise ValueError('budget')
target={(3,3,3,4):27,(3,3,7):136,(3,4,6):274,(3,5,5):111,(3,10):905,
        (4,4,5):137,(4,9):833,(5,8):673,(6,7):657,(13,):3812}
if N==15:
    target={(3,3,3,3,3):8,(3,3,3,6):191,(3,3,4,5):506,(3,3,9):1576,
            (3,4,4,4):226,(3,4,8):2940,(3,5,7):2276,(3,6,6):1232,
            (3,12):12481,(4,4,7):1400,(4,5,6):2317,(4,11):11216,
            (5,5,5):339,(5,10):8812,(6,9):8368,(7,8):7954,(15,):57034}
if hist!=target:raise ValueError('counts',hist)
print(f'PASS {sum(hist.values())} half-integral witnesses for {N} slots')
