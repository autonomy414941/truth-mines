"""Exact incremental clipping of the ternary-prism boundary simplex."""
from itertools import product
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import json
from subprocess import run
T=[(1 if sum(h[:3])%2 else 2,h) for h in product((0,1),repeat=6) if sum(h[:3])%2==sum(h[3:])%2]
V=[]
# Capacities are scaled using q=9p. Process lower disagreement
# bounds first, then compressed-unit and exterior capacities.
for i in range(3):V.append((tuple(-int(h[i]!=h[i+3]) for s,h in T),-2))
V.append((tuple(int(s==2) for s,h in T),3))
for i in range(6):V.append((tuple(h[i] for s,h in T),4))
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True) if x and y)
@lru_cache(maxsize=300000)
def edge(S,Fmask):
    I=[i for i in range(len(T)) if S>>i&1]
    n=len(I)
    if n<2 or Fmask.bit_count()+1<n-1:return False
    A=[[1]*n]+[[a[i] for i in I] for j,(a,b) in enumerate(V) if Fmask>>j&1]
    r=0
    for j in range(n):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        for k in range(r+1,len(A)):
            if not A[k][j]:continue
            x,y=A[k][j],A[r][j]
            A[k]=[y*b-x*a for a,b in zip(A[r],A[k],strict=True)]
        r+=1
    return r==n-1
Q={tuple(F(9)*int(i==j) for j in range(len(T))) for i in range(len(T))}
for j,(a,b) in enumerate(V):
    dest=Path(f'ternary-prism-vertices-{j:02}.json')
    if dest.exists():
        Q={tuple(map(F,x)) for x in json.loads(dest.read_text())}
        print('resume',j,len(Q),flush=True);continue
    Z=set();P=[];N=[]
    for x in Q:
        c=dot(x,a)-b
        if c<=0:Z.add(x)
        if c:
            S=sum(1<<i for i,w in enumerate(x) if w)
            B=sum(1<<i for i,(v,d) in enumerate(V[:j]) if dot(v,x)==d)
            (P if c>0 else N).append((x,c,S,B))
    pairs=0
    pre=f"{j}\n"+"".join(" ".join(map(str,a))+"\n" for a,b in V[:j])
    spec=pre+f"{len(P)} {len(N)}\n"+"".join(f"{S} {B}\n" for x,c,S,B in P+N)
    raw=run(['./ternary_clip_edges'],input=spec,check=True,text=True,capture_output=True).stdout
    for l in raw.splitlines():
        i,j0=map(int,l.split())
        x,p,S,B=P[i];y,n,T0,C=N[j0]
        H=S|T0;I=B&C
        if not edge(H,I):raise ValueError('modular adjacency mismatch')
        z=tuple((p*v-n*u)/(p-n) for u,v in zip(x,y,strict=True))
        Z.add(z);pairs+=1
    Q=Z
    if any(sum(x)!=9 or min(x)<0 or any(dot(x,v)>d for v,d in V[:j+1]) for x in Q):
        raise ValueError('bad intersection')
    temp=dest.with_suffix('.tmp')
    temp.write_text(json.dumps([[str(w) for w in x] for x in sorted(Q)],separators=(',',':')))
    temp.rename(dest)
    print('clip',j,'vertices',len(Q),'positive',len(P),'negative',len(N),'edges',pairs,flush=True)
