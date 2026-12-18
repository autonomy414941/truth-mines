import sys
from cegar import prim, cross
S8=[(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
K=[-16,-9,9,12,16]
S=[(k*x,k*y,k) for k in K for (x,y) in S8]
assert len(set(S))==40
dirs=set(prim(tuple(b-a for a,b in zip(p,q))) for p in S for q in S if p<q)
cnt={}
for d in dirs:
    n=len(set(cross(p,d) for p in S)); cnt.setdefault(n,[]).append(d)
print('num dirs',len(dirs)); print(sorted((n,len(v)) for n,v in cnt.items())[:10])
print('odd:',[n for n in cnt if n%2])
m=min(cnt); print('min n',m, cnt[m][:5])
