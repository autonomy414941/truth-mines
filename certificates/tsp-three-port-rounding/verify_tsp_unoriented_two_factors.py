from fractions import Fraction as F
from itertools import product

def ck(q,m):
    if not q:raise ValueError(m)

h=[[F(a,10) for a in [4,4,1,1,0]],[F(a,10) for a in [2,4,0,1,1,2]]]
n=[len(z) for z in h]
m=[[z[(i-1)%len(z)]+a for i,a in enumerate(z)] for z in h]
E=[(g,i) for g in range(2) for i in range(n[g])]
V=sum(n)
G={e:(sum(n[:g])+i,sum(n[:g])+(i+1)%n[g]) for e in E for g,i in [e]}
X={(g,i):1-h[g][i] for g,i in E}
for i,j in product(range(n[0]),range(n[1])):
    w=m[0][i]*m[1][j]/2
    if w:
        e=(2,i,j);G[e]=(i,n[0]+j);X[e]=w
ck(all(sum(X[e] for e,(u,v) in G.items() if ((S>>u)^(S>>v))&1)>=2
       for S in range(1,1<<(V-1))), 'HK cuts')
states=[]
for g in range(2):
    k=1-g
    for i,h0 in enumerate(h[g]):
        if not h0:continue
        a,b=i,(i+1)%n[g]
        for u,v in product(range(n[k]),repeat=2):
            e1=(2,a,u) if not g else (2,u,a)
            e2=(2,b,v) if not g else (2,v,b)
            if e1 not in X or e2 not in X:continue
            w=h0*X[e1]*X[e2]/(2*m[g][a]*m[g][b])
            C=set(range(n[k]))
            A=set()
            while u!=v:
                A.add(u);u=(u+1)%n[k]
            for D in [A,C-A]:
                H=sum((h[k][j] for j in D),F(0)); t=(2-H)/3
                omit={j:max(F(0),(5*h[k][j]-H)/6) for j in D}
                ck(sum(omit.values())<=t, 'omission capacity')
                omit[None]=t-sum(omit.values())
                for j,d in omit.items():
                    if d:
                        U=[(g,z) for z in range(n[g]) if z!=i]+[e1,e2]+[(k,z) for z in C-D]
                        U.extend((k,z) for z in D-{j} for _ in range(2))
                        states.append((w*d,U))
use={e:F(0) for e in X}
for w,U in states:
    deg=[0]*V;adj=[set() for _ in deg]
    for e in U:
        a,b=G[e];deg[a]+=1;deg[b]+=1;adj[a].add(b);adj[b].add(a);use[e]+=w
    Q=[0]; seen={0}
    for a in Q:
        for b in adj[a]-seen:
            Q.append(b);seen.add(b)
    ck(len(seen)==V and all(d%2==0 for d in deg),'Euler check')
ck(sum(w for w,_ in states)==1,'law mass')
ck(all(w<=F(4,3)*X[e] and (len(e)==2 or w==X[e]) for e,w in use.items()),'usage cap')
print('PASS unoriented unequal 5/6 factors with nonmatching endpoints',len(states))
