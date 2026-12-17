from fractions import Fraction as Q
from itertools import combinations,product

def ck(p,m):
    if not p:raise ValueError(m)
k=6;n=4*k
A=[Q(1,2),Q(1,2),Q(1,2),Q(1,2),Q(3,4),Q(1)]
E=[(4*i+j,4*i+(j+1)%4) for i in range(k) for j in range(4)]
E.extend((4*i+2+j,4*((i+1)%k)+(j^(i!=k-1))) for i in range(k) for j in range(2))
port=(3,9); alt=(1,11)
x=[w for a in A for w in (a,Q(3,2)-a,a,Q(3,2)-a)]+[Q(1,2)]*(2*k)
def e(i,a,b):
    return 4*i+(3 if {a,b}=={0,3} else min(a,b))
modes=[[],[]]
for d,Dp in [(0,Q(1,3)),(2,Q(2,3))]:
    Dall=[(1,)+V for V in combinations(range(3,6),d)]
    for D in Dall:
        for phase in (0,1):
            for choices in product(product(range(2),repeat=2),repeat=d+1):
                w=Dp/Q(3)/len(Dall)
                T=[0]*len(E);r=phase;j=0
                for i in range(k):
                    l=r^(i!=0);bad=i in D;r=l^(not bad)
                    if not bad:
                        for f in range(4):T[4*i+f]=int(4*i+f!=e(i,l,2+r))
                    else:
                        m,h=choices[j];j+=1
                        u=1-l if m else 3-r;v=6-l-(2+r)-u
                        T[e(i,l,u)]=T[e(i,u,2+r)]=1
                        T[next(e(i,v,q) for q in (l,2+r) if e(i,v,q)%2==(0 if h else 1))]=2
                        z=max(Q(0),3*A[i]-2)
                        w*=Q(1,2)*(z if h else 1-z)
                    T[4*k+2*i+r]=1
                ck(r==phase,"phase")
                if w:
                    ck(T[port[0]]==T[port[1]]==phase,"synchronisation")
                    if phase:
                        for f in alt:T[f]+=2
                    modes[phase].append((w,T))
for b,u in product(range(12,24,2),(4,6)):
    T=[j%2 for j in range(4*k)]+[1]*(2*k);T[b]=T[u]=2
    modes[1].append((Q(1,36),T))
ck([sum(w for w,_ in L) for L in modes]==[Q(1,3),Q(2,3)],"mode masses")
core=[(0,1),(1,2),(2,0)]
F=[(n*r+u,n*r+v) for r in range(3) for u,v in E]
X=x*3
for r in range(3):
    for p in port:X[len(E)*r+p]=0
square=[]
for a,b in core:
    p=tuple(n*a+u for u in E[port[1]])
    q=tuple(n*b+u for u in E[port[0]])
    square.append([len(F)+j for j in range(4)])
    F.extend((u,v) for u in p for v in q);X.extend([Q(1,2)]*4)
N=3*n
preferred=[0,0,1]
for i,g in enumerate(square):
    for j,e0 in enumerate(g):X[e0]=int(j in ((0,3) if preferred[i]==0 else (1,2)))
def components(T,verify=False):
    P=list(range(N));d=[0]*N
    def f(v):
        while v!=P[v]:v=P[v]
        return v
    for (u,v),m in zip(F,T):
        if m:P[f(u)]=f(v);d[u]+=m;d[v]+=m
    if verify:ck(all(x>=2 and x%2==0 for x in d),"Eulerian")
    return [f(v) for v in range(N)]

def cut_minimum():
    W=[[0]*N for _ in range(N)]
    for (u,v),w in zip(F,X):
        b=4*w;ck(b==int(b),"integer scale")
        W[u][v]+=int(b);W[v][u]+=int(b)
    live=list(range(N));best=10**9
    while len(live)>1:
        S=set();value=[0]*N
        for r in live:
            v=max((i for i in live if i not in S),key=lambda i:value[i])
            S.add(v)
            if len(S)==len(live):
                best=min(best,value[v])
                for j in live:
                    if j not in (u,v): W[u][j]+=W[v][j];W[j][u]=W[u][j]
                live.remove(v);break
            for j in live:
                if j not in S:value[j]+=W[v][j]
            u=v
    return best
ck(cut_minimum()==8,"mincut")
load=[Q(0)]*len(F);counts=0
def add(T,w):
    global counts
    ck(len(set(components(T,True)))==1,"connected")
    for i,m in enumerate(T):load[i]+=w*m
    counts+=1

for w,t in modes[1]:
    T=t*3+[0]*(4*len(core))
    for a in range(3):
       for f in port:T[len(E)*a+f]=0
    P=components(T)
    ck(all(len(set(P[n*a:n*(a+1)]))==1 for a in range(3)),"each open module connected")
    for i,(a,b) in enumerate(core):
        j=preferred[i]
        q=square[i]
        for t in ((0,3) if j==0 else (1,2)):T[q[t]]=1
    add(T,w)
for w,t in modes[0]:
    T=t*3+[0]*(4*len(core))
    for j,h in product((0,3),repeat=2):
        Z=T.copy()
        Z[square[0][j]]=2;Z[square[1][h]]=2
        add(Z,w/4)
ck(all(y<=Q(4,3)*q for y,q in zip(load,X)),"edge caps")
print("PASS buffered fixed cyclic network",N,counts,cut_minimum())
