"""Compare exact weighted path formula to independent Held--Karp DP."""
from itertools import combinations
from random import Random


def check(ok, message):
    if not ok:
        raise ValueError(message)


def evaluate(graph, paths):
    n=1+max(v for e in graph for v in e[:2])
    D=[[0 if i==j else 10**6 for j in range(n)] for i in range(n)]
    for a,b,c in graph:
        D[a][b]=D[b][a]=c
    for k in range(n):
        for i in range(n):
            for j in range(n):
                D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    DP=[[10**6]*n for _ in range(1<<(n-1))]
    DP[0][0]=0
    for s,row in enumerate(DP):
        for i,w in enumerate(row):
            if w==10**6:continue
            for j in range(1,n):
                bit=1<<(j-1)
                if not s&bit:
                    new=DP[s|bit]
                    new[j]=min(new[j],w+D[i][j])
    tour=min(w+D[i][0] for i,w in enumerate(DP[-1]))
    base=sum(2*(C-w) for _,_,C,w in paths)
    optimum=10**6
    for mask in range(1<<len(paths)):
        P=list(range(4))
        parity=[0]*4
        ans=base
        def root(a):
            while P[a]!=a:a=P[a]
            return a
        for i,(a,b,C,w) in enumerate(paths):
            if mask>>i&1:
                parity[a]^=1
                parity[b]^=1
                P[root(a)]=root(b)
                ans+=2*w-C
        if any(parity):continue
        for a,b,_,w in sorted(paths,key=lambda e:e[3]):
            if root(a)!=root(b):
                P[root(a)]=root(b)
                ans+=2*w
        optimum=min(optimum,ans)
    check(tour==optimum,'path formula != metric Hamilton DP')


rng=Random(5841)
for case in range(36):
    n=4
    graph=[]
    paths=[]
    for a,b in combinations(range(4),2):
        k=1+rng.randrange(3 if case<5 else 2)
        P=[a]+list(range(n,n+k-1))+[b]
        n+=k-1
        W=[rng.randrange(1,13) for _ in range(k)]
        graph.extend((u,v,w) for (u,v),w in zip(zip(P,P[1:]),W,strict=True))
        paths.append((a,b,sum(W),max(W)))
    evaluate(graph,paths)
print('PASS exact subdivision path formula vs Hamilton DP (36 cases)')
