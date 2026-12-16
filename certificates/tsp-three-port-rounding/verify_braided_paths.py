"""Integer replay for all four braided-chain boundary variants."""
from collections import Counter
from itertools import combinations

BASES=[{"left":0,"right":0,"G":[[3,0],[0,5],[5,4],[4,7],[7,6],[6,1],[1,8],[8,2],[2,3],[3,4],[5,6],[7,8]],"W":[[1,1,1,1,0,0,1,0,1,2,2,1],[0,1,0,1,0,1,1,0,1,1,1,1],[1,0,1,0,2,1,0,2,0,1,1,2]],"T":[[0,1,0],[1,1,0],[1,0,2]],"transfer":[[0,1,0,1,0,1],[1,0,1,1,0,1],[1,1,1,0,2,2]]},{"left":0,"right":1,"G":[[3,0],[0,5],[5,4],[4,7],[7,1],[1,6],[6,8],[8,2],[2,3],[3,4],[5,6],[7,8]],"W":[[1,1,1,1,1,0,0,0,1,2,2,2],[1,0,1,0,1,1,0,1,0,1,1,1],[0,1,0,1,0,1,2,1,1,1,1,1]],"T":[[1,0,0,0],[1,1,0,1],[0,1,2,1]],"transfer":[[1,1,1,0,0,0,2],[1,0,1,1,0,1,1],[0,1,0,1,2,1,1]]},{"left":1,"right":0,"G":[[3,5],[5,0],[0,4],[4,7],[7,6],[6,1],[1,8],[8,2],[2,3],[3,4],[5,6],[7,8]],"W":[[1,1,1,1,0,0,1,0,1,2,2,1],[0,1,0,1,0,1,1,0,1,1,1,1],[1,0,1,0,2,1,0,2,0,1,1,2]],"T":[[0,1,0],[1,1,0],[1,0,2]],"transfer":[[0,1,0,1,0,1],[1,0,1,1,0,1],[1,1,1,0,2,2]]},{"left":1,"right":1,"G":[[3,5],[5,0],[0,4],[4,7],[7,1],[1,6],[6,8],[8,2],[2,3],[3,4],[5,6],[7,8]],"W":[[1,1,1,1,1,0,0,0,1,2,2,2],[1,0,1,0,1,1,0,1,0,1,1,1],[0,1,0,1,0,1,2,1,1,1,1,1]],"T":[[1,0,0,0],[1,1,0,1],[0,1,2,1]],"transfer":[[1,1,1,0,0,0,2],[1,0,1,1,0,1,1],[0,1,0,1,2,1,1]]}]
def edge(a,b):
    return min(a,b),max(a,b)

def graph(n,E,q):
    C=[{j} for j in range(n)]
    for (a,b),w in zip(E,q):
        if w:
            S=C[a]|C[b]
            for i in S:C[i]=S
    return C

def cycle_order(k,l,r):
    a=lambda i:3+2*i
    b=lambda i:4+2*i
    order=[a(0),a(1)]
    for i in range(2,k):order.extend([b(i-2),a(i)])
    order.extend([b(k-2),b(k-1)])
    order.insert(1+l,0)
    order.insert(len(order)-1-r,1)
    order.append(2)
    return order

def expected_support(order):
    return {edge(order[i-1],x) for i,x in enumerate(order)}

for F in BASES:
    l,r=F['left'],F['right']
    G={edge(*g):tuple(v) for g,v in zip(F['G'],zip(*F['W']))}
    for k in range(3,31):
        order=cycle_order(k,l,r)
        H=expected_support(order)
        units={edge(3+2*i,4+2*i) for i in range(k)}
        if H&units or set(G)!=H|units:raise ValueError('support relative to defining word')
        if any(sum(w for e,w in {g:(2 if g in units else 1)
                                for g in G}.items() if j in e)!=(2 if j<3 else 4)
               for j in range(2*k+3)):raise ValueError('LP half-unit degree')
        loc={x:i for i,x in enumerate(order)}
        for i in range(k):
            x,y=sorted((loc[3+2*i],loc[4+2*i]))
            if min(y-x,len(order)-(y-x))<=2:raise ValueError('peelable chord')
            for j in range(i+1,k):
                z,t=loc[3+2*j],loc[4+2*j]
                if ((x<z<y)!=(x<t<y))!=(j==i+1):raise ValueError('chord intersection')
        Z=[(x-3)//2 for x in order if x>=3]
        projected=Counter(edge(Z[i-1],a) for i,a in enumerate(Z))
        C1=list(range(k))
        C2=list(range(0,k,2))+list(reversed(range(1,k,2)))
        decomp=Counter(edge(C[i-1],a) for C in [C1,C2] for i,a in enumerate(C))
        if projected!=decomp:raise ValueError('two-cycle decomposition')
        for z in range(3):
            d=[sum(x[z] for e,x in G.items() if i in e) for i in range(2*k+3)]
            if any(d[i]%2!=(i<3 and i!=z) for i in range(2*k+3)):raise ValueError('parity')
            if len(graph(2*k+3,G,[x[z] for x in G.values()])[0])!=2*k+3:
                raise ValueError('connectivity')
        if any(sum(x)>(4 if e in units else 2) for e,x in G.items()):raise ValueError('loads')
        if any(sum(w%2 for w in G[e])<2 for e in units):raise ValueError('unit law')
        A,B,L=3+2*(k-1),4+2*(k-1),4+2*(k-2)
        X,Y=3+2*k,4+2*k
        if r==0:
            old=[(L,1),(1,B),(B,2)]
            new=[(L,X),(X,B),(B,1),(1,Y),(Y,2),(X,Y)]
        else:
            old=[(A,1),(1,L),(L,B),(B,2)]
            new=[(A,L),(L,X),(X,1),(1,B),(B,Y),(Y,2),(X,Y)]
        T=list(map(tuple,zip(*(G[edge(*g)] for g in old))))
        if T!=list(map(tuple,F['T'])):raise ValueError('tail invariant')
        for g in old:del G[edge(*g)]
        for g,v in zip(new,zip(*F['transfer'])):
            e=edge(*g)
            if e in G:raise ValueError('overlapping replacement edge')
            G[e]=tuple(v)
print('PASS all four braided path families, exact fixed-profile replay')

for F in BASES:
    if F['right']==0:
        O=[(0,3),(3,1),(1,2)]
        M=[(0,3),(3,1),(1,4),(4,5),(5,2),(3,5)]
        ext,nold,nnew=3,4,6
        mapping,added=[0,1,2,4],[3,5]
    else:
        O=[(0,4),(4,1),(1,2),(2,3)]
        M=[(0,1),(1,5),(5,4),(4,2),(2,6),(6,3),(5,6)]
        ext,nold,nnew=4,5,7
        mapping,added=[0,1,2,3,4],[5,6]
    for j,(o,m) in enumerate(zip(F['T'],F['transfer'])):
        C=graph(nold,O,o)
        D=graph(nnew,M,m)
        if any(not C[i].intersection(range(ext))<=D[i] for i in range(ext)):
            raise ValueError('fragment loses old connection')
        if any(not D[i].intersection(range(ext)) for i in range(ext,nnew)):
            raise ValueError('fragment leaves detached internal city')
        do=[sum(v for g,v in zip(O,o) if i in g) for i in range(nold)]
        dm=[sum(v for g,v in zip(M,m) if i in g) for i in range(nnew)]
        if any((do[i]-dm[j])%2 for i,j in enumerate(mapping)) or any(dm[j]%2 for j in added):
            raise ValueError('fragment parity')
print('PASS fixed-profile transfers preserve every old boundary connection')

# Strict-metric separation witness: decorate K4 with the left=right=0 base.
J=BASES[0]
E={}
for j in range(4):
    for k,(a,b) in enumerate(J['G']):E[edge(9*j+a,9*j+b)]=1 if k<9 else 2
p=[0]*4
for a,b in combinations(range(4),2):
    E[9*a+p[a],9*b+p[b]]=2
    p[a]+=1
    p[b]+=1
n=36
allv=(1<<n)-1
H=[g for g,w in E.items() if w==1]
U=[g for g,w in E.items() if w==2]
adj=[[] for _ in range(n)]
idx={g:i for i,g in enumerate(E)}
for (a,b),j in idx.items():
    adj[a].append((b,j))
    adj[b].append((a,j))
def deletions():
    yield from combinations(U,2)
    for e in U:
        for f,g in combinations(H,2):yield e,f,g
    yield from combinations(H,4)
cutset=set()
for K in deletions():
    D={idx[g] for g in K}
    Q=[0];R=1
    for i in Q:
        for j,g in adj[i]:
            if g not in D and not R>>j&1:R|=1<<j;Q.append(j)
    if R==allv:continue
    if sum(w for (a,b),w in E.items() if (R>>a^R>>b)&1)==4:
        cutset.add(allv^R)
orient=lambda s:allv^s if s&1 else s
want={orient(1<<i) for i in range(n)}|{orient((1<<a)|(1<<b)) for a,b in U}
if cutset!=want or len(want)!=54:raise ValueError('tight cut list')
Q={tuple(sorted((next(i for i,q in enumerate(U) if a in q),
                 next(i for i,q in enumerate(U) if b in q)))) for a,b in H}
if len(Q)!=36 or len(U)!=18 or any(a==b for a,b in Q):
    raise ValueError('contracted degree cut')
if any(sum(i in e for e in Q)!=4 for i in range(18)):
    raise ValueError('not simple four-regular')
print('PASS 36-city strict-metric witness has a JKW degree cut')
