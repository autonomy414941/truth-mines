from itertools import product
from collections import Counter


def ck(q,m):
    if not q:raise ValueError(m)


def verify(J,states):
    # Abstract each full ring as an Eulerian core with distinct
    # port occurrences. A doubled unsafe port adds a pendant
    # fragment, a doubled safe port is redundant, and a singly
    # used port is an ordinary Euler edge of the core.
    R=1+max(r for S in J for r in S)
    E=Counter();N=0;port={}
    def put(a,b,m):
        e=tuple(sorted((a,b)));E[e]+=m
        ck(E[e]>=0,'negative multiplicity')
    for r in range(R):
        L=[i for i,S in enumerate(J) if r in S];core=[]
        for i in L:
            a,b=N,N+1;N+=2;core.extend((a,b))
            q,unsafe=states[i]
            if q==1:
                port[i,r]=(a,b);put(a,b,1)
            elif unsafe!=r:
                port[i,r]=(a,b);put(a,b,3)  # real core edge plus 2 virtual
            else:
                port[i,r]=(a,N);put(a,b,1);put(a,N,2);N+=1
        for j in range(1,len(core),2):
            put(core[j],core[(j+1)%len(core)],1)
    for i,S in sorted(enumerate(J),key=lambda z:-states[z[0]][0]):
        q,_=states[i]
        for a in S:
            u,v=port[i,a];put(u,v,-q)
        for a,b in zip(S,S[1:]+S[:1]):
            put(port[i,a][1],port[i,b][0],q)
    deg=[0]*N;A=[set() for _ in deg]
    for (a,b),c in E.items():
        if c:
            deg[a]+=c;deg[b]+=c;A[a].add(b);A[b].add(a)
    Q=[0];V={0}
    for a in Q:
        for b in A[a]-V:V.add(b);Q.append(b)
    ck(len(V)==N and all(z%2==0 for z in deg),'splice not connected Eulerian')


n=0
for J in [
    [[0,1]],
    [[0,1,2,3]],
    [[0,1],[1,2],[2,3],[3,4],[4,5]],
    [[0,1],[0,2],[0,3],[0,4],[0,5]],
    [[0,1,2],[2,3,4],[0,5],[5,6,7]],
    [[0,1,2,3],[2,4],[2,5,6],[3,7]],
]:
    S=[[(1,None),(2,None)]+[(2,r) for r in Q] for Q in J]
    for T in product(*S):
        verify(J,T);n+=1
print('PASS cactus splice topology all abstract schedules',n)
