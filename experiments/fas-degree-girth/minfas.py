import os
import itertools, sys
def minfas(n, arcs):
    # DP over subsets: order vertices; place v last among S; backward arcs = arcs from v to S\{v}
    out = [0]*n
    for u,v in arcs: out[u] |= 1<<v
    INF=10**9
    f=[INF]*(1<<n); f[0]=0
    for S in range(1,1<<n):
        best=INF; T=S
        while T:
            b=T&-T; v=b.bit_length()-1; T^=b
            c=f[S^b]+bin(out[v]&(S^b)).count('1')
            if c<best: best=c
        f[S]=best
    return f[(1<<n)-1]
def girth(n, arcs):
    from collections import deque
    adj=[[] for _ in range(n)]
    for u,v in arcs: adj[u].append(v)
    g=10**9
    for s in range(n):
        d={s:0}; q=deque([s])
        while q:
            x=q.popleft()
            for y in adj[x]:
                if y==s: g=min(g,d[x]+1)
                elif y not in d: d[y]=d[x]+1; q.append(y)
    return g
def k44():
    # 0,1,2,3 ; A=4, v3=5, v2=6, v1=7
    v={1:7,2:6,3:5}; A=4
    arcs=[(0,A)]+[(A,i) for i in (1,2,3)]+[(v[i],0) for i in (1,2,3)]+[(v[i],i) for i in (1,2,3)]+[(i,v[j]) for i in (1,2,3) for j in (1,2,3) if i!=j]
    return 8,arcs
def split(n,arcs):
    new=[(2*u,2*u+1) for u in range(n)]
    for (u,v) in arcs:
        if (u,v)==(4,3): new.append((8,6))
        elif (u,v)==(5,0): new.append((11,1))
        else: new.append((2*u+1,2*v))
    return 2*n,new
if __name__=="__main__":
    n,a=k44(); print("K44", n, len(a), "girth", girth(n,a), "minfas", minfas(n,a))
    from collections import Counter
    n2,a2=split(n,a)
    deg=Counter()
    for u,v in a2: deg[u]+=1; deg[v]+=1
    print("split", n2, len(a2), "maxdeg", max(deg.values()), "girth", girth(n2,a2), "minfas", minfas(n2,a2))
