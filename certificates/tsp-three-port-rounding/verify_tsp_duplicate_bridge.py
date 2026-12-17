from collections import deque
from itertools import combinations,product

def ck(q,m):
    if not q:raise ValueError(m)

def flow_allocate(k,states):
    C=len(states)//3
    candidates=[j for j,(a,b,mode,O,eligible) in enumerate(states)
                if 4*k-1 not in O and eligible==[0]]
    ck(len(candidates)>=k-1,'unavailable forced-safe slots')
    closed=set(candidates[:k-1]);m=k;s=m+len(states);t=s+1
    G=[[] for _ in range(t+1)]
    def add(u,v,c):
        G[u].append([v,c,len(G[v]),c]);G[v].append([u,0,len(G[u])-1,0])
    for i in range(k):add(s,i,4*(2*k-1))
    for j,(a,b,mode,O,E) in enumerate(states,k):
        cap=0 if j-k in closed else (1 if mode<2 and 4*k-1 in O else 2)
        add(j,t,cap)
        if cap:
            for r in E:add(r,j,cap)
    flow=0
    while True:
        d=[-1]*len(G);d[s]=0;q=deque([s])
        while q:
            u=q.popleft()
            for v,c,_,_ in G[u]:
                if c and d[v]<0:d[v]=d[u]+1;q.append(v)
        if d[t]<0:break
        it=[0]*len(G)
        def send(u,f):
            if u==t:return f
            while it[u]<len(G[u]):
                arc=G[u][it[u]];v,c,h,_=arc
                if c and d[v]==d[u]+1:
                    x=send(v,min(f,c))
                    if x:
                        arc[1]-=x;G[v][h][1]+=x;return x
                it[u]+=1
            return 0
        while True:
            g=send(s,1<<30)
            if not g:break
            flow+=g
    ck(flow==4*C,'Hall allocation')
    U=[[] for _ in states]
    for r in range(k):
        for v,c,_,n in G[r]:
            if k<=v<s:U[v-k]+=[r]*(n-c)
    return U


def check(k):
    n=4*k;e=n-1;V=set(range(n));states=[]
    def ends(i):
        r,d=divmod(i,2)
        return 2*r+d,2*(2*k-1-r)+1-d
    def arc(a,b):
        return {(a+i)%n for i in range((b-a)%n)}
    for a,b in combinations(range(2*k),2):
        u,v=ends(a);x,y=ends(b);D=arc(v,u);E=arc(x,y)
        ck(not D&E,'no overlap')
        for mode,O in enumerate((V-D,V-E,D|E)):
            eligible=[j for j in range(k) if 2*j not in O]
            ck(all((2*j not in O)==(2*(2*k-1-j) not in O) for j in range(k)),
               'rank marks not in same region')
            states.append((a,b,mode,O,eligible))
    allocations=flow_allocate(k,states)
    used=[[0]*n for _ in range(2)]
    unsafe=0
    for (a,b,mode,O,_),R in zip(states,allocations):
        q=1 if e in O else 2
        if mode<2 and q==1:ck(len(R)<=1,'one must be safe')
        if q==2 and R:unsafe+=1
        bits=[a] if mode==0 else [b] if mode==1 else [a,b]
        for swap,side in product(range(2),repeat=2):
            omit=[None,None]
            for i,r in enumerate(R):omit[i^swap]=2*(r if side==0 else 2*k-1-r)
            for i in range(2):
                for j in V:
                    if omit[i]!=j:used[i][j]+=1 if j in O else 2
            # Factor A has endpoints 2n and 2n+1, and a connected
            # arm through 2n+2 unless its virtual gap was unsafe.
            # B and C are exterior-arm hubs; artificial factors
            # B0+C0, C1+B1 have opposite strand labels.
            for unsafe_A in [None]+([0,1] if q==2 and not R else []):
                G=[set() for _ in range(2*n+5)];d=[0]*len(G)
                def add(u,v,m=1):
                    G[u].add(v);G[v].add(u);d[u]+=m;d[v]+=m
                for i in (0,1):
                    for j in range(n-1):
                        if j!=omit[i]:add(i*n+j,i*n+j+1,1 if j in O else 2)
                    for label in bits:
                        for side0,u in enumerate(ends(label)):
                            add(i*n+u,2*n+3+(i^side0))
                for u in (0,1):
                    if u!=unsafe_A:add(2*n+u,2*n+2,q)
                add(2*n+1,0,q);add(n-1,n,q);add(2*n-1,2*n,q)
                Q=[0];W={0}
                for u in Q:
                    for v in G[u]-W:W.add(v);Q.append(v)
                ck(len(W)==len(G) and all(j%2==0 for j in d),'splice topology')
    C=len(states)//3
    ck(unsafe<=C-(3*k-2),'doubled risk')
    for use in used:
        ck(all(v<=4*(4*C-(2*(2*k-1) if j%2==0 else 0))
               for j,v in enumerate(use)),'coordinate cap')

for k in range(5,11):check(k)
print('PASS duplicate bridge AABCCB by aggregate Hall allocation k=5 through 10')
