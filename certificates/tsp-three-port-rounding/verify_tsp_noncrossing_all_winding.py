from itertools import combinations,product
from collections import deque
from random import Random


def ck(q,m):
    if not q:raise ValueError(m)


def test(k,mask,M):
    # Count unnormalized multiplicities across three states of
    # every unordered label pair. Each state has equal mass.
    n=4*k;C=set(range(n));state=[];slots=[]
    def ends(t):
        i,b=divmod(t,2)
        l,r=M[i]
        return 2*l+b,2*r+(b^((mask>>i)&1))
    def arc(a,b):
        return {(a+d)%n for d in range((b-a)%n)}
    credit=[0]*(2*k)
    for a,b in combinations(range(2*k),2):
        u,v=ends(a);x,y=ends(b)
        D0=[arc(v,u),arc(u,v)];E0=[arc(x,y),arc(y,x)]
        option=next(((D,E) for D,E in product(D0,E0) if not D&E),None)
        omit=[None,None,None]
        crossing=option is None
        if crossing:
            ck(a//2==b//2,'distinct chords cross')
            D,E=D0[0],E0[0]
            ck(len(D&E)==len(C-(D|E))==1,'crossing shape')
            overlap=next(iter(D&E));other=next(iter(C-(D|E)))
            ck(overlap%2==other%2==0,'crossing touches compulsory')
            omit=[overlap,overlap,other]
            credit[overlap//2]+=1;credit[other//2]+=1
        else:D,E=option
        O=(C-D,C-E,D^E)
        for Z,g in zip(O,omit):
            state.append([a,b,Z,g])
            if not crossing:
                slots.append((len(state)-1,[e//2 for e in C-Z if e%2==0]))
    # Integer max flow from marked edges to eligible scenario/mode slots.
    m=2*k;s=m+len(slots);t=s+1;G=[[] for _ in range(t+1)]
    def add(u,v,c):
        G[u].append([v,c,len(G[v])]);G[v].append([u,0,len(G[u])-1])
    for i in range(m):add(s,i,2*k-1-credit[i])
    for j,(_,A) in enumerate(slots,m):
        add(j,t,1)
        for i in A:add(i,j,1)
    full=0
    while True:
        d=[-1]*len(G);d[s]=0;q=deque([s])
        while q:
            u=q.popleft()
            for v,c,_ in G[u]:
                if c and d[v]<0:d[v]=d[u]+1;q.append(v)
        if d[t]<0:break
        idx=[0]*len(G)
        def send(u,f):
            if u==t:return f
            while idx[u]<len(G[u]):
                arc=G[u][idx[u]];v,c,h=arc
                if c and d[v]==d[u]+1:
                    z=send(v,min(f,c))
                    if z:
                        arc[1]-=z;G[v][h][1]+=z;return z
                idx[u]+=1
            return 0
        while True:
            a=send(s,1<<20)
            if not a:break
            full+=a
    ck(full==m*(2*k-1)-sum(credit),'Hall allocation')
    for i in range(m):
        for v,c,_ in G[i]:
            if m<=v<s and c==0:
                j,_=slots[v-m]
                ck(state[j][3] is None,'duplicate omission')
                state[j][3]=2*i
    u=[0]*n
    for j,(a,b,O,g) in enumerate(state):
        ck(g is None or (g in C-O and g%2==0),'illegal omission')
        if j%3==0:T=set(ends(a))
        elif j%3==1:T=set(ends(b))
        else:T=set(ends(a))^set(ends(b))
        ck({i for i in C if (i in O)!=((i-1)%n in O)}==T,'parity')
        for i in C:
            u[i]+=0 if i==g else 1 if i in O else 2
    count=len(state)//3
    ck(all(z<=4*count-(2*(2*k-1) if i%2==0 else 0) for i,z in enumerate(u)),
       'coordinate cap')


def matchings(V):
    if not V:
        yield ()
        return
    for i in range(1,len(V),2):
        for A,B in product(matchings(V[1:i]),matchings(V[i+1:])):
            yield ((V[0],V[i]),*A,*B)

size=0
for k in range(3,7):
    for M in matchings(tuple(range(2*k))):
        for m in range(1<<k):
            test(k,m,M);size+=1
rng=Random(713)
for k in [7,8,12,16,24]:
    for _ in range(5):
        M=list(matchings(tuple(range(2*k)))) if k<9 else None
        # For large k sample a noncrossing pairing recursively.
        def random_M(V):
            if not V:return ()
            i=rng.randrange(1,len(V),2)
            return ((V[0],V[i]),*random_M(V[1:i]),*random_M(V[i+1:]))
        test(k,rng.randrange(1<<k),rng.choice(M) if M else random_M(list(range(2*k))))
        size+=1
print('PASS noncrossing analytic continuation by Hall allocation',size)
