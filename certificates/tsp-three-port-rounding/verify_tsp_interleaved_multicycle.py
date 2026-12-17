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


    return state

def match(L):
    if not L:
        yield ()
        return
    a=L[0]
    for b in L[1:]:
        for S in match([i for i in L if i not in (a,b)]):
            yield ((a,b),*S)

def one(A,B,r):
    N,M=[{i:j for a,b in D for i,j in [(a,b),(b,a)]} for D in (A,B)]
    u=0;S=set()
    for _ in range(r):
        S.add(u);u=N[u];S.add(u);u=M[u]
    return len(S)==2*r and u==0


def comps(M,r):
    A=[set() for _ in range(r)]
    for a,b in M:
        A[a//2].add(b//2);A[b//2].add(a//2)
    mark={}
    for i in range(r):
        if i in mark:continue
        Q=[i];mark[i]=i
        for u in Q:
            for v in A[u]:
                if v not in mark:Q.append(v);mark[v]=i
    return mark

def classify(k,records):
    n=4*k;types={}
    for t,(a,b,O,omit) in enumerate(records):
        q=1 if n-1 in O else 2;mode=int(t%3==2)
        labels=[a] if t%3==0 else [b] if t%3==1 else [a,b]
        # Different actual omissions and seam choices have the same
        # topology iff the split components' boundary incidences match.
        def ends(v):
            i,p=divmod(v,2)
            return 2*i+p,2*(2*k-1-i)+(p^((mask>>i)&1))
        T={a:set() for a in (0,1)}
        for j in labels:
            for h,v in enumerate(ends(j)):T[h].add(v)
        if omit is None:
            key=(mode,q,None)
        else:
            key=(mode,q,tuple(sum(v<=omit for v in T[h]) for h in (0,1)))
        types.setdefault(key,(a,b,O,omit,t%3))
    return types

def run(k,mask,arms,types):
    r=len(arms);n=4*k
    arm={v:i for i,p in enumerate(arms) for v in p};comp=comps(arms,r)
    ix=sorted(set(comp.values()))
    if len(ix)>5:return 0
    def endpoints(label):
        i,b=divmod(label,2)
        return 2*i+b,2*(2*k-1-i)+(b^((mask>>i)&1))
    M=0
    for mode,q in ((0,1),(0,2),(1,1)):
      keys=[z for z in types if z[:2]==(mode,q)]
      for K in product(keys,repeat=len(ix)):
        if q==2 and sum(z[2] is not None for z in K)>1:continue
        D=dict(zip(ix,K))
        E=[[] for _ in range(r*n+r)];d=[0]*len(E)
        def add(i,j,m=1):
            E[i].append(j);E[j].append(i);d[i]+=m;d[j]+=m
        for i in range(r):
            a,b,O,omit,t=types[D[comp[i]]];base=i*n
            for j in range(n-1):
                if j!=omit:add(base+j,base+j+1,1 if j in O else 2)
            add(base+n-1,((i+1)%r)*n,q)
            labels=[a] if t==0 else [b] if t==1 else [a,b]
            for j in labels:
                for side,u in enumerate(endpoints(j)):
                    add(base+u,r*n+arm[2*i+side])
        V={0};Q=[0]
        for u in Q:
            for v in E[u]:
                if v not in V:V.add(v);Q.append(v)
        ck(len(V)==len(E) and all(z%2==0 for z in d),'multi-cycle crossing splice')
        M+=1
    return M
rng=Random(6562);N=Z=0
for r in range(2,6):
    A1=tuple((2*i+1,(2*i+2)%(2*r)) for i in range(r))
    for M in match(list(range(2*r))):
        if not one(M,A1,r):continue
        k=3+rng.randrange(3);mask=rng.randrange(1<<k)
        L=test(k,mask,tuple((i,2*k-1-i) for i in range(k)))
        Z+=run(k,mask,M,classify(k,L));N+=1
print('PASS multicycle interleaved articulation states',N,Z)
