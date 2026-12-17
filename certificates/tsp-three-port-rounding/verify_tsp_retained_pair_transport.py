from itertools import combinations,product
from collections import deque
from random import Random


def ck(q,m):
    if not q:raise ValueError(m)


def test(k,mask,M,virtual,forbidden):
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
        if (a,b) in forbidden:continue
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
    def unsafe(j,e):
        if e is None:return False
        a,b,Z,g=state[j]
        if virtual in Z:return False
        T={i for i in C if (i in Z)!=((i-1)%n in Z)}
        A={(virtual+d)%n for d in range(1,(e-virtual)%n+1)}
        return not (A&T) or not (T-A)
    preset=sum(unsafe(j,g) for j,(_,_,_,g) in enumerate(state))
    m=2*k;s=m+len(slots);t=s+1;G=[[] for _ in range(t+1)]
    def add(u,v,c,z=0):
        G[u].append([v,c,len(G[v]),z]);G[v].append([u,0,len(G[u])-1,-z])
    for i in range(m):add(s,i,2*k-2-credit[i])
    for j,(idx,A) in enumerate(slots,m):
        add(j,t,1)
        for i in A:add(i,j,1,int(unsafe(idx,2*i)))
    flow=cost=0
    while True:
        d=[10**6]*len(G);p=[None]*len(G);queued={s}
        d[s]=0;q=deque([s])
        while q:
            u=q.popleft();queued.discard(u)
            for i,(v,c,h,z) in enumerate(G[u]):
                if c and d[v]>d[u]+z:
                    d[v]=d[u]+z;p[v]=(u,i)
                    if v not in queued:queued.add(v);q.append(v)
        if p[t] is None:break
        u=t
        while u!=s:
            a,i=p[u];_,c,h,z=G[a][i]
            G[a][i][1]-=1;G[u][h][1]+=1;u=a
        flow+=1;cost+=d[t]
    ck(flow==m*(2*k-2)-sum(credit),'Hall allocation')
    for i in range(m):
        for v,c,_,_ in G[i]:
            if m<=v<s and c==0:
                j,_=slots[v-m]
                ck(state[j][3] is None,'duplicate omission')
                state[j][3]=2*i
    C0=len(state)//3
    ck(sum(unsafe(j,g) for j,(_,_,_,g) in enumerate(state))==cost+preset,'total cost')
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
    ck(all(z<=4*count-(2*(2*k-2) if i%2==0 else 0) for i,z in enumerate(u)),
       'coordinate cap')


    ck(C0==2*k*(k-1), "incorrect retained pair count")
    return cost+preset,C0

def matchings(V):
    if not V:
        yield ()
        return
    for i in range(1,len(V),2):
        for A,B in product(matchings(V[1:i]),matchings(V[i+1:])):
            yield ((V[0],V[i]),*A,*B)




def all_matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *tail = vertices
    for b in tail:
        for m in all_matchings([j for j in tail if j != b]):
            yield ((a, b), *m)


for k, expected in ((3, 300), (4, 7350)):
    count = 0
    for M, forbidden, mask in product(
        matchings(list(range(2*k))),
        all_matchings(list(range(2*k))),
        (0, *(1 << i for i in range(k))),
    ):
        test(k,mask,M,2*k-1,set(forbidden))
        count += 1
    ck(count==expected, "transition family size")
    grouped=tuple((i,2*k-1-i) for i in range(k))
    damage,_=test(k,0,grouped,2*k-1,{(2*i,2*i+1) for i in range(k)})
    ck(damage==0,"grouped zero-fragment law")
    print(f"PASS winding {k}: {count} exact retained-pair flows, plus zero-fragment grouped law")
