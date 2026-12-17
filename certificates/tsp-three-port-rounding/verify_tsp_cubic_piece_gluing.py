"""Integer check of cubic three-sums and repeated-colour four-sums."""
from itertools import combinations, product


def ck(p, msg):
    if not p:
        raise ValueError(msg)


def components(n, E):
    p=list(range(n))
    def f(a):
        while p[a]!=a:
            p[a]=p[p[a]]
            a=p[a]
        return a
    for u,v,*_ in E:
        p[f(u)]=f(v)
    return [f(i) for i in range(n)]


def mk():
    E=[]
    for i in range(8):
        E.extend(((i,(i+1)%8),(i,8+i),(8+i,8+(i+3)%8)))
    C=[0,1,2,1,2,0,0,2,1,2,1,0,0,1,2,1,2,0,0,2,1,2,1,0]
    return 16,[(u,v,c) for (u,v),c in zip(E,C)]


def heawood():
    return 14,[(i,7+(i+d)%7,c) for i in range(7) for c,d in enumerate((0,1,3))]


def k33():
    return 6,[(i,3+(i+d)%3,d) for i in range(3) for d in range(3)]


def cap_choices(E, color, count):
    caps=[(u,v) for u,v,c in E if c==color]
    for S in combinations(caps,count):
        all_caps=set(sum((list(e) for e in S),[]))
        if {tuple(sorted((u,v))) for u,v,c in E if u in all_caps and v in all_caps}!={
                tuple(sorted(e)) for e in S}:
            continue
        yield S


def bipartition(n,E):
    seen={0:0}
    queue=[0]
    for u in queue:
        for a,b,c in E:
            if u not in (a,b):
                continue
            v=b if u==a else a
            if v not in seen:
                seen[v]=1-seen[u]
                queue.append(v)
            ck(seen[u]!=seen[v],"not bipartite")
    ck(len(seen)==n,"base piece disconnected")
    return seen


def relabel(Gs):
    N=0
    E=[]
    offsets=[]
    for n,F in Gs:
        offsets.append(N)
        E.extend((u+N,v+N,c) for u,v,c in F)
        N+=n
    return N,offsets,E


def four_join(Gs, edges, colors, phase=0):
    N,O,E=relabel(Gs)
    degrees=[[] for _ in Gs]
    for uv,c in zip(edges,colors):
        for x in uv:
            degrees[x].append(c)
    caps=[]
    for (n,F),D,off in zip(Gs,degrees,O):
        side=bipartition(n,F)
        cand=[]
        for C in product(*(list(cap_choices(F,c,D.count(c))) for c in range(3))):
            S=[e for z in C for e in z]
            all_caps=set(sum((list(e) for e in S),[]))
            if len(all_caps)!=2*len(D):
                continue
            if any(u in all_caps and v in all_caps and (u,v) not in S for u,v,_ in F):
                continue
            cand.append(C)
        ck(bool(cand),"no cap family")
        Cs=cand[phase%len(cand)]
        caps.append([[tuple(x+off for x in sorted(e,key=side.__getitem__)) for e in q] for q in Cs])
    gone={x for cap in caps for S in cap for e in S for x in e}
    F=[e for e in E if e[0] not in gone and e[1] not in gone]
    for (u,v),c in zip(edges,colors):
        a,b=caps[u][c].pop(),caps[v][c].pop()
        for d in range(3):
            if d==c:
                continue
            for x,y in zip(a,reversed(b)):
                xcap=next(e for e in E if e[2]==d and x in e[:2])
                ycap=next(e for e in E if e[2]==d and y in e[:2])
                F.append((sum(xcap[:2])-x,sum(ycap[:2])-y,d))
    ck(all(u not in gone and v not in gone for u,v,_ in F),"cap retained")
    return N,gone,F


def three_join():
    Gs=[mk()]*5
    N,O,E=relabel(Gs)
    gone=set()
    for i in range(1,5):
        x,y=2*(i-1),O[i]+1
        gone.update((x,y))
        A=[e for e in E if x in e[:2]]
        B=[e for e in E if y in e[:2]]
        E=[e for e in E if x not in e[:2] and y not in e[:2]]
        for c in range(3):
            a=next(e for e in A if e[2]==c)
            b=next(e for e in B if e[2]==c)
            E.append((sum(a[:2])-x,sum(b[:2])-y,c))
    return N,gone,E


def find_pack(h,Q):
    if h==1:
        return [(),(),()]
    def greedy(S):
        C=list(range(h))
        out=[]
        for a,b,i in Q:
            if i in S or C[a]==C[b]:
                continue
            u,v=C[a],C[b]
            C=[u if j==v else j for j in C]
            out.append(i)
        return tuple(out) if len(out)==h-1 else None
    # Finite test fixtures have small quotients. Enumerate first two
    # trees as needed and use greedy completion for the third.
    alltrees=[]
    for U in combinations(Q,h-1):
        if len(set(components(h,U)))==1:
            alltrees.append(tuple(i for _,_,i in U))
    for a in alltrees:
        for b in alltrees:
            if set(a)&set(b):
                continue
            c=greedy(set(a)|set(b))
            if c is not None:
                return [a,b,c]
    raise ValueError("no three-tree packing")


def replay(N,gone,E):
    degree=[0]*N
    for u,v,_ in E:
        degree[u]+=1
        degree[v]+=1
    ck(all(d==(0 if i in gone else 3) for i,d in enumerate(degree)),"cubic degrees")
    for u in range(N):
        if u not in gone:
            ck(sorted(c for a,b,c in E if u in (a,b))==[0,1,2],"improper target coloring")
    sumuse=[0]*len(E)
    count=[]
    slack=[]
    for c in range(3):
        A=[e for e in E if e[2]!=c]
        cl=components(N,A)
        idx={j:i for i,j in enumerate(sorted({cl[u] for u in range(N) if u not in gone}))}
        Q=[(idx[cl[u]],idx[cl[v]],i) for i,(u,v,z) in enumerate(E) if z==c and cl[u]!=cl[v]]
        h=len(idx)
        count.append(h)
        for T in find_pack(h,Q):
            walks=[]
            deg=[0]*N
            for i,(u,v,z) in enumerate(E):
                mult=(z!=c)+2*(i in T)
                walks.extend([(u,v)]*mult)
                deg[u]+=mult
                deg[v]+=mult
                sumuse[i]+=mult
            ck(all(d>=2 and d%2==0 for u,d in enumerate(deg) if u not in gone),"tour parity")
            cl2=components(N,walks)
            ck(len({cl2[i] for i in range(N) if i not in gone})==1,"tour connectivity")
    ck(max(sumuse)<=8,"edgewise 8/9")
    return N-len(gone),count,max(sumuse)


def main():
    n,h,k=replay(*three_join())
    ck((n,h,k)==(72,[6,1,1],8),"three-sum fixture")
    print("PASS cubic piece tree of three-sums",n,flush=True)
    layouts=[
      ([heawood(),k33()],[(0,1)],[1]),
      ([k33(),k33()],[(0,1)],[0]),
      ([heawood(),mk(),heawood(),mk(),heawood()],[(0,1),(1,2),(2,3),(3,4)],[1]*4),
      ([mk()]*5,[(0,1),(0,2),(0,3),(0,4)],[0]*4),
      ([mk(),heawood(),mk(),heawood(),mk()],[(0,1),(1,2),(2,3),(3,4)],[1,1,2,0]),
    ]
    count=0
    for Gs,adj,C in layouts:
        for phase in range(4):
            replay(*four_join(Gs,adj,C,phase))
            count+=1
    ck(count==20,"incomplete four-sum replay")
    print("PASS cubic piece trees of four-sums",count,flush=True)


if __name__=="__main__":
    main()
