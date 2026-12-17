"""Exact local palette conditions for bare Möbius--Kantor assemblies."""
from collections import Counter
from itertools import combinations, permutations, product

def ck(cond, detail):
    if not cond:
        raise ValueError(detail)

def check():
    edges = [(i, (i+1)%8) for i in range(8)] + [(i, i+8) for i in range(8)] + [(i+8, (i+3)%8+8) for i in range(8)]
    inc = [[e for e,(a,b) in enumerate(edges) if v in (a,b)] for v in range(16)]
    near = [{v} | {sum(edges[e])-v for e in inc[v]} for v in range(16)]
    triples = [t for t in combinations(range(16),3) if all(not near[a]&near[b] for a,b in combinations(t,2))]
    colourings = []
    used = [0]*16
    labels = [-1]*len(edges)
    def search(left):
        if not left:
            colourings.append(tuple(labels))
            return
        e = min(left,key=lambda e:(7 & ~(used[edges[e][0]] | used[edges[e][1]])).bit_count())
        a,b = edges[e]
        for c in range(3):
            k=1<<c
            if k & (used[a] | used[b]):
                continue
            labels[e]=c
            used[a]^=k
            used[b]^=k
            search(left-{e})
            used[a]^=k
            used[b]^=k
    search(set(range(len(edges))))
    ck(len(colourings)==120 and len(triples)==16, "enumeration")
    counts = Counter()
    parity = lambda q:sum(q[i]>q[j] for i in range(3) for j in range(i+1,3))%2
    allowed = list(permutations(range(3)))
    for triple in triples:
        weak=0
        for anchor in triple:
            a,b=[u for u in triple if u!=anchor]
            table={}
            for c in colourings:
                x,y,z=[[c[e] for e in inc[k]] for k in (anchor,a,b)]
                r,s=tuple(y.index(i) for i in x),tuple(z.index(i) for i in x)
                table.setdefault((parity(r),parity(s)),set()).add((r,s))
            ck(len(table)==4,"both signs complete")
            good_path=[]
            for (x,y),v in table.items():
                A=[r for r in allowed if parity(r)==x]
                B=[s for s in allowed if parity(s)==y]
                if len({r for r,_ in v})==len({s for _,s in v})==3 and all(any(r!=a0 and s!=b0 for r,s in v) for a0 in A for b0 in B):
                    good_path.append((x,y))
            ck(len(good_path)==2 and {x^y for x,y in good_path} in ({0},{1}), "path signs must constrain the two reserved ports")
            good_end=[(x,y) for (x,y),v in table.items() if max(Counter(s for _,s in v).values())>=2]
            if len(good_end)==2:
                ck(len({y for _,y in good_end})==1, "endpoint signs must constrain its two unreserved ports")
            counts[len(good_end)] += 1
        # Test all possible reserved endpoint ports separately.
        for port in triple:
            a,b=[u for u in triple if u!=port]
            table={}
            for c in colourings:
                x,y,z=[[c[e] for e in inc[k]] for k in (a,b,port)]
                r,s=tuple(y.index(i) for i in x),tuple(z.index(i) for i in x)
                table.setdefault((parity(r),parity(s)),set()).add((r,s))
            good=[(x,y) for (x,y),v in table.items() if max(Counter(r for r,_ in v).values())>=2]
            ck(len(good) in (2,3),"end profiles")
            if len(good)==2:
                ck(len({x for x,_ in good})==1,"weak reserved port forces only two tree ports")
                weak+=1
        ck(weak==1,"one weak port per separated triple")
    print("PASS MK bare local palettes",len(colourings),len(triples),dict(counts))
    verify_k4(edges, inc, colourings)


def verify_k4(edges, inc, colourings):
    perm=list(permutations(range(3)))
    ind={q:i for i,q in enumerate(perm)}
    mul=[[ind[tuple(b[i] for i in a)] for b in perm] for a in perm]
    inverse=[a.index(0) for a in mul]
    side={0:0}
    stack=[0]
    while stack:
        u=stack.pop()
        for e in inc[u]:
            v=sum(edges[e])-u
            if v not in side:
                side[v]=1-side[u]
                stack.append(v)
            ck(side[u]!=side[v],"bipartition")
    D=[(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
    # p[v,w] is the cap on piece v towards adjacent core vertex w.
    p={}
    for v in range(4):
        out=[w for u,w in D if u==v]
        inn=[u for u,w in D if w==v]
        caps=(0,4,10) if len(out)==2 else (1,5,11)
        for W,s in ((out,0),(inn,1)):
            L=[a for a in caps if side[a]==s]
            ck(len(W)==len(L),"orientation cap counts")
            for w,a in zip(W,L):
                p[v,w]=a
    for u,v in D:
        ck(side[p[u,v]]!=side[p[v,u]],"seam bipartition")
    orders=[[p[v,w] for w in range(4) if v!=w] for v in range(4)]
    L=[{tuple(ind[tuple(c[e] for e in inc[a])] for a in V) for c in colourings} for V in orders]
    ck(all(len(x)==102 for x in L),"K4 branch palettes")
    A=[a for a in L[0] if a[0]==0]
    B=[[[s for s in X if s[0]==i] for i in range(6)] for X in L[1:]]
    k=0
    # Orient every constraint from its lower to its higher vertex
    # for the palette join. All six permutations are allowed.
    for q in product(range(6),repeat=6):
        q0,q1,q2=(inverse[i] for i in q[:3])
        ok=any(mul[q[4]][d[1]]==b[2] and mul[q[5]][d[2]]==c[2]
               for a in A for b in B[0][mul[q0][a[0]]]
               for c in B[1][mul[q1][a[1]]] if mul[q[3]][c[1]]==b[1]
               for d in B[2][mul[q2][a[2]]])
        ck(ok,("K4 sewing without a compatible colouring",q))
        k+=1
    ck(k==46656,"K4 sewing count")
    print("PASS MK bare K4 permutations",k)

if __name__=="__main__":
    check()
