"""Exact four-cut filtration obstruction and three-tree rescue."""
from itertools import combinations


def require(p, msg):
    if not p:
        raise ValueError(msg)


def enumerate_matchings(rows):
    E=[(i,j) for i,row in enumerate(rows) for j in row]
    idx={e:k for k,e in enumerate(E)}
    def rec(i,used,M):
        if i==len(rows):
            yield M
            return
        for j in rows[i]:
            if not (used >> j)&1:
                yield from rec(i+1,used|(1<<j),M|(1<<idx[i,j]))
    return E,list(rec(0,0,0))


def cuts(E,n):
    return {sum(1<<i for i,(a,b) in enumerate(E)
                if ((U>>a)^(U>>(n+b)))&1)
            for U in range(1,1<<(2*n-1))}


def components(n,E):
    c=list(range(n))
    for a,b in E:
        u,v=c[a],c[b]
        c=[u if x==v else x for x in c]
    return c


def partitions(n,width=0,sol=()):
    if len(sol)==n:
        yield sol
    else:
        for i in range(width+1):
            yield from partitions(n,max(width,i+1),(*sol,i))


def tree_good(n,E,M):
    c=components(2*n,[(a,n+b) for i,(a,b) in enumerate(E) if not (M>>i)&1])
    idx={k:i for i,k in enumerate(sorted(set(c)))}
    Q=[(idx[c[a]],idx[c[n+b]]) for i,(a,b) in enumerate(E) if (M>>i)&1]
    return all(sum(p[u]!=p[v] for u,v in Q)>=3*max(p) for p in partitions(len(idx)))


def main():
    rows=[[0,1,7],[0,1,3],[2,3,4],[2,3,6],[0,2,4],[5,6,7],[1,5,7],[4,5,6]]
    E,Ms=enumerate_matchings(rows)
    all_cuts=cuts(E,8)
    require(min(c.bit_count() for c in all_cuts)==3,"edge connectivity")
    four=[c for c in all_cuts if c.bit_count()==4]
    good=[M for M in Ms if not any(M&c==c for c in four)]
    require(len(good)==19,"cut-filter size")
    W=sum(1<<E.index(e) for e in [(0,1),(2,2),(3,3),(4,4),(5,5)])
    require(min((M&W).bit_count() for M in good)==2,"separation fails")
    require(W.bit_count()==5,"wrong test objective")

    T=[M for M in Ms if tree_good(8,E,M)]
    require(len(T)==41,"partition-filter size")
    cert={9061002:3,9486993:1,3188881:2,4598049:4,9474850:2,
          5325898:2,4539020:1,2692180:4,2398308:1,8693004:1}
    require(set(cert)<=set(T) and sum(cert.values())==21,"invalid weights")
    require(all(sum(w for m,w in cert.items() if (m>>e)&1)==7 for e in range(len(E))),
            "marginals")
    print("PASS 16-vertex four-cut obstruction and tree-quotient rescue",len(Ms),len(good),len(T))

    rows=[[0,2,3],[1,3,5],[2,4,5],[0,1,4],[2,3,4],[0,1,5]]
    E,Ms=enumerate_matchings(rows)
    all_cuts=cuts(E,6)
    require(min(c.bit_count() for c in all_cuts)==3,"second edge connectivity")
    four=[c for c in all_cuts if c.bit_count()==4]
    good=set(M for M in Ms if not any(M&c==c for c in four))
    full=(1<<len(E))-1
    require(len(good)==13 and all(a&b or (full^a^b) not in good
                                    for a,b in combinations(good,2)),
            "good colouring exists")
    support={75873,50276,139914,39180,136337,82706}
    require(support<=good and all(sum((m>>e)&1 for m in support)==2
                                    for e in range(len(E))),"1/6 certificate")
    print("PASS 12-vertex no good colouring but uniform cut-filter law")


if __name__=="__main__":
    main()
