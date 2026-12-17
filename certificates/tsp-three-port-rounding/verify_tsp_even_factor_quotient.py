"""Exact full-mode replay of the quotient splicing construction."""
from itertools import combinations, product
from random import Random


def check(condition, message):
    if not condition:
        raise ValueError(message)


def parts(n, edges):
    p = list(range(n))

    def root(v):
        while p[v] != v:
            p[v] = p[p[v]]
            v = p[v]
        return v

    for u, v in edges:
        p[root(u)] = root(v)
    return [root(v) for v in range(n)]


def intervals(degrees):
    m0, m1, reverse = [], [], []
    base = 0
    for d in degrees:
        for i in range(0, d, 2):
            m0.append((base+i, base+i+1))
            m1.append((base+i+1, base+(i+2)%d))
            reverse.append((base+(i+d-1)%d, base+i))
        base += d
    return m0, m1, reverse


def directed_tree(n, A, M0, M1, deleted):
    # Scan the actual coefficient-free tree choices rather than invoking
    # either a structural lemma or a matroid intersection implementation.
    c = len(set(parts(n, A+M1)))
    for selected in combinations(range(len(M0)), c-1):
        S = set(selected)
        if len(set(parts(n, A+M1+[M0[i] for i in S]))) > 1:
            continue
        if len(set(parts(n, A+M0+[e for i,e in enumerate(deleted) if i not in S]))) == 1:
            return S
    raise ValueError("no direction tree")


def local(k, i, j, a, b):
    N = 4*k
    E = set(range(N))
    u, v = 2*i+a, 2*(2*k-1-i)+a
    x, y = 2*j+b, 2*(2*k-1-j)+b
    outer = set(range(v,N)) | set(range(u))
    inner = set(range(x,y))
    mid = E-outer-inner
    i_marks = {2*i, 2*(2*k-1-i)}
    j_marks = {2*j, 2*(2*k-1-j)}
    outer_i = next(iter(outer & i_marks))
    inner_j = next(iter(inner & j_marks))
    mid_i = next(iter(mid & i_marks))
    mid_j = next(iter(mid & j_marks))
    check(outer_i!=mid_i and inner_j!=mid_j, "mark accounting")
    odd = (E-outer, E-inner, outer|inner)
    terminals = (((v,), (u,)), ((y,), (x,)), ((v,y),(u,x)))
    virtual = 2*k-1
    labels = parts(N, [(e,(e+1)%N) for e in E-{virtual,inner_j}])
    terminal_components = {labels[y], labels[x]}
    lost = [q for q in (virtual+1, virtual) if labels[q] not in terminal_components]
    check(len(lost)==1, "wrong detached fragment")
    side = 0 if lost[0]==virtual+1 else 1
    return odd, terminals, ((outer_i,None),(None,inner_j),(mid_j,mid_i)), side


def replay(k, degrees, A):
    n=sum(degrees)
    M0,M1,left = intervals(degrees)
    if len(set(parts(n,A+M0+M1)))!=1:
        return 0
    trees = (directed_tree(n,A,M0,M1,left),
             directed_tree(n,A,M0,M1,M1))
    # X once: pick either tree with a fair coin. Y twice: tree on
    # the observed fragment side. Z pair: use the opposite tree.
    N=4*k
    virtual=2*k-1
    arm_index={g:j for j,ab in enumerate(A) for g in ab}
    first={g:i*N+virtual+1 for i,(g,h) in enumerate(M0)}
    last={h:i*N+virtual for i,(g,h) in enumerate(M0)}
    anchor=len(M0)*N
    usage=[[0]*N for _ in M0]
    rounds=0
    for (i,j), a,b,coin in product(combinations(range(k),2), range(2), range(2), range(2)):
        O,T,drop,side = local(k,i,j,a,b)
        for m in range(3):
            q = anchor+len(A)
            edges=[]
            chosen = trees[(coin,side,1-side)[m]]
            for z,(g,h) in enumerate(M0):
                base=z*N
                omit=drop[m][z in chosen]
                for e in range(N):
                    number=0 if e==omit else 1 if e in O[m] else 2
                    usage[z][e]+=number
                    if e!=virtual:
                        edges.extend([(base+e,base+(e+1)%N)]*number)
                for group,terms in zip((g,h),T[m]):
                    edges.extend((base+u,anchor+arm_index[group]) for u in terms)
            for tail,head in M1:
                edges.extend([(last[tail],first[head])]*(2 if m==1 else 1))
            deg=[0]*q
            for u,v in edges:
                deg[u]+=1
                deg[v]+=1
            check(all(d>0 and d%2==0 for d in deg),"not an Eulerian spanning graph")
            check(len(set(parts(q,edges)))==1,"lost connectivity")
            rounds+=1
    # Every retained pair contributes 4 edge copies across the 3 states;
    # the extra fair coin duplicates each pair. There are 2k(k-1) pairs.
    expected = [16*k*(k-1)-8*(k-1)*(e%2==0) for e in range(N)]
    check(all(row==expected for row in usage),"bad marginal")
    return rounds


def main():
    obstacle=[(0,3),(1,2),(4,7),(5,6),(8,11),(9,10),(13,16),
              (14,15),(17,20),(18,19),(21,12),(22,23)]
    count=replay(3,[24],obstacle)
    rng=Random(58941)
    for t in range(80):
        degrees=[rng.choice((4,6,8)) for _ in range(rng.randint(1,3))]
        order=list(range(sum(degrees)))
        rng.shuffle(order)
        A=list(zip(order[::2],order[1::2]))
        count+=replay(3+(t%3),degrees,A)
    check(count>5000,"inadequate replay")
    print("PASS mode-dependent Eulerian factor splices",count)


if __name__ == "__main__":
    main()
