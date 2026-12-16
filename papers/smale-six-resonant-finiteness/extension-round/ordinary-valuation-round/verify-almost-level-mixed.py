"""Independent integer checker for the mixed six-body leading-depth certificate.

Pure Python 3.10+, no dependencies. It derives endpoint-site partitions
without the C++ orientation listing and computes max-min closure by
Floyd-Warshall. It does not certify the preceding geometric reduction.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
import sys

N = 7
PAIR = list(combinations(range(N), 2))
IX = {k: i for i, k in enumerate(PAIR)}
IX.update({(v, u): i for (u, v), i in list(IX.items())})
NEG = -10**8
INF = 10**8
HIGH = 500_000
MASK3 = tuple(combinations(range(1, 7), 3))
MASK4 = tuple(combinations(range(1, 7), 4))
M = (0,0,0,0,4096,4097,4108)
CAP = [4 * sum(M[l] for l in e) for e in PAIR]
STEPS = [(IX[u,k], IX[k,v], IX[u,v]) for k in range(N)
         for u,v in PAIR if u != k and v != k]


def check(value, message):
    if not value:
        raise RuntimeError(message)


def bottleneck(old, updates):
    mat = old.copy()
    for u,v,lower in updates:
        if u != v:
            q = IX[u,v]
            mat[q] = max(mat[q], lower)
    for i,j,k in STEPS:
        m = min(mat[i], mat[j])
        if m > mat[k]:
            mat[k] = m
    return mat


def exceeded(low, high, limit):
    if low == NEG or high == NEG:
        return False
    val = (low & ~1) + (high & ~1)
    return val > limit or (val == limit and (low | high) & 1)


def legal(A, B, Ex, Ey, limit):
    for q,(a,b,x,y) in enumerate(zip(A,B,Ex,Ey)):
        if a > x or b > y:
            return False
        if PAIR[q][0] and exceeded(a,b,limit+CAP[q]):
            return False
    return True


def site_partitions(n):
    ans = []
    def rec(pos, blocks):
        if pos == 2*n:
            for (u,v) in ((2*i,2*i+1) for i in range(n)):
                if any(u in block and v in block for block in blocks):
                    return
            if all(len(block) >= 2 for block in blocks):
                ans.append(tuple(tuple(block) for block in blocks))
            return
        for block in blocks:
            block.append(pos);rec(pos+1,blocks);block.pop()
        blocks.append([pos]);rec(pos+1,blocks);blocks.pop()
    rec(0,[])
    return ans


SITE = {n:site_partitions(n) for n in (2,3)}
check([len(SITE[n]) for n in (2,3)] == [2,12], "wrong partition counts")


def topologies(k):
    if k == 2:
        for a in (2,4,6):
            yield True, (0,a)
    else:
        for even in (True,False):
            for arms in product((0,2,4,6) if even else (1,3,5), repeat=3):
                if 2 <= sum(arms) <= 6:
                    yield even, arms


def shape(lowroot, arms, fixed):
    """Each arm is vertex list from branch root; ordinary edges are indexed."""
    low = [lowroot]
    incidents = [[]]
    ordinary = []
    leaves = []
    for length, f in zip(arms, fixed):
        p = 0
        for _ in range(length):
            r = len(low)
            low.append(not low[p]);incidents.append([])
            e = len(ordinary)
            incidents[r].append(e);incidents[p].append(e)
            ordinary.append((p,r))
            p = r
        check(low[p], "leaf must attach at a low vertex")
        leaves.append(p)
        incidents[p].append(-f)
    return low, incidents, ordinary, leaves


def one_tree(k):
    for fixed in combinations(range(1,4), k):
        for available in MASK3+MASK4:
            S = set(available)
            R = sum(1<<(i-1) for i in available)
            local_pairs = list(combinations(available,2))
            for lowroot, arms in topologies(k):
                low, inc, lines, leaves = shape(lowroot, arms, fixed)
                for edges in permutations(local_pairs, len(lines)):
                    if set(x for e in edges for x in e) != S:
                        continue
                    depth = [0]*len(low)
                    for (a,b),(i,j) in zip(lines,edges):
                        depth[b] = 2*(M[i]+M[j])-depth[a]
                    shift = depth[leaves[0]]
                    depth = [t + (-shift if islow else shift)
                             for t,islow in zip(depth,low)]
                    if len(set(zip(low,depth))) != len(depth):
                        continue
                    X = [INF]*len(PAIR)
                    Y = X.copy()
                    lows = []
                    highs = []
                    w = tuple((label,depth[a]) for label,a in zip(fixed,leaves))
                    for label,value in w:
                        X[IX[0,label]] = 2*value
                        lows.append((0,label,2*value))
                    em = []
                    for (a,b),e in zip(lines,edges):
                        if not low[a]:
                            a,b = b,a
                        v,q = depth[a],depth[b]
                        X[IX[e]],Y[IX[e]] = 2*v,2*q
                        lows.append((*e,2*v));highs.append((*e,2*q))
                        em.append((e,v,q))
                    A = bottleneck([NEG]*len(PAIR), lows)
                    B = bottleneck([NEG]*len(PAIR), highs)
                    if not legal(A,B,X,Y,0):
                        continue

                    def process(nodes,L,H):
                        if nodes == len(low):
                            yield (w,R,em,L,H,X,Y)
                            return
                        bodies = [b for ei in inc[nodes]
                                  for b in (edges[ei] if ei >= 0 else (0,-ei))]
                        lower = 2*depth[nodes]+1
                        for partition in SITE[len(bodies)//2]:
                            updates = [(bodies[block[0]],bodies[j],lower)
                                       for block in partition for j in block[1:]]
                            if low[nodes]:
                                U,V=bottleneck(L,updates),H
                            else:
                                U,V=L,bottleneck(H,updates)
                            if legal(U,V,X,Y,0):
                                yield from process(nodes+1,U,V)

                    yield from process(0,A,B)


def merge(L,H):
    return bottleneck(L, [(u,v,HIGH+x) for (u,v),x in zip(PAIR,H) if x != NEG])


def exact_join(L,H):
    return [min(x, HIGH+y) if y != INF else x for x,y in zip(L,H)]


def barycentric_filter(A, X):
    bounds = [A[IX[0,i]]+2*M[i] if A[IX[0,i]] != NEG else NEG
              for i in range(1,N)]
    ords = [X[IX[0,i]]+2*M[i] if X[IX[0,i]] != INF else INF
            for i in range(1,N)]
    return any(x != INF and all(b>x for j,b in enumerate(bounds) if i!=j)
               for i,x in enumerate(ords))


def direction(edges, L, H):
    check(len(edges)==2 and edges[0][2]==edges[1][2], "not a length-two path")
    orient = []
    for e,lv,hv in edges:
        Z = [i for i in e if L[IX[0,i]]>2*lv]
        check(len(Z)==1, "low orientation missing")
        orient.append((Z[0],next(i for i in e if i!=Z[0])))
    threshold = HIGH+2*edges[0][2]
    def same(u,v):
        return u==v or H[IX[u,v]]>threshold
    sg = [all(same(orient[0][i],orient[1][(i+toggle)%2]) for i in range(2))
          for toggle in (0,1)]
    check(sg == [True,False], "orientation mismatch")
    return 1


def verify(k):
    candidates = list(one_tree(k))
    groups = defaultdict(list)
    for i, (w,*_) in enumerate(candidates):
        groups[w].append(i)
    from collections import Counter
    residues = Counter()
    joined = survivors = 0
    for i,(w,r,edges,A,B,Y,Z) in enumerate(candidates):
        if all(v==0 for u,v in w):
            continue
        for j in groups.get(tuple((u,-v) for u,v in w), []):
            if j < i:
                continue
            _,s,edges2,A2,B2,Y2,Z2 = candidates[j]
            if (r&s).bit_count() > 1:
                continue
            joined += 1
            low, high = merge(A,B2),merge(A2,B)
            zp, wp = exact_join(Y,Z2),exact_join(Y2,Z)
            if not legal(low,high,zp,wp,HIGH):
                continue
            if barycentric_filter(low,zp) or barycentric_filter(high,wp):
                continue
            check(k==2, "three-leaf survivor")
            check(direction(edges,low,high)==direction(edges2,high,low)==1,
                  "bad directions")
            left, right = (i for i,_ in w)
            assert len(edges)==len(edges2)==2
            def ordered(es):
                d = dict((lv,e) for e,lv,_ in es)
                return d[0], next(e for lv,e in d.items() if lv)
            U,V = ordered(edges)
            Q,P = ordered(edges2)
            exponents = tuple(sum(x.count(i) for x in [U,Q])-sum(x.count(i) for x in [V,P]) for i in range(1,7))
            residues[(left,right,exponents)] += 1
            free = set(range(1,7)) - {i for i in range(1,7) if (r|s)>>(i-1)&1}
            assert len(free)==1, free
            L,=free
            chosen=[]
            for crt_lo,crt_exact in [(low,zp),(high,wp)]:
                bds = {i:crt_lo[IX[0,i]]+2*M[i] for i in range(1,7) if i!=L}
                exs = {i:crt_exact[IX[0,i]]+2*M[i] for i in range(1,7) if i!=L and crt_exact[IX[0,i]]!=INF}
                crt = [i for i,x in exs.items() if all(b>x for j,b in bds.items() if i!=j)]
                assert len(crt)==1, (bds,exs,crt)
                chosen.append(exs[crt[0]])
            assert sum(chosen)-2*M[L] < 0, (chosen,L)
            print('forced aux violation',left,right,L,chosen,flush=True)
            survivors += 1
    ans = (len(candidates),joined,survivors)
    check(ans == {2:(690,180,24),3:(837,168,0)}[k], "unexpected cell counts")
    print(k, "leaves:", ans, flush=True)
    for a,b in sorted(residues.items()): print(a,b)


if __name__ == "__main__":
    for leaves in ([int(sys.argv[1])] if len(sys.argv)>1 else [2,3]):
        verify(leaves)
