import os
import itertools, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from minfas import minfas, girth
def parse(s): return [tuple(map(int,t.split('>'))) for t in s.split()]
def acyclic(n,arcs):
    indeg=[0]*n; adj=[[] for _ in range(n)]
    for u,v in arcs: adj[u].append(v); indeg[v]+=1
    q=[x for x in range(n) if indeg[x]==0]; c=0
    while q:
        x=q.pop(); c+=1
        for y in adj[x]:
            indeg[y]-=1
            if indeg[y]==0: q.append(y)
    return c==n
def check(n, s):
    A=parse(s); m=len(A)
    deg=[0]*n
    for u,v in A: deg[u]+=1; deg[v]+=1
    S=set(A)
    assert len(S)==m and all(u!=v for u,v in A)
    digon=any((v,u) in S for u,v in A)
    g=girth(n,A)
    # brute force: smallest k such that some k-subset is a FAS
    k=0
    while True:
        if any(acyclic(n,[A[i] for i in range(m) if i not in sub]) for sub in map(set,itertools.combinations(range(m),k))): break
        k+=1
    print(f"n={n} m={m} maxdeg={max(deg)} degs={sorted(deg)} digon={digon} girth={g} fas_bruteforce={k} fas_dp={minfas(n,A)} ratio={k}/{m}={k/m:.4f} >1/4: {4*k>m}")
#check(10,"0>5 0>7 1>0 1>7 2>1 2>3 3>9 4>2 4>8 5>2 5>6 6>1 6>4 7>4 7>9 8>0 8>5 9>6 9>8")
#check(10,"0>3 0>9 1>4 1>7 2>5 2>6 3>1 3>8 4>2 4>9 5>0 5>1 6>0 6>8 7>6 8>4 8>5 9>2 9>3")
#check(12,"0>7 0>9 1>0 1>10 2>0 2>4 3>2 3>11 4>5 4>11 5>1 5>3 6>2 6>10 7>5 7>6 8>1 9>3 9>8 10>4 10>9 11>6 11>7")
print("--- D9 (suppress vertex 3 of first example; relabel 9->3) ---")
#check(9,"0>5 0>7 1>0 1>7 2>1 2>3 4>2 4>8 5>2 5>6 6>1 6>4 7>4 7>3 8>0 8>5 3>6 3>8")
check(14,"0>1 0>3 1>2 1>9 2>5 2>8 3>4 3>11 4>5 4>8 5>7 5>10 6>0 6>2 7>12 7>13 8>0 8>9 9>6 9>12 10>1 10>11 11>6 11>7 12>4 12>10 13>3")
