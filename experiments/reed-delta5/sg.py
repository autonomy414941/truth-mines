import itertools, sys
from collections import Counter
def schrijver(n,k):
    V=[S for S in itertools.combinations(range(n),k) if all(((b-a)%n)!=1 and ((a-b)%n)!=1 for a in S for b in S if a!=b)]
    V=[frozenset(S) for S in V]
    adj={S:[T for T in V if not (S&T)] for S in V}
    return V,adj
for n,k in [(11,4),(13,5),(15,6),(14,5),(12,4)]:
    V,adj=schrijver(n,k)
    deg=Counter(len(adj[S]) for S in V)
    print(n,k,len(V),sorted(deg.items()))
