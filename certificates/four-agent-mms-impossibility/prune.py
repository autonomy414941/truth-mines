"""Nested-block reduction for two valuation types (theta <= T).
A table is reducible if some block of one type's hidden partition lies inside a single block of the
other type's partition (R1/R2), or if the support graph splits off a 2x2 component (R3, n = 4).
Reducible tables reduce to n-1 agents (or to cut-and-choose) and need no search."""
import sys
from tables import tables
def reducible(cols):
    M=list(zip(*cols)); n=len(M)
    if any(sum(1 for x in row if x)==1 for row in M): return 'R1'
    if any(sum(1 for x in col if x)==1 for col in cols): return 'R2'
    # components of support graph
    adj={('r',a):set() for a in range(n)}; adj.update({('c',b):set() for b in range(n)})
    for a in range(n):
        for b in range(n):
            if M[a][b]: adj[('r',a)].add(('c',b)); adj[('c',b)].add(('r',a))
    seen=set()
    for s in adj:
        if s in seen: continue
        comp=[]; st=[s]; seen.add(s)
        while st:
            u=st.pop(); comp.append(u)
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        r=sum(1 for u in comp if u[0]=='r'); c=len(comp)-r
        if r==c and 0<r<n: return 'R3'
    return None
if __name__=='__main__':
    for s in sys.argv[1:]:
        T=sorted(tables([int(c) for c in s],len(s)))
        red=[reducible(t) for t in T]
        print(s,len(T),'irreducible',sum(1 for r in red if r is None),{k:red.count(k) for k in ('R1','R2','R3')})
