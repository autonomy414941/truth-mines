"""Exact finite support inventory at a GQ zero (type 107)."""
from itertools import combinations
A,F,G,T,S,Q=range(6)
E=list(combinations(range(6),2))
fixed={(A,F),(A,G),(F,G),(A,S),(F,T)}
def parts(n):
    if n==0:
        yield ()
    else:
        for p in parts(n-1):
            for a in range(max(p,default=-1)+2):
                yield p+(a,)
P=[p for p in parts(6) if all(p[i]!=p[j] for i,j in fixed)]
assert len(P)==47

def colors(z,w):
    return {(i,j):(z[i]==z[j])+2*(w[i]==w[j]) for i,j in E
            if z[i]==z[j] or w[i]==w[j]}
def vis(p,i): return p[i] if p[i]<3 else None
def support(z,w):
    a=colors(z,w)
    L=[[c for ij,c in a.items() if v in ij] for v in range(6)]
    if any(len(x)==1 or (len(x)==2 and x[0]!=x[1]) for x in L):
        return None
    return a
P0=[(z,w) for z in P for w in P if z<=w and (z[G]==z[Q] or w[G]==w[Q])
    and support(z,w) is not None]
assert len(P0)==32
# Noncollinear triangle excludes distinct anchor coordinates for S or T.
P1=[(z,w) for z,w in P0 if not any(x!=y and x is not None and y is not None
    for x,y in [(vis(z,i),vis(w,i)) for i in (S,T)])]
assert len(P1)==26
# In addition each radial radius is different from both distances
# between its own anchor and another anchor.
P2=[(z,w) for z,w in P1 if not any(vis(z,i) is not None and vis(w,i)
    is not None for i in (S,T))]
assert len(P2)==14
# If both radial movers share a G coordinate, they cannot share
# the other one: their nonzero off-column limits are on distinct
# real lines through G under the preceding assumptions.
P3=[(z,w) for z,w in P2 if not (z[S]==z[T] and w[S]==w[T]
                               and (z[S]==z[G] or w[S]==w[G]))]
assert len(P3)==11

def triangles(a):
    return [set(v) for v in combinations(range(6),3)
            if all(e in a for e in combinations(v,2))]
def classify(a):
    tris=triangles(a)
    if len(a)==3:
        return "isolated triangle"
    if len(a)==5:
        assert len(tris)==2
        uv=tuple(sorted(tris[0]&tris[1]))
        assert a[uv]==3
        return "two triangles sharing an actual pair"
    if len(a)==6 and len(tris)==2:
        assert tris[0]&tris[1]=={Q}
        assert A in (tris[0]|tris[1]) or F in (tris[0]|tris[1])
        return "two triangles sharing Q alone"
    assert len(a)==6 and len(tris)==4
    return "four with one actual pair" if 3 in a.values() else "pure four"

from collections import Counter
counts=Counter(classify(support(z,w)) for z,w in P3)
assert counts=={"isolated triangle":2,"two triangles sharing an actual pair":3,
                "two triangles sharing Q alone":2,"four with one actual pair":3,
                "pure four":1}
print(counts)
