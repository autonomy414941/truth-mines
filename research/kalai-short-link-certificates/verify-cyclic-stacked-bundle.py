"""Finite checks of the local patterns in shellable-vertex-deficit.md."""
from collections import Counter, defaultdict
from itertools import combinations

def build(n):
    return {tuple(sorted((i+k)%n for k in range(5) if k!=j))
            for i in range(n) for j in (1,2,3)}

def graph(edges):
    g=defaultdict(set)
    for a,b in edges:
        g[a].add(b);g[b].add(a)
    return g

def conn(g):
    seen={min(g)};todo=list(seen)
    for x in todo:
        for y in g[x]-seen:
            seen.add(y);todo.append(y)
    return len(seen)==len(g)

def check(n):
    T=build(n); assert len(T)==3*n
    edges=Counter(e for t in T for e in combinations(t,2))
    faces=Counter(f for t in T for f in combinations(t,3))
    assert set(faces.values())=={2}
    assert all(val==7-min(b-a,n-b+a) for (a,b),val in edges.items())
    possible=[f for f in faces if sum(edges[e]<=5 for e in combinations(f,2))<2]
    assert set(possible)=={tuple(sorted((i,(i+1)%n,(i+2)%n))) for i in range(n)}
    moves=Counter()
    for f in possible:
        tag,=[e for e in combinations(f,2) if edges[e]<=5]
        for e in combinations(f,2):
            if e!=tag:moves[e,next(v for v in e if v in tag)]+=1
    assert set(moves.values())=={1}
    L=[tuple(x for x in t if x!=0) for t in T if 0 in t]
    c=Counter(e for t in L for e in combinations(t,2));g=graph(c)
    assert set(c.values())=={2} and conn(g) and len(g)-len(c)+len(L)==2
    for v in g:
        h=graph(tuple(x for x in t if x!=v) for t in L if v in t)
        assert set(map(len,h.values()))=={2} and conn(h)
    def cocycle(a,b):
        d=(b-a)%n
        if d>n//2:d-=n
        assert abs(d)<=4
        return (d-(b-a))//n
    assert all(cocycle(a,b)+cocycle(b,c)+cocycle(c,a)==0 for a,b,c in faces)
    assert sum(cocycle(i,(i+1)%n) for i in range(n))==1
for n in [9,10,11,16,64]:
    check(n)
print("cyclic bundles: spherical vertex links, exact short-edge patterns, no possible isolated endpoint movement, integral cocycle")

n=9
T=[tuple(sorted((i+k)%n for k in range(5) if k!=j))
   for i in range(n) for j in (1,2,3)]
h=Counter(sum(j>i and len(set(a)&set(b))==3 for j,b in enumerate(T))
          for i,a in enumerate(T))
assert [h[i] for i in range(5)]==[1,7,11,7,1]
assert h[3]+4*h[4]-n==2
print("the 9-vertex cyclic example has rank bound attained with a connected order of deficit two")
