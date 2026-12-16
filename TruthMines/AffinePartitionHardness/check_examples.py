from itertools import combinations
from functools import reduce
from operator import xor
from random import Random

def compress(points):
    bad = {reduce(xor, xs) for r in (2,4) for xs in combinations(points,r)}-{0}
    rows=[]
    while bad:
        row=0
        for j in range(max(bad).bit_length()):
            def expectations(z):
                return sum(1 if v>>(j+1) else 2*((v&z).bit_count()%2) for v in bad)
            if expectations(row | (1<<j)) > expectations(row):
                row |= 1<<j
        nxt={v for v in bad if (v&row).bit_count()%2==0}
        assert len(nxt)<=len(bad)//2
        bad=nxt
        rows.append(row)
    return {v:sum(((v&r).bit_count()%2)<<i for i,r in enumerate(rows)) for v in points}

def test(n,edges):
    supports=[]
    cur=len(edges)
    for v in range(n):
        ids=[i for i,e in enumerate(edges) if v in e]
        while len(ids)<3:
            ids.append(cur)
            cur+=1
        supports.append(ids)
    units=[1<<j for j in range(cur)]
    triples=[sum(units[j] for j in js) for js in supports]
    points=units+triples
    planes={frozenset([t]+[units[j] for j in js]) for js,t in zip(supports,triples)}
    actual={frozenset(xs) for xs in combinations(points,4) if reduce(xor,xs)==0}
    assert actual==planes
    image=compress(points)
    assert len(set(image.values()))==len(points)
    assert {frozenset(xs) for xs in combinations(image.values(),4) if reduce(xor,xs)==0}=={frozenset(image[v] for v in u) for u in planes}
    for i,j in combinations(range(len(triples)),2):
        assert (not set(supports[i]).isdisjoint(supports[j])) == ((i,j) in edges)

def check(n,edges):
    deg=[0]*n
    for i,j in edges:
        deg[i]+=1
        deg[j]+=1
    if max(deg)>3 or any(all(e in edges for e in combinations(js,2)) for js in combinations(range(n),4)):
        return 0
    test(n,edges)
    return 1

count=0
for n in range(1,6):
    all_edges=list(combinations(range(n),2))
    for mask in range(1<<len(all_edges)):
        count+=check(n,[e for j,e in enumerate(all_edges) if mask>>j&1])
rng=Random(80013)
for n in range(6,11):
    all_edges=list(combinations(range(n),2))
    for _ in range(25):
        rng.shuffle(all_edges)
        deg=[0]*n
        edges=[]
        for i,j in all_edges:
            if deg[i]<3 and deg[j]<3 and rng.randrange(2):
                edges.append((i,j))
                deg[i]+=1
                deg[j]+=1
        count+=check(n,edges)
print(count, "graphs verified (exhaustive labelled through 5, plus seeded samples)")
