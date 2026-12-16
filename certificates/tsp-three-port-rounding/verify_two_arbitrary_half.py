"""Exact replay of the two-half-seam residual; no polytope data required."""
from itertools import permutations, product
from pathlib import Path
import json
import sys

P = tuple(permutations(range(3)))

def orbit(a,b):
    for p,q in product(P,repeat=2):
        u = "".join(str(a[3*i+j]) for i in p for j in q)
        v = "".join(str(b[3*i+j]) for i in p for j in q)
        yield u+v
        yield v+u

def verify(key,words):
    es = []
    for k,x in enumerate(map(int,key)):
        if not x:
            continue
        r,c = divmod(k%9,3)
        es.append((r,3+c,x) if k<9 else (3+c,r,x))
    total = [0]*len(es)
    rails = [0]*6
    if len(words)!=3:
        raise ValueError("wrong state count")
    for s in words:
        if len(s)!=len(es) or any(x not in "012" for x in s):
            raise ValueError("bad state")
        out = [0]*6
        deg = [0]*6
        links = [set() for _ in range(6)]
        for i,((u,v,_),a) in enumerate(zip(es,map(int,s))):
            total[i] += a
            deg[u] += a
            deg[v] += a
            out[u] += a
            if a:
                links[u].add(v)
                links[v].add(u)
        vis={0}
        while True:
            update=vis.union(*(links[v] for v in vis))
            if vis==update:
                break
            vis=update
        if len(vis)!=6 or any(v%2 for v in deg):
            raise ValueError("not connected Eulerian")
        for i in range(6):
            rails[i]+=2-out[i]%2
    if max(rails)>4 or any(t>2*w for t,(_,_,w) in zip(total,es)):
        raise ValueError("edge budget exceeded")

def main():
    mats=[a for a in product(range(3),repeat=9)
          if all(sum(a[3*i:3*i+3])==2 and sum(a[i::3])==2 for i in range(3))]
    pairs=set()
    count=0
    for a,b in product(mats,repeat=2):
        if any(x+y>2 for x,y in zip(a,b)):
            continue
        count+=1
        pairs.add(min(orbit(a,b)))
    laws=json.loads(Path(__file__).with_name("two-arbitrary-half-laws.json").read_text())
    if count!=132 or len(pairs)!=8 or set(laws)!=pairs:
        raise ValueError("coverage mismatch")
    if "--negative" in sys.argv:
        key=min(laws)
        laws[key][0]="0"*len(laws[key][0])
    for k in sorted(pairs):
        verify(k,laws[k])
    print("PASS 132 half-grid pairs and eight exact Euler orbits")

if __name__ == "__main__":
    main()
