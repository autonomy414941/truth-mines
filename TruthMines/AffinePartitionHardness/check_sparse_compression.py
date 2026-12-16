"""Deterministic compression of the degree-three incidence construction."""
from itertools import combinations
from math import comb
from functools import reduce
from operator import xor
from random import Random

def sparse_compress(points, d):
    """Map the basis one coordinate at a time; points are bit-packed."""
    buckets = [set() for _ in range(d)]
    for order in (2,4):
        for subset in combinations(points, order):
            value = reduce(xor, subset)
            if value:
                last = value.bit_length()-1
                buckets[last].add(value ^ (1<<last))
    if any(sum((p>>j)&1 for p in points)>3 for j in range(d)):
        raise ValueError("coordinate frequency exceeds the construction promise")
    m = len(points)
    cap = 3*(comb(m-1,1)+comb(m-1,3))
    width = cap.bit_length()
    images = []

    def image(x):
        out = 0
        while x:
            lsb = x & -x
            out ^= images[lsb.bit_length()-1]
            x ^= lsb
        return out

    for bucket in buckets:
        if len(bucket)>cap:
            raise RuntimeError("candidate-count upper bound violated")
        banned = {image(x) for x in bucket}
        choice = next(y for y in range(len(banned)+1) if y not in banned)
        if choice>=1<<width:
            raise RuntimeError("assigned output outside the chosen universe")
        images.append(choice)
    return {p:image(p) for p in points},width

def test(n,edges):
    degrees = [0]*n
    for i,j in edges:
        degrees[i]+=1
        degrees[j]+=1
    if max(degrees)>3 or any(all(e in edges for e in combinations(js,2))
        for js in combinations(range(n),4)):
        return 0
    width=len(edges)
    triples=[]
    for v in range(n):
        js=[i for i,e in enumerate(edges) if v in e]
        while len(js)<3:
            js.append(width)
            width+=1
        triples.append(sum(1<<j for j in js))
    points=[1<<j for j in range(width)]+triples
    img,t=sparse_compress(points,width)
    if len(set(img.values()))!=len(points):
        raise RuntimeError("point collision")
    for quartet in combinations(points,4):
        if (reduce(xor,quartet)==0)!=(reduce(xor,[img[p] for p in quartet])==0):
            raise RuntimeError("spurious or lost plane")
    pair_sums = {img[a] ^ img[b] for a, b in combinations(points, 2)}
    if len(pair_sums) != comb(len(points), 2) - 3*n:
        raise RuntimeError("compressed distinct pair-sum count disagrees with the incidence formula")
    if (1<<t) < len(pair_sums)+1:
        raise RuntimeError("table universe smaller than zero plus all distinct pair sums")
    if (1<<t)>2*(3*(comb(len(points)-1,1)+comb(len(points)-1,3))+1):
        raise RuntimeError("table length exceeds the cubic guarantee")
    return 1

if __name__=="__main__":
    count=0
    for n in range(1,6):
        universe=list(combinations(range(n),2))
        for mask in range(1<<len(universe)):
            count+=test(n,[e for j,e in enumerate(universe) if mask>>j&1])
    rng=Random(80013)
    for n in range(6,11):
        universe=list(combinations(range(n),2))
        for _ in range(25):
            rng.shuffle(universe)
            degrees=[0]*n
            edges=[]
            for i,j in universe:
                if degrees[i]<3 and degrees[j]<3 and rng.randrange(2):
                    edges.append((i,j))
                    degrees[i]+=1
                    degrees[j]+=1
            count+=test(n,edges)
    print(f"{count} graphs: cubic-output compression verified")
