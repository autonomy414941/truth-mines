"""Exact projected Cayley--Menger screen for four-product support profiles."""
from fractions import Fraction as F
from itertools import combinations,product
import runpy
H=runpy.run_path("verify-seven-product-sparse-support.py")
forms,between,norm,passes=(H[x] for x in ("terms","between","normal_line","passes"))

def affine_screen(edges, base, directions, region=()):
    """Sample all cells in an affine line/plane of valuations."""
    ts=forms(edges)
    d=len(directions)
    def vector(p):
        return tuple(sum(a*b for a,b in zip(p,s)) for s in (base,*directions))
    lines={norm(tuple(a-b for a,b in zip(vector(x),vector(y))))
           for t in ts for x,y in combinations(t,2)}
    lines={l for l in lines if l and any(l[1:])}|set(region)
    def good(point):
        return all(sum(a*b for a,b in zip(l,(1,*point)))>=0 for l in region
                   ) and passes(tuple(a+sum(t*s[i] for t,s in zip(point,directions))
                                      for i,a in enumerate(base)),ts)
    if d==1:
        cs=sorted({F(-c,a) for c,a in lines if a})
        return [(x,x in cs) for x in between(cs) if good((x,))]
    assert d==2
    cs={F(-c,a) for c,a,b in lines if not b}
    for (c,a,b),(d,e,f) in combinations(lines,2):
        h=a*f-b*e
        if h:cs.add(F(b*d-c*f,h))
    result=[]
    for x in between(cs):
        # This shortcut checks only the vertical constraints.
        if any(b==0 and c+a*x<0 for c,a,b in region):continue
        hs={(-c-a*x)/b for c,a,b in lines if b}
        for y in between(hs):
            if good((x,y)):
                result.append((x,y,x in cs,y in hs))
    return result

star=((0,1),(0,2),(0,3),(0,4))
assert affine_screen(star,(-1,-1,-1,0),((0,0,0,1),),((1,1),))==[(0,True)]
cycle=((0,1),(0,2),(1,3),(2,3))
assert not passes((-1,)*4,forms(cycle))
triplet=((0,1),(0,2),(1,2),(3,4))
patterns={(*p,-1) for p in product((1,2),repeat=3)}
for i in range(3):
    for m in (1,2):
        p=[-1]*3
        p[i]=m
        patterns.add((*p,-1))
remain={p for p in patterns if passes(p,forms(triplet))}
assert remain=={(-1,-1,1,-1),(-1,1,-1,-1),(1,-1,-1,-1)}
path=((0,1),(1,2),(2,3),(3,4))
assert not passes((-1,)*4,forms(path))
assert not affine_screen(path,(-1,-1,0,0),((0,0,1,0),(0,0,0,1)),
                         ((0,1,0),(-1,0,1)))
twopaths=((0,1),(1,2),(3,4),(4,5))
assert not passes((-1,-1,F(1,2),F(1,2)),forms(twopaths))
for k in (2,3):
    assert not affine_screen(twopaths,(-1,-1,0,0),
                             (tuple(int(k==i) for i in range(4)),),((-1,1),))
print("star, four-cycle, triangle plus edge, five-vertex path and two two-edge paths: reduced tests passed")
