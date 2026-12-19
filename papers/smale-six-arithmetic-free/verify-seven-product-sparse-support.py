"""Tropical Cayley--Menger filter for variable seven-product coordinates."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,permutations
E=list(combinations(range(6),2))
V4=list(combinations(range(6),4))
P=[]
for v in V4:
    expo=Counter()
    for p in permutations(range(5)):
        if any(i==j for i,j in enumerate(p)):continue
        neg=sum(p[i]>p[j] for i,j in combinations(range(5),2))%2
        m=tuple(sorted(E.index(tuple(sorted((v[i-1],v[j-1]))))
                       for i,j in enumerate(p) if i and j))
        expo[m] += 1 if not neg else -1
    P.append(tuple(m for m,k in expo.items() if k))
assert all(len(q)==22 for q in P)

def b_inverse7(e,f):
    return 14*(e==f)+4-7*len(set(e)&set(f))

def terms(support):
    return [tuple(tuple(sum(b_inverse7(E[e],f) for e in m)
                         for f in support) for m in terms)
            for terms in P]

def passes(p,T):
    for ts in T:
        vals=[sum(a*b for a,b in zip(t,p)) for t in ts]
        if vals.count(min(vals))==1:return False
    return True

for support in [((0,1),),((0,1),(0,2)),((0,1),(2,3))]:
    T=terms(support)
    if len(support)==1:
        survivors=[p for p in [(-1,),(1,)] if passes(p,T)]
        assert survivors==[(1,)]
        print(support,survivors)
        continue
    ans=[]
    for a in [-1,1]:
        bounds=sorted({Fraction(a*(x[0]-y[0]),y[1]-x[1])
                       for ts in T for x,y in combinations(ts,2) if x[1]!=y[1]})
        reps=sorted(set(bounds+[bounds[0]-1,bounds[-1]+1]
                          +[(a+b)/2 for a,b in zip(bounds,bounds[1:])]))
        for b in reps:
            if passes((a,b),T):
                ans.append((a,b,'boundary' if b in bounds else 'interval'))
    for b in [-1,1]:
        if passes((0,b),T):ans.append((0,b,'vertical'))
    assert all(a>=0 and b>=0 for a,b,_ in ans)
    print(support, "no negative ray; sampled",len(ans),"passing cells")

from functools import reduce
from math import gcd, lcm

def between(values):
    v=sorted(set(values))
    return (v+[v[0]-1,v[-1]+1]+[(a+b)/2 for a,b in zip(v,v[1:])]
            if v else [Fraction(0)])

def normal_line(L):
    L=tuple(L)
    d=reduce(gcd,L)
    if not d:return None
    if next(a for a in L if a)<0:d=-d
    return tuple(a//d for a in L)

def candidate_negative(support,first):
    """Exact vertical arrangement for p[first]=-1 in three dimensions."""
    coords=[first]+[j for j in range(3) if j!=first]
    T=terms([support[j] for j in coords])
    # Forms in x,y with p0=-1; keep distinct monomials for min multiplicity.
    lines={normal_line((-u[0]+v[0],u[1]-v[1],u[2]-v[2]))
           for ts in T for u,v in combinations(ts,2)}
    lines.discard(None)
    relevant=[line for line in lines if line[1] or line[2]]
    crossings=[]
    for c,a,b in relevant:
        if b==0:crossings.append(Fraction(-c,a))
    for (c,a,b),(d,e,f) in combinations(relevant,2):
        den=a*f-b*e
        if den:crossings.append(Fraction(b*d-c*f,den))
    n=0; ans=[]
    for x in between(crossings):
        ylines=[(-c-a*x)/b for c,a,b in relevant if b]
        ys=between(ylines)
        for y in ys:
            d=lcm(x.denominator,y.denominator)
            xx,yy=int(x*d),int(y*d)
            n+=1
            for ts in T:
                vals=[-a*d+b*xx+c*yy for a,b,c in ts]
                if vals.count(min(vals))==1:break
            else:
                ans.append((x,y,x in crossings,y in ylines))
    return ans,n

if __name__=='__main__':
    reps=[(0,1,2),(0,1,5),(0,1,6),(0,1,12),(0,9,14)]
    covered=set()
    for mask in reps:
        support=tuple(E[i] for i in mask)
        orb={frozenset(tuple(sorted((p[i],p[j]))) for i,j in support)
             for p in permutations(range(6))}
        assert not covered&orb
        covered|=orb
        # The matching is excluded by the exact four-point ratio lemma.
        if mask==(0,9,14):continue
        for first in range(3):
            witness,n=candidate_negative(support,first)
            expected=[(-1,-1,True,True)] if mask==(0,1,2) else []
            assert witness==expected
            print(mask,first,witness,n,flush=True)
    assert covered=={frozenset(s) for s in combinations(E,3)}
