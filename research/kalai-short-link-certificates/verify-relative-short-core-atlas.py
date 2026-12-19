#!/usr/bin/env python3
"""Finite support atlas for a short essential cycle in a simplicial 3-manifold."""
import argparse
import itertools
import json

def lowbit(x): return x & -x

def bits(x):
    while x:
        b = lowbit(x)
        yield b
        x ^= b

def cycles(n):
    def go(tets, maxbit, first_missing):
        if len(tets) == n:
            if first_missing==15:yield tets
            return
        t = tets[-1]
        final = len(tets) == n-1
        possible = (maxbit << 2)-1
        for gone in bits(t):
            Seen = first_missing
            if gone<16 and not (first_missing & gone):
                if gone != lowbit(15^first_missing): continue
                Seen |= gone
            for fresh in bits(possible & ~t):
                u=t ^ gone ^ fresh
                if all((u&s).bit_count()==3 if i==0 and final
                       else (u&s).bit_count()<=2 for i,s in enumerate(tets[:-1])):
                    yield from go(tets+(u,), max(maxbit,fresh), Seen)
    yield from go((15,),8,0)

def supports(tets):
    N = max(tets).bit_length()
    return tuple(sorted(sum(1<<i for i,t in enumerate(tets) if t>>v&1)
                        for v in range(N)))

def permute_mask(s, n, k, d):
    return sum(1<<((i*d+k)%n) for i in range(n) if s>>i&1)

def patterns(n):
    accepted = set()
    unique = []
    for tets in cycles(n):
        sig=supports(tets)
        if sig in accepted: continue
        accepted.update(tuple(sorted(permute_mask(v,n,k,d) for v in sig))
                        for k in range(n) for d in (-1,1))
        unique.append(tets)
    return unique

def add(B,x):
    while x:
        i=x.bit_length()-1
        if i not in B:
            B[i]=x
            return True
        x^=B[i]
    return False

def mask_orbit(mask,n,k,d):
    return tuple(sorted(permute_mask(x,n,k,d) for x in mask))

def atlas(tets):
    n=len(tets)
    vs=tuple(bits((1<<max(tets).bit_length())-1))
    E={p : 1<<i for i,p in enumerate(itertools.combinations(vs,2))}
    def edge(a,b):
        return E[tuple(sorted((a,b)))] if a!=b else 0
    def facets(H): return tuple(itertools.combinations(tuple(bits(H)),3))
    def face(S):
        a,b,c=S
        return edge(a,b)^edge(a,c)^edge(b,c)
    B={}
    for t in tets:
        for F in facets(t):add(B,face(F))
    marks=[lowbit(tets[i]&tets[(i+1)%n]) for i in range(n)]
    target=0
    for a,b in zip(marks,marks[1:]+marks[:1]):target^=edge(a,b)
    if not add(B.copy(),target):return None
    # Externally attachable tets that touch >=2 core tets use four core vertices.
    # A trial has every affected simplex face closed, and can still carry an
    # ambient class in which the marked loop is nonzero.
    Fct={}
    for t in tets:
        for T in facets(t):Fct[T]=1+Fct.get(T,0)
    keep=set()
    for s in itertools.combinations(vs,4):
        H=sum(s)
        if H in tets:continue
        contact=sum(1<<i for i,t in enumerate(tets) if (t&H).bit_count()==3)
        if contact.bit_count()<2:continue
        row=B.copy()
        trial=list(facets(H))
        if any(Fct.get(f,0)>=2 for f in trial):continue
        for f in trial:add(row,face(f))
        if add(row,target):keep.add(contact)
    return tuple(sorted(keep))

def all_masks(n):
    pp=patterns(n)
    table=[]
    union=set()
    for t in pp:
        A=atlas(t)
        if A is None:continue
        table.extend([list(mask_orbit(A,n,k,d)) for k in range(n) for d in(-1,1)])
        for T in table[-2*n:]:union.update(T)
    # Dominance: a shape with a superset of independently permitted masks
    # is always at least as permissive for these neighborhood tests.
    A0={frozenset(a) for a in table}
    maximal=sorted(tuple(sorted(a)) for a in A0 if not any(a<b for b in A0))
    return dict(length=n,patterns=len(pp),essential_patterns=len(table)//(2*n),outside_union=sorted(union),
                maximal=maximal)


def oriented_sigs(n):
    return sorted(set(tuple(sorted(permute_mask(v,n,k,d) for v in supports(t)))
        for t in patterns(n) if atlas(t) is not None
        for k in range(n) for d in (-1,1)))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--max-length',type=int,default=10)
    a=p.parse_args()
    assert 8 <= a.max_length <= 10
    atlas_data=[all_masks(n) for n in range(3,a.max_length+1)]
    print(json.dumps({"tables":atlas_data,"shapes8":oriented_sigs(8),"shapes9":oriented_sigs(9)}))
