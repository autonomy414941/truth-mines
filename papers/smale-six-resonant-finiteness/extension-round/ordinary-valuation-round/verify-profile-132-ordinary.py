"""Independent exact ordinary-cycle proof, using affine lex valuation depths.

At any fixed primary place the second values are N+a_i. We retain
(primary, coefficient of N, constant, strictness) without numerical
sentinels for the significance of N. The proof note bounds the constant
parts, transferring every comparison to all N >= 2048.
"""
from itertools import combinations
from collections import Counter

n=7
all_pairs=list(combinations(range(n),2))
ix={p:j for j,p in enumerate(all_pairs)}
ix.update({(b,a):i for (a,b),i in list(ix.items())})
D=[(0,0)]*4+[(0,132),(0,133),(0,144)]
W=[(-1,-D[j][0],-D[j][1],0) if i==0
   else (2,2*(D[i][0]+D[j][0]),2*(D[i][1]+D[j][1]),0)
   for i,j in all_pairs]
ordinary=[i for i,p in enumerate(all_pairs) if p[0]>0]
admissible=[i for i,p in enumerate(all_pairs) if p[0]>0 or p[1]<=3]
ZERO=(0,0,0,0)
LO=(-1000,0,0,0)
HI=(1000,0,0,0)
steps=[(ix[i,k],ix[k,j],q)
       for k in range(n) for q,(i,j) in enumerate(all_pairs)
       if k!=i and k!=j]
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def close(B,i,j,lb):
    B=list(B)
    if i!=j:
        u=ix[i,j]
        if B[u]>=lb:return tuple(B)
        B[u]=lb
        for a,b,c in steps:
            B[c]=max(B[c],min(B[a],B[b]))
    return tuple(B)
def violates(Z,Ww,Ez,Ew):
    for j,(a,b,e,f) in enumerate(zip(Z,Ww,Ez,Ew)):
        if a>e or b>f:return True
        if j in ordinary and a!=LO and b!=LO:
            w=(a[0]+b[0],a[1]+b[1],a[2]+b[2],max(a[3],b[3]))
            if w>W[j]:return True
        elif j not in ordinary and e!=HI and f!=HI:
            w=(e[0]+f[0],e[1]+f[1],e[2]+f[2],0)
            if w<W[j]:return True
    return False
def extend(state,e,z,w):
    A,B,E,F=state
    if A[e]>z or B[e]>w:return None
    i,j=all_pairs[e]
    EE=list(E); FF=list(F); EE[e]=z;FF[e]=w
    ans=(close(A,i,j,z),close(B,i,j,w),tuple(EE),tuple(FF))
    return None if violates(*ans) else ans
def contains(B,a,b,L):
    return a==b or B[ix[a,b]]>L
def choices(state,mask,side,e,i,L):
    for f in admissible:
        if f==e:continue
        if f in mask:
            if state[2+side][f]!=L:continue
            res=state
        else:
            O=sub(W[f],L)
            res=extend(state,f,L,O) if side==0 else extend(state,f,O,L)
            if res is None:continue
        for j in all_pairs[f]:
            tmp=list(res)
            tmp[side]=close(tmp[side],i,j,(*L[:3],1))
            if not violates(*tmp):yield tuple(tmp),mask|{f}
def missing(state,mask):
    for side in (0,1):
        B=state[side]; E=state[2+side]
        for e in sorted(mask):
            for i in all_pairs[e]:
                L=E[e]
                if not any(f!=e and E[f]==L and
                           any(contains(B,i,j,L) for j in all_pairs[f])
                           for f in mask):
                    yield side,e,i,L
recurse=0
def complete(state,mask):
    global recurse
    recurse+=1
    best=None
    for absent in missing(state,mask):
        options=list(choices(state,mask,*absent))
        if not options:return False
        if best is None or len(options)<len(best):best=options
    if best is None:return True
    return any(complete(r,m) for r,m in best)
counts=Counter(); local=Counter(); prefixes=0
def dfs(first,state,mask,Z,Ws,go):
    global prefixes
    prefixes+=1
    n=len(mask)
    if n>=14:return
    plus=n%2==0
    for e in ordinary:
        if e<=first or e in mask:continue
        if plus:z,w=Z[-1],sub(W[e],Z[-1])
        else:z,w=sub(W[e],Ws[-1]),Ws[-1]
        terminal=not plus and z==ZERO
        if terminal and not (go or all_pairs[e][1]>=4):continue
        if plus and w in Ws:continue
        if not plus and not terminal and z in Z:continue
        r=extend(state,e,z,w)
        if r is None:continue
        m=mask|{e}
        if terminal:
            counts[n+1]+=1
            if all(any(choices(r,m,*a)) for a in missing(r,m)):local[n+1]+=1
            assert not complete(r,m),(first,sorted(m),Z,Ws)
        elif plus:dfs(first,r,m,Z,Ws+[w],go or all_pairs[e][1]>=4)
        else:dfs(first,r,m,Z+[z],Ws,go or all_pairs[e][1]>=4)
if __name__=='__main__':
    for e in ordinary:
        base=((LO,)*21,(LO,)*21,(HI,)*21,(HI,)*21)
        dfs(e,extend(base,e,ZERO,W[e]),{e},[ZERO],[W[e]],all_pairs[e][1]>=4)
    print('prefixes',prefixes,'site refinements',recurse)
    print('depth cycles',sorted(counts.items()),'local cycles',sorted(local.items()))
    assert counts=={6:60,8:12} and local==counts
    print('all ordinary cycles involving a free label excluded')
