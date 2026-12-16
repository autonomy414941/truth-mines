"""Independent Python verifier for the 1,6,78(80) free-auxiliary sieve.
Recomputes complete max-min closure by decreasing-level set union, not the
incremental C++ matrix update. The extra sites use strict depth comparisons.
"""
from itertools import combinations
from dataclasses import dataclass
import sys

n = 7
pairs = tuple(combinations(range(n),2))
pi = {e:q for q,e in enumerate(pairs)}
pi.update({(j,i):q for (i,j),q in tuple(pi.items())})
raw = 10**6
inf = 10**8
bad = -inf
targets = ((3,0,0),(-3,1,0))
fixed = (0,0,0,0,1,6)
def label(r):
    i,j = pairs[r]
    return f'{i}{j}'
maxlen=18
weight=()
active=()
def initialize(d6):
    global active,weight
    if not 78<=d6<1000:
        raise ValueError('the arithmetic proof requires 77 < d6 < 1000 here')
    d = (*fixed,d6)
    weight = tuple((2*raw+4*(d[i]+d[j]) if i else -raw-2*d[j]) for i,j in pairs)
    active = tuple(q for q,(i,j) in enumerate(pairs) if i or j<=3 or j==5)

def closure(entries):
    center = list(range(n))
    joint = [[i] for i in range(n)]
    depth = [bad]*len(pairs)
    for q,v in sorted(entries, key=lambda v:-v[1]):
        i,j = pairs[q]
        a,b = center[i],center[j]
        if a!=b:
            if len(joint[a])<len(joint[b]):
                a,b=b,a
            for ii in joint[b]:
                center[ii]=a
                for jj in joint[a]:
                    depth[pi[ii,jj]]=v
            joint[a]+=joint[b]
            joint[b]=[]
    return depth

def test(Z,W,mz=None,mw=None):
    AZ=closure(Z.items() if mz is None else (*Z.items(),mz))
    if any(AZ[q]>v for q,v in Z.items()):
        return
    AW=closure(W.items() if mw is None else (*W.items(),mw))
    if any(AW[q]>v for q,v in W.items()):
        return
    for q,(i,j) in enumerate(pairs):
        if i:
            split=(AZ[q]&~1)+(AW[q]&~1)
            if split>weight[q] or split==weight[q] and (AZ[q]|AW[q])&1:
                return
    return AZ,AW

@dataclass
class P:
    n:int=0
    closures:int=0
    failures:int=0
    survived:int=0

def obstruction(Z,W,AZ,AW):
    for root in sorted(Z):
        for idx,D in enumerate((Z,W)):
            L = D[root]
            for i in pairs[root]:
                ok=False
                for q in active:
                    if q==root or (q in D and D[q]!=L):
                        continue
                    other=weight[q]-L
                    if q in D:
                        Nz,Nw=Z,W
                    elif idx:
                        Nz,Nw=Z|{q:other},W|{q:L}
                    else:
                        Nz,Nw=Z|{q:L},W|{q:other}
                    for k in pairs[q]:
                        m=(pi[i,k],L+1) if i!=k else None
                        if test(Nz,Nw,m if not idx else None,m if idx else None):
                            ok=True;break
                    if ok:break
                if not ok:
                    return root,idx,i
    return None

def phases(Z,W,AZ,AW,a,b,plus,cs,qaux,sequence,zseen,wseen,p):
    p.n+=1
    if len(sequence)>=maxlen:return
    avail=[q for q in active if q not in Z]
    left=maxlen-len(sequence)
    ax=sum(not pairs[q][0] for q in avail)
    if abs(qaux)>ax:return
    counts=[min((left+1)//2,sum((j in pairs[q]) and pairs[q][0]>0 for q in avail))
            for j in (4,5,6)]
    if not any(all(abs(x-y)<=z for x,y,z in zip(cs,T,counts)) for T in targets):
        return
    for q in avail:
        i,j=pairs[q]
        C=(a if plus else weight[q]-b)
        D=(weight[q]-a if plus else b)
        terminal=(not plus and C==0)
        if not terminal and ((D in wseen) if plus else (C in zseen)):continue
        if AZ[q]>C or AW[q]>D:continue
        new_q=qaux+(0 if i else (1 if plus else -1))
        t=tuple(x+(1 if plus else -1)*int(i>0 and k in (i,j)) for x,k in zip(cs,(4,5,6)))
        if terminal and (new_q or t not in targets):continue
        Nz,Nw=Z|{q:C},W|{q:D}
        V=test(Nz,Nw)
        if not V:continue
        new=(*sequence,q)
        if terminal:
            p.closures+=1
            o=obstruction(Nz,Nw,*V)
            if o is None:
                p.survived+=1
                print('survivor',' '.join(map(label,new)),flush=True)
            else:
                root,side,i=o
                p.failures+=1
                print(' '.join(map(label,new)), 'unmatched', ('z','w')[side],
                      f'{label(root)}:{i}',flush=True)
        else:
            phases(Nz,Nw,*V,C,D,not plus,t,new_q,new,
                   zseen if plus else zseen|{C},
                   wseen|{D} if plus else wseen,p)
def main(d6):
    initialize(d6)
    e=pi[0,5]
    Z,W={e:0},{e:weight[e]}
    p=P()
    phases(Z,W,*test(Z,W),0,weight[e],False,(0,0,0),1,(e,),{0},{weight[e]},p)
    print(d6, p)
    if p.survived!=0 or p.closures==0 or p.failures!=p.closures:
        raise SystemExit(1)
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 78)
