"""Exact audit of small projected parity-law motifs for the equal-prism theorem."""
from fractions import Fraction as F
from math import comb
def edge(a,b):return min(a,b),max(a,b)
def graph(k,ell,E):
    q=[0,0,0];r={0}
    for _ in range(k-1):
        for g in E:
            if r.intersection(g):r.update(g)
    if len(r)!=k or any(sum(i in g for g in E)%2!=int(i<ell) for i in range(k)):
        raise ValueError('invalid parity motif')
    for a,b in E:q[int(a>=ell)+int(b>=ell)]+=1
    return q
def bounds(k,ell):
    return tuple(F(8,3*k)*n for n in (comb(ell,2),ell*(k-ell),comb(k-ell,2)))
def check(k,ell,states):
    b=bounds(k,ell);L=[F(0)]*3
    if sum(w for w,e in states)!=1:raise ValueError('law mass')
    for w,e in states:
        for j,n in enumerate(graph(k,ell,e)):L[j]+=w*n
    if any(c>d for c,d in zip(L,b,strict=True)):raise ValueError('class budget',k,ell,L,b)

for k,t in [(4,F(1,3)),(5,F(2,5)),(6,F(1,3)),(7,F(4,21))]:
    seq=[0,*range(2,k),1]
    P=[edge(a,b) for a,b in zip(seq,seq[1:])]
    Q=P.copy();Q.remove((2,3));Q.extend([(0,1),(0,2),(1,3)])
    check(k,2,[(1-t,P),(t,Q)])
check(6,4,[(F(2,3),[(0,4),(1,4),(0,5),(2,5),(0,3)]),
           (F(1,3),[(0,4),(4,5),(1,5),(0,2),(0,3)])])
check(7,4,[(F(1),[(0,4),(4,5),(5,1),(0,6),(6,2),(0,3)])])
for k in range(4,8):
    if F(2,k-1)>F(8,3*k):raise ValueError('cycle capacity',k)
    for ell in range(4,k+1,2):
        if (k,ell) in [(6,4),(7,4)]:continue
        B=F(8,3*k)
        a=F(2)-F(2,ell)
        for deg,n in [(2*a-2,comb(ell,2)),(a,ell*(k-ell)),(F(2),comb(k-ell,2))]:
            if n and deg/F(k-2)>B:raise ValueError('degree-tree capacity',k,ell)
# The generic inequalities reduce to k>=4 for cycles and k>=8 for trees.
if 6*4>8*(4-1) or 6*8>8*(8-2):raise ValueError('generic thresholds')
print('PASS projected parity motifs and tree bounds for every k >= 4')

def tighter(k,ell,states,B):
    L=[F(0)]*3
    if sum(w for w,e in states)!=1:raise ValueError('law mass')
    for w,e in states:
        for j,n in enumerate(graph(k,ell,e)):L[j]+=w*n
    if any(x>B*n for x,n in zip(L,(comb(ell,2),ell*(k-ell),comb(k-ell,2)),strict=True)):
        raise ValueError('weighted class bound',k,ell)

for k,b,t in [(5,F(3,16),F(1,2)),(6,F(9,56),F(3,7)),(7,F(3,22),F(4,11))]:
    B=F(8,3)*b
    seq=[0,*range(2,k),1]
    P=[edge(a,z) for a,z in zip(seq,seq[1:])]
    Q=P.copy();Q.remove((2,3));Q.extend([(0,1),(0,2),(1,3)])
    tighter(k,2,[(1-t,P),(t,Q)],B)
    if F(2,k-1)>B or 2*(k-2)*b<1:raise ValueError('weighted cycle/cut',k)
    for ell in range(4,k+1,2):
        if (k,ell) in [(6,4),(7,4)]:continue
        a=F(2)-F(2,ell)
        for deg,n in [(2*a-2,comb(ell,2)),(a,ell*(k-ell)),(F(2),comb(k-ell,2))]:
            if n and deg/F(k-2)>B:raise ValueError('weighted degree-tree edge bound',k,ell)
tighter(6,4,[(F(2,3),[(0,4),(1,4),(0,5),(2,5),(0,3)]),
             (F(1,3),[(0,4),(4,5),(1,5),(0,2),(0,3)])],F(3,7))
tighter(7,4,[(F(1),[(0,4),(4,5),(5,1),(0,6),(6,2),(0,3)])],F(4,11))
print('PASS nonuniform complete-column thresholds')
