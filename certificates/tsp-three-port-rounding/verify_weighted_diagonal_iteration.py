"""Exact replay of a tenth-integral diagonal-split seed and its descendants."""
from collections import defaultdict
from fractions import Fraction as F

def edge(a,b):return min(a,b),max(a,b)
E=[(0,3),(0,5),(1,6),(1,9),(2,6),(2,7),(3,5),(3,8),(4,7),(4,10),(6,8),(6,10),(7,9)]
Y=dict(zip(E,(F(i,10) for i in (1,9,2,8,4,6,1,8,2,8,2,2,2)),strict=True))
U=[(3,4),(5,6),(7,8),(9,10)]
L=[(0,'02100102021002212',1),(1,'01200102021002112',1),(0,'02011001011001221',1),
   (1,'01110101010001111',1),(2,'01011101010001111',5),(0,'02010100200212222',1),
   (1,'01020101011011121',1),(0,'02011002020102221',1),(1,'01020101010101112',1),
   (1,'10021010200022122',1),(0,'11010111010001211',1)]
law=[(z,dict(zip(E+U,map(int,row),strict=True)),F(w,15)) for z,row,w in L]
groups=({(3,8)},{(4,10)})
stem=(3,4); a=F(1,5)

def check(n,Y,U,law):
    G=Y|dict.fromkeys(U,F(1))
    if set(Y)&set(U) or not all(0<w<1 for w in Y.values()):raise ValueError('support')
    for v in range(n):
        if sum(w for e,w in Y.items() if v in e)!=1:raise ValueError('degree')
    for mask in range(1,1<<len(U)):
        R={v for j,e in enumerate(U) if mask>>j&1 for v in e}
        if sum(w for (i,j),w in Y.items() if (i in R)!=(j in R))<2:raise ValueError('cut')
    mode=defaultdict(F);load=defaultdict(F)
    for z,q,w in law:
        mode[z]+=w
        if min(q[e] for e in U)<1 or q.keys()!=G.keys():raise ValueError('state support')
        R={0}
        for _ in range(n):
            for e,m in q.items():
                if m and R.intersection(e):R.update(e)
        if len(R)!=n or any(sum(m for e,m in q.items() if v in e)%2!=(v<3 and v!=z) for v in range(n)):
            raise ValueError('connected parity')
        for e,m in q.items():load[e]+=w*m
    if mode!={i:F(1,3) for i in range(3)} or any(load[e]>F(4,3)*w for e,w in G.items()):
        raise ValueError('law budget')

for d in range(5):
    n=11+2*d
    check(n,Y,U,law)
    if d==1:
        def pure(v):return sorted(w for e,w in Y.items() if v in e)==[F(1,2),F(1,2)]
        if any(pure(x) and pure(y) for x,y in U):raise ValueError('inverse one-slot insertion')
        if F(1,5) not in Y.values() or F(4,5) not in Y.values():raise ValueError('asymmetric cells')
    if d==4:break
    u,v=stem; A0,A1,B0,B1=u,n,v,n+1
    I,J=groups
    if sum(Y[e] for e in I)!=1-a or sum(Y[e] for e in J)!=1-a:raise ValueError('group weights')
    M={}
    for e in Y:
        x,y=e
        if u in e:M[e]=edge(A0 if e in I else A1,x+y-u)
        elif v in e:M[e]=edge(B0 if e in J else B1,x+y-v)
        else:M[e]=e
    g0,g1=edge(A0,B0),edge(A1,B1)
    A,B=edge(A0,A1),edge(B0,B1)
    rest=[e for e in U if e!=stem]
    ynew={M[e]:w for e,w in Y.items()}|{g0:a,g1:1-a}
    states=[]
    if sum(w for z,q,w in law if q[stem]==2)!=F(1,3):raise ValueError('saturation')
    for z,q,w in law:
        s=q[stem]
        if s not in (1,2) or any(sum(q[e] for e in T)%2!=s%2 for T in (I,J)):
            raise ValueError('persistent parity invariant')
        choices=[(0,F(1))] if s==1 else [(0,1-2*a),(2,2*a)]
        for t,p in choices:
            if not p:continue
            h={M[e]:q[e] for e in Y}|{e:q[e] for e in rest}
            h.update({g0:t,g1:s-t,A:s,B:s})
            states.append((z,h,w*p))
    Y,U,law=ynew,rest+[A,B],states
    stem=A;groups=({M[e] for e in I},{g1})
print('PASS repeated non-half diagonal expansions at odd sizes 11 through 19')
