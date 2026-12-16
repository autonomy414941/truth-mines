"""Exact realizable boundary law excluding connected ternary-prism lifting."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

E=[(0,2),(0,3),(0,7),(1,5),(1,8),(2,3),(3,6),(4,6),(4,10),(5,8),(5,9),(6,10),(7,9)]
Y=dict(zip(E,(F(i,6) for i in (3,1,2,2,4,3,2,2,4,2,2,2,4)),strict=True))
U=[(3,4),(5,6),(7,8),(9,10)]
L=[(0,'11001002100011211',1),(0,'10101010101021111',2),(1,'01011101100012111',1),
   (2,'10001111101112112',1),(2,'10010100110011211',1),(2,'10001110011102221',1),
   (1,'00120100110101112',1),(1,'00102100110101112',1)]
def point(n,Y,U):
    if any(not 0<w<1 for w in Y.values()) or set(Y)&set(U):raise ValueError('support')
    if any(sum(w for e,w in Y.items() if v in e)!=1 for v in range(n)):raise ValueError('degree')
    for mask in range(1,1<<len(U)):
        W={v for j,e in enumerate(U) if mask>>j&1 for v in e}
        if sum(w for (a,b),w in Y.items() if (a in W)!=(b in W))<2:raise ValueError('union cut')
point(11,Y,U)
G=E+U;mode=Counter();load=Counter()
for z,s,w in L:
    q=dict(zip(G,map(int,s),strict=True));R={0}
    if min(q[e] for e in U)<1:raise ValueError('units')
    for _ in range(11):
        for e,m in q.items():
            if m and R.intersection(e):R.update(e)
    if len(R)!=11 or any(sum(m for e,m in q.items() if v in e)%2!=(v<3 and v!=z) for v in range(11)):
        raise ValueError('law connectivity or parity')
    if (q[5,9]+q[3,6])%2:raise ValueError('synchronization')
    mode[z]+=w
    for e,m in q.items():load[e]+=w*m
if mode!={0:3,1:3,2:3} or any(load[e]>12*w for e,w in (Y|dict.fromkeys(U,1)).items()):
    raise ValueError('law budget')
M={(1,5):(1,11),(5,8):(8,12),(4,6):(4,13),(6,10):(10,14)}
Z={M.get(e,e):w for e,w in Y.items()}
H=list(combinations((5,11,12),2))+list(combinations((6,13,14),2))
Z.update(dict.fromkeys(H,F(1,3)))
V=[(3,4),(7,8),(9,10),(5,6),(11,13),(12,14)]
point(15,Z,V)
q=sum(Z[e] for e in H if 5 in e or 6 in e)
if q!=F(4,3) or F(4,3)*q>=2:raise ValueError('unexpected cut budget')
print('PASS actual ternary prism obstructs fixed connected-interior lifting')
