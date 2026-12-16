"""Explicit asymmetric, all-positive two-by-two fixed-law obstruction."""
from collections import Counter
from fractions import Fraction as F

U=[(3,4),(5,6),(7,8),(9,10)]
E=[(0,3),(0,5),(0,7),(1,8),(1,9),(2,6),(2,10),(3,5),(4,6),(4,7),(4,9),(6,10),(8,10)]
Y=dict(zip(E,(F(q,10) for q in [1,1,8,7,3,6,4,9,1,2,7,3,3]),strict=True))
L=[(1,'00120012011002221',1),(1,'00111100101002212',1),(0,'01110010101002111',1),
   (0,'10110012001001211',1),(0,'00210012002012222',1),(0,'10110101000202112',1),
   (0,'01110011001001211',1),(1,'00111101001001112',2),(2,'00110111001021111',2),
   (2,'00101201010101121',3),(1,'00120011001111111',1)]
def check_point(n,W,V):
    if set(W)&set(V):raise ValueError('diagonal pair overlap')
    if any(sum(w for e,w in W.items() if v in e)!=1 for v in range(n)):raise ValueError('degrees')
    for k in range(1,1<<len(V)):
        A={v for j,e in enumerate(V) if k>>j&1 for v in e}
        if sum(w for (a,b),w in W.items() if (a in A)!=(b in A))<2:raise ValueError('union cut')
check_point(11,Y,U)
G=E+U
mode=Counter(); load=Counter(); d=0
for z,row,w in L:
    q=dict(zip(G,map(int,row),strict=True))
    if min(q[e] for e in U)<1:raise ValueError('unit missing')
    R={0}
    for _ in range(11):
        for e,k in q.items():
            if k and R.intersection(e):R.update(e)
    if len(R)!=11 or any(sum(k for e,k in q.items() if v in e)%2!=(v<3 and v!=z) for v in range(11)):
        raise ValueError('state connectivity or parity')
    mode[z]+=w
    for e,k in q.items():load[e]+=w*k
    if (q[1,9]+q[2,10])%2:d+=w
if mode!={i:5 for i in range(3)} or any(load[e]>20*w for e,w in (Y|dict.fromkeys(U,1)).items()):
    raise ValueError('state law')
P={(9,10):F(23,40),(9,12):F(1,8),(10,11):F(1,40),(11,12):F(11,40)}
W={tuple(sorted((11 if a==9 else 12 if a==10 else a,
                 11 if b==9 and (a,b)!=(1,9) else 12 if b==10 and (a,b)!=(2,10) else b))):w
   for (a,b),w in Y.items()}|P
check_point(13,W,U[:3]+[(9,11),(10,12)])
q=P[9,12]+P[10,11]
if F(d,15)!=F(14,15) or F(d,15)<=F(2,3)+F(4,3)*q:raise ValueError('no parity obstruction')
print('PASS asymmetric positive bundle obstructs fixed exterior law')
