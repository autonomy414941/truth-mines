"""Exact nine-slot sixth-integral vertex and minimum equal-weight replay."""
from fractions import Fraction as F
P={0,1,2}; U={(3,4),(5,6),(7,8)}
Y={(0,6):1,(0,7):5,(1,4):2,(1,5):4,(2,4):2,(2,8):4,(3,6):4,(3,8):2,(4,5):2,(6,7):1}
H=Y|{e:6 for e in sorted(U)}
S=[(0,'0210012100122',1),(1,'0111100001212',1),(1,'1011010100112',1),
   (1,'0102102100121',1),(2,'0101020110121',1),(0,'1101010020211',1),
   (0,'0210010011211',1),(2,'0101111000111',2)]
D=[[int(i in e) for e in Y] for i in range(9)]
if any(sum(w for e,w in H.items() if i in e)!=(6 if i in P else 12) for i in range(9)):
    raise ValueError('degree')
for mask in range(1,511):
    cut=lambda e: ((mask>>e[0])^(mask>>e[1]))&1
    w=sum(v*cut(e) for e,v in H.items())
    b=6 if 0<mask&7<7 else 12
    if w<b:raise ValueError('cut',mask,w,b)
    if w==b:D.append([cut(e) for e in Y])
D=[[F(w) for w in row] for row in D]
rank=0
for j in range(len(Y)):
    a=next((i for i in range(rank,len(D)) if D[i][j]),None)
    if a is None:continue
    D[a],D[rank]=D[rank],D[a]
    for i in range(rank+1,len(D)):
        z=D[i][j]/D[rank][j]
        D[i]=[b-z*c for b,c in zip(D[i],D[rank])]
    rank+=1
if rank!=10:raise ValueError('rank',rank)
if any(sum(w for z,q,w in S if z==p)!=3 for p in P):raise ValueError('mode weights')
counts={e:0 for e in H}
for z,s,w in S:
    q=dict(zip(H,map(int,s),strict=True));R={0}
    for _ in range(9):
        for e,m in q.items():
            if m and R.intersection(e):R.update(e)
    if len(R)!=9: raise ValueError('connectedness')
    for i in range(9):
        if sum(v for e,v in q.items() if i in e)%2!=(i in P-{z}):raise ValueError('parity')
    for e,m in q.items():counts[e]+=w*(2-m%2 if e in U else m)
if any(counts[e]>2*H[e] for e in H):raise ValueError('cap',counts)
if counts[0,6]!=2:raise ValueError('port marginal')
print('PASS: extreme rank 10, all cuts and robust nine-state certificate')
