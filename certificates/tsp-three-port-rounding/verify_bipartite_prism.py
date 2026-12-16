"""Audit the finite projected parity motifs for balanced bipartite prisms."""
from itertools import product
from fractions import Fraction as F
from sys import argv
E=list(product(range(3),range(3,6)))
laws={
(0,0):[('1','110101011')],
(0,2):[('1/9','101011002'),('8/9','200101011')],
(2,2):[('13/27','201001110'),('1/9','111001002'),('8/27','210001101'),('1/9','100100112')],
(1,1):[('17/54','010101011'),('13/54','021200101'),('2/9','100211011'),('2/9','120011011')],
(1,3):[('2/9','100220011'),('7/9','100110101')],
(3,3):[('1','111100100')],
}
if argv[1:] == ['--test-bad-motif']:
    laws[(0,0)] = [('1','000000000')]
elif argv[1:]:
    raise SystemExit('unknown argument')
if laws.keys()!={(a,b) for a in range(4) for b in range(a,4) if (a+b)%2==0}:
    raise ValueError('type coverage')
for (a,b),L in laws.items():
    O=set(range(a))|set(range(3,3+b))
    c=[2*int(i in O)+int(j in O) for i,j in E]
    q=[F(0)]*4
    for w,s in L:
        w=F(w);v=list(map(int,s));R={0}
        for _ in range(5):
            for e,m in zip(E,v,strict=True):
                if m and R.intersection(e):R.update(e)
        if len(R)!=6 or any(sum(m for e,m in zip(E,v,strict=True) if i in e)%2!=(i in O) for i in range(6)):
            raise ValueError('motif parity/connectivity')
        for k,m in zip(c,v,strict=True):q[k]+=w*m
    if sum(F(w) for w,s in L)!=1 or any(x>F(20,27)*c.count(i) for i,x in enumerate(q)):
        raise ValueError('class cap')
if F(2)*F(11,36)-F(11,36)**2+F(1,16)!=F(47,81) or F(47,81)>F(7,12):
    raise ValueError('r=4 bound')
for r in range(5,80):
    if F(2,r-1)-F(1,(r-1)**2)+F(1,r*r)>F(4*(2*r-1),3*r*r):
        raise ValueError('balanced bound')
for r in range(4,80):
    if F(2,r-1)>F(8,3*r):raise ValueError('unbalanced bound')
print('PASS exact bipartite prism motifs and projected edge caps')
E2=list(product(range(2),range(2,4)))
for a,b,s in [(0,0,'1111'),(0,2,'1120'),(2,2,'1201'),(1,1,'0111')]:
    O=set(range(a))|set(range(2,2+b));q=list(map(int,s));R={0}
    for _ in range(3):
        for e,m in zip(E2,q,strict=True):
            if m and R.intersection(e):R.update(e)
    if len(R)!=4 or any(sum(m for e,m in zip(E2,q) if j in e)%2!=(j in O) for j in range(4)):
        raise ValueError('four-cycle motif')
    c=[2*int(i in O)+int(j in O) for i,j in E2]
    for j in range(4):
        if sum(m for k,m in zip(c,q) if k==j)>c.count(j):raise ValueError('four-cycle cap')
print('PASS four-cycle projected parity laws')
