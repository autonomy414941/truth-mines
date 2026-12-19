"""Finite outer-DD projections controlling the short inner chart."""
from math import comb
from itertools import product
from pivot_lift_hasse_dd import HasseDDRing
F=HasseDDRing(1,1,(1,0,1),precision=8);z=(0,0);o=(1,0)
def c(x):return (x%19,0)
def a(x,y):return F.fadd(x,y)
def s(x,i):return F.fadd(z,x,i)
def sub(x,y):return F.fadd(x,y,-1)
m=F.fmul
def sq(x):return (0,next(y for y in range(19) if -y*y%19==x%19))
def J(x):return [x,z,z]
def Z(x):return [z,x,z]
O=J(o);N=J(z)
def add(x,y):return [a(u,v) for u,v in zip(x,y)]
def sc(x,k):return [s(u,k) for u in x]
def sumf(seq):return __import__('functools').reduce(a,seq,z)
def sump(seq):return __import__('functools').reduce(add,seq,N)
def mul(x,y):return [sumf(m(x[i],y[j-i]) for i in range(j+1)) for j in range(3)]
def power(x,k):return O if k==0 else mul(x,power(x,k-1))
def ev(q,x):return sump(mul(v,power(x,i)) for i,v in enumerate(q))
def hs(q,x):return sump(sc(mul(q[i],power(x,i-1)),comb(8+i,8)-1) for i in range(1,12))
def dd(q,x,y):return sump(mul(q[i],sump(mul(power(x,j),power(y,i-j-1)) for j in range(i))) for i in range(1,12))
def coeff(b,u,e,f,D):
 q=[N for _ in range(12)];q[11]=J(c(2));q[6]=O
 for i,r in [(5,f),(4,e),(3,None),(2,u),(1,b)]:
  r=D if r is None else Z(r)
  q[i]=sump(sc(mul(q[j],power(r,j-i)),-comb(8+j,8+i)) for j in range(i+1,12))
 return q
def solve(b,u,e,f):
 A=O[:];D=O[:]
 for i in [1,2]:
  D[i]=s(ev(coeff(b,u,e,f,D),D)[i],-2)
  A[i]=s(hs(coeff(b,u,e,f,D),A)[i],-13)
 return A,D,dd(coeff(b,u,e,f,D),A,D)
Bs=[(z,z,(o,c(7),c(11))),
    (o,z,(o,s(a(c(-1),sq(-11)),10),s(sub(c(-1),sq(-11)),10))),
    (o,o,(o,s(a(c(10),sq(72)),10),s(sub(c(10),sq(72)),10))),
    (z,o,(o,c(9)))]
for j in (1,-1):
 b=s(a(c(-5),s(sq(145),j)),16);Bs.append((b,o,(b,o,sub(c(10),b))))
expected=[3,1,3,1,1,1]
for (b,u,P),n in zip(Bs,expected):
 out=[]
 for e,g in product((z,*P),repeat=2):
  q=s(m(sub(g,u),sub(g,u)),7);q=a(q,s(m(sub(e,u),sub(e,u)),-5))
  if q==z:continue
  X=s(F.finv(q),-1);A,D,Dd=solve(b,u,e,u)
  if A[2]==D[2] or a(c(2),m(Dd[2],X))==z:out.append((e,g,X,A[2],D[2],Dd[2]))
 assert len(out)==n
 print(b,u,out)
for e,A2,D2,Dd in [(0,8,5,4),(1,11,12,1),(9,9,1,3)]:
 A,D,Q=solve(z,o,c(e),o);assert (A[2],D[2],Q[2])==(c(A2),c(D2),c(Dd))
print('short DD witness table checked')

