from math import comb
from pivot_lift_hasse_dd import HasseDDRing
from collections import Counter
R=HasseDDRing(1,1,(1,0,1));Z=(0,0);O=(1,0)
settings={}
for l in open('mult7-m2-exception-shallow.in'):
 M,n,*x=map(int,l.split());ks=x[:n];alpha=x[n:2*n];beta=x[2*n:3*n];gamma=x[3*n:]
 A=[0]*20
 for k in range(18,1,-1):
  if k<7 or M>>(k-7)&1:A[k]=(-comb(20,k)//19-sum(comb(j,k)*A[j] for j in range(k+1,19)))%19
 g2=(comb(20,9)//19+sum(comb(j,9)*A[j] for j in range(9,19)))%19
 settings[M]=(ks,alpha,beta,gamma,g2)
C=Counter()
for l in open('mult7-m2-exception-candidates.out'):
 M,B,n,*v=map(int,l.split())
 if B:continue
 ks,alpha,beta,gamma,g2=settings[M];X=[(x%19,x//19) for x in v[n:]];b=X[ks.index(8)]
 d=[]
 for x in X:
  r=R.fadd(x,O,-1);q=R.fadd(R.fadd(x,O),b,-9)
  d.append(R.fadd(Z,R.fmul(x,R.fmul(r,q)),-g2*pow(12,-1,19)))
 def lin(c):
  w=Z
  for x,a in zip(d,c):w=R.fadd(w,x,a)
  return w
 u,v0,w=map(lin,[alpha,beta,gamma])
 if u!=Z or w!=Z:C[(M,'first jet reject')]+=1
 elif v0!=Z:
  C[(M,'rho=2/21')]+=1;print('tie',M,ks,X,v0)
 else:
  C[(M,'higher')]+=1;print('higher',M,ks,X)
print(dict(C))

