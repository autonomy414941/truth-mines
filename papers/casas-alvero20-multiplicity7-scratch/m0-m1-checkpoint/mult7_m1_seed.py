from math import comb
from collections import Counter
from weighted_pivot import initial_forms
P=7
D=11
C=Counter();rows=[]
for M in range(4096):
 A=[0]*20
 for k in range(18,1,-1):
  if k<P or M>>(k-P)&1:A[k]=(-comb(20,k)//19-sum(comb(j,k)*A[j] for j in range(k+1,19)))%19
 H=(1+sum((j-1)*A[j] for j in range(2,19)))%19
 g=[(comb(20,k)//19+sum(comb(j,k)*A[j] for j in range(k,19)))%19 for k in range(P,19)]
 if H or g[0] or not g[1]:continue
 if not M%2:print('exception',M,file=__import__('sys').stderr);continue
 ks=[k for k in range(P,19) if M>>(k-P)&1];n=len(ks);U={k:i for i,k in enumerate(ks)}
 h,E=initial_forms(M,U,[1]*(n+1),D,D+2,P)
 alpha=[0]*n;beta=[0]*n
 for (w,v,e),a in h.items():
  if w<D+1:raise AssertionError
  if w==D+1:
   assert v==1 and sum(e)==1 and not e[-1]
   alpha[e.index(1)]=a
 for (w,v,e),a in E.items():
  if w<D+1:raise AssertionError
  if w==D+1 and v==1 and sum(e)==1 and not e[-1]:beta[e.index(1)]=a
 rows.append((M,g[1],n,ks,alpha,beta))
print(len(rows));assert len(rows)==67
for M,G,n,ks,a,b in rows:print(M,G,n,*ks,*a,*b)

