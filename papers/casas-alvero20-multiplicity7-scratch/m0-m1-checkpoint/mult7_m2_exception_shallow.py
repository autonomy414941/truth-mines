from weighted_pivot import initial_forms
from math import comb
for M in (3106,3114):
 P=7;A=[0]*20
 for k in range(18,1,-1):
  if k<P or M>>(k-P)&1:A[k]=(-comb(20,k)//19-sum(comb(j,k)*A[j] for j in range(k+1,19)))%19
 G2=(comb(20,9)//19+sum(comb(j,9)*A[j] for j in range(9,19)))%19
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks);K={k:i for i,k in enumerate(ks)}
 H,Q=initial_forms(M,K,[1]*(n+1),11,14,7);aa=[];be=[];ga=[]
 for i in range(n):
  x=tuple(int(j==i) for j in range(n+1))
  aa.append(H.get((12,1,x),0));be.append(Q.get((12,1,x),0))
  e=x[:-1]+(1,)
  ga.append((Q.get((13,1,e),0)+(9*G2 if ks[i]==8 else 0))%19)
 print(M,n,*ks,*aa,*be,*ga)

