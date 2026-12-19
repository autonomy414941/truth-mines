s=open('mult7_m1_fields.cpp').read().replace('int d=20','int d=10').replace('fq_nmod_set_ui(v,11,C)','fq_nmod_set_ui(v,2,C)').replace('set_coeff(P,1,v,C)','set_coeff(P,2,v,C)').replace('fq_nmod_set_ui(v,7,C)','fq_nmod_set_ui(v,16,C)')
open('mult7_m2_b0_fields.cpp','w').write(s)
s=open('mult7_m1_mitm.cpp').read().replace('if(d!=20)','if(d!=10)').replace('j<20;j++','j<10;j++').replace('S.d=c?20:10','S.d=10').replace('target[d]=mode?mod(-8*A.G):0;','target[d]=0;').replace('if(n==0&&j!=1)continue;','if(n==0&&j!=1)continue;if(n==1&&j!=0)continue;')
open('mult7_m2_b0_mitm.cpp','w').write(s)
from math import comb
from weighted_pivot import initial_forms
F=[]
for M in range(3,4096,4):
 A=[0]*20
 for k in range(18,1,-1):
  if k<7 or M>>(k-7)&1:A[k]=(-comb(20,k)//19-sum(comb(j,k)*A[j] for j in range(k+1,19)))%19
 if (1+sum((j-1)*A[j] for j in range(2,19)))%19:continue
 G=[(comb(20,k)//19+sum(comb(j,k)*A[j] for j in range(k,19)))%19 for k in (7,8,9)]
 if G[0] or G[1] or not G[2]:continue
 ks=[k for k in range(7,19) if M>>(k-7)&1];n=len(ks)
 H,Q=initial_forms(M,{k:i for i,k in enumerate(ks)},[1]*(n+1),10,12,7)
 alpha=[H.get((11,1,tuple(int(i==j) for i in range(n+1))),0) for j in range(n)]
 beta=[Q.get((12,1,tuple(int(i==j or i==n) for i in range(n+1))),0) for j in range(n)]
 F.append([M,G[2],n,*ks,*alpha,*beta])
assert len(F)==23
print(len(F))
for x in F:print(*x)
