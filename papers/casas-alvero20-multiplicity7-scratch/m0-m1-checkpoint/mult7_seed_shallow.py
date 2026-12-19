from collections import Counter
from math import comb
from weighted_pivot import initial_forms
P=7;D=19-P
def datum(M):
 A=[0]*20
 for k in range(18,1,-1):
  if k<P or M>>(k-P)&1:A[k]=(-comb(20,k)//19-sum(comb(j,k)*A[j] for j in range(k+1,19)))%19
 H=(1+sum((j-1)*A[j] for j in range(2,19)))%19
 G=[(comb(20,k)//19+sum(comb(j,k)*A[j] for j in range(k,19)))%19 for k in range(P,19)]
 return H,G
MZ=[];count=Counter()
for m in range(1<<(19-P)):
 H,G=datum(m)
 if H:continue
 k=G.index(next(x for x in G if x));count[k]+=1
 if k==0:MZ.append((m,G))
print('mask counts',dict(sorted(count.items())),file=__import__('sys').stderr)
assert len(MZ)==103
print(len(MZ))
for M,G in MZ:
 assert M%2==0
 ks=[k for k in range(P+1,19) if M>>(k-P)&1];n=len(ks);Oh={k:i for i,k in enumerate(ks)};K=-G[0]%19
 H,E=initial_forms(M,Oh,[1]*(n+1),D,D+2,P)
 # F'/F center row at order D+1, plus its quadratic coefficient.
 C=[0]*n;Q=[[0]*n for _ in range(n)]
 for (wt,w,z),a in H.items():
  if wt<D+1:raise AssertionError((M,wt,w,z,a))
  if wt==D+1:
   assert sum(z)==1 and w==1 and z[-1]==0
   C[z.index(1)]=a
  if wt==D+2:
   assert sum(z)==2 and w==1 and z[-1]==0
   i,j=[k for k,z0 in enumerate(z) for u in range(z0)]
   Q[i][j]=a
 assert all(k>=D for k,w,z in E)
 A=Counter()
 for (wt,w,z),a in E.items():
  if wt==D+1:A[z[-1]]+=a*pow(K,-w,19)
 assert set(A)<= {0,1,D+1}
 B=(A[1]+A[D+1])%19
 assert B==(1+G[1]*pow(K,-1,19))%19
 for i in range(n):Q[i][i]=(Q[i][i]-B*C[i]*pow(D,-1,19))%19
 print(M,K,n,*ks,*C,*[x for r in Q for x in r])

