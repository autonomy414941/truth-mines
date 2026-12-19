from itertools import combinations
from pivot_lift_hasse_dd import HasseDDRing
s=399;N=3;ks=[k for k in range(8,19) if s>>(k-8)&1];L=[1,4,2,5,2,5]
U=sorted(set(L));n=len(U);W={k:U.index(j) for k,j in zip(ks,L)}
R=HasseDDRing(7*N,10,(1,-6,1));R.hasse_mark=0;R.pairs=[(0,1)]
O=R.one[:2];Z=(0,0);t=(0,1)
def vals(V,k):return [R.digit(u,N*d+k) for u,d in zip(R.evaluation(s,W,V,[N]*n,8),[9]+[11]*n+[10,10])]
def add(V,c,j):return [R.add(v,R.monomial(u,j)) for v,u in zip(V,c)]
def red(A,n):
 rows=[r[:] for r in A];p=[];z=0
 for j in range(n):
  i=next((i for i in range(z,len(rows)) if rows[i][j]!=Z),None)
  if i is None:continue
  rows[i],rows[z]=rows[z],rows[i];k=R.finv(rows[z][j]);rows[z]=[R.fmul(v,k) for v in rows[z]]
  for i in range(len(rows)):
   if i==z:continue
   k=rows[i][j];rows[i]=[R.fadd(u,R.fmul(v,k),-1) for u,v in zip(rows[i],rows[z])]
  z+=1;p.append(j)
 return p,rows
V=[R.monomial((0 if i<4 else 1 if i==4 else 13,0),0) for i in U]
b=vals(V,3);M=[vals(add(V,[O if i==j else Z for i in range(n)],1),1) for j in range(n)];M=list(map(list,zip(*M)))
k=[t,O,O,O];q=vals(add(V,k,1),2)
p,A=red([r+[tuple(-u%19 for u in v)] for r,v in zip(M,q)],n);assert all(v[-1]==Z for v in A[len(p):])
w=[Z]*n
for i,j in enumerate(p):w[j]=A[i][-1]
T=add(V,k,1);C=[R.fadd(u,v,-1) for u,v in zip(vals(add(T,w,2),3),b)]
h=[[O,Z,Z,Z],[Z,O,O,O]]
J=[R.fadd(u,v,-1) for u,v in zip(vals(add(T,h[0],2),3),vals(T,3))]
p,A=red([r+[j,c,bb] for r,j,c,bb in zip(M,J,C,b)],n+3)
print('rank pivots',p)
print('projected rows',A[len(p):])
