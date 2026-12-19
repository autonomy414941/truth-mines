from pivot_lift_hasse_dd import HasseDDRing
from math import comb
s=287;ks=[k for k in range(8,19) if s>>(k-8)&1];W=dict(zip(ks,[0,1,0,2,1,1]))
coef=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(k,i)*coef[k] for k in range(i+1,19)))%19
g5=(comb(20,13)//19+sum(comb(k,13)*coef[k] for k in range(13,19)))%19
A=(7,1,7,1,1);q=[0]*5+[1]
for i in reversed(range(5)):q[i]=-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6))%19
K=-sum(q)*g5%19
def setup(F):
 R=HasseDDRing(12,K,F);R.pairs=[(1,2)];R.hasse_mark=0
 return R
R=setup((0,1))
def calc(R):
 O=R.one[:R.d];Z=(0,)*R.d;n=3
 c=lambda i:tuple(i*x%19 for x in O)
 def val(v):return R.evaluation(s,W,v,[2]*3,8)
 def add(v,delta,p):return [R.add(x,R.monomial(z,p)) for x,z in zip(v,delta)]
 def get(v,j):return [R.digit(x,o+j) for x,o in zip(val(v),[14]+[22]*3+[20]*2)]
 def red(M,b,n):
  rows=[r+[tuple(-x%19 for x in u)] for r,u in zip(M,b)];k=0;p=[]
  for j in range(n):
   i=next((i for i in range(k,len(rows)) if any(rows[i][j])),None)
   if i is None:continue
   rows[k],rows[i]=rows[i],rows[k]
   u=R.finv(rows[k][j]);rows[k]=[R.fmul(u,x) for x in rows[k]]
   for i in range(len(rows)):
    if i!=k:
     u=rows[i][j];rows[i]=[R.fadd(x,R.fmul(u,y),-1) for x,y in zip(rows[i],rows[k])]
   p.append(j);k+=1
  return p,rows
 def solve(M,b):
  n=len(M[0]);p,rows=red(M,b,n)
  if any(any(r[-1]) for r in rows[len(p):]):return p,None
  v=[Z]*n
  for i,j in enumerate(p):v[j]=rows[i][-1]
  return p,v
 V=[R.monomial(c(i),0) for i in (7,1,1)]
 U=[[O if i==j else Z for i in range(n)] for j in range(n)]
 b=get(V,2);M=list(map(list,zip(*[get(add(V,x,1),1) for x in U])))
 p,A=red(M,b,3);j=next(iter(set(range(3))-set(p)));kern=[Z]*3;kern[j]=O
 for k,i in enumerate(p):kern[i]=tuple(-x%19 for x in A[k][j])
 return V,M,b,kern,solve,add,get
V,M,b,kern,solve,add,get=calc(R)
Q=[R.fadd(x,y,-1) for x,y in zip(get(add(V,kern,1),2),b)]
svals=[i for i in range(1,19) if solve(M,[R.fadd(x,y,i) for x,y in zip(b,Q)])[1] is not None];print('square',svals,flush=True)
assert len(svals)==1
i=svals[0];z=next((j for j in range(19) if j*j%19==i),None)
if z is None:R=setup((-i,0,1));zz=(0,1)
else:zz=(z,)
V,M,b,kern,solve,add,get=calc(R)
V=add(V,[R.fmul(v,zz) for v in kern],1);p,C=solve(M,get(V,2));assert C is not None;V=add(V,C,2)
for j in range(3,11):
 b=get(V,j);h=get(add(V,kern,j-1),j);D=[m+[R.fadd(x,y,-1)] for m,x,y in zip(M,h,b)]
 p,v=solve(D,b);print(j,p,v,flush=True)
 if v is None:break
 V=add(add(V,v[:3],j),[R.fmul(x,v[-1]) for x in kern],j-1)
 assert all(not any(u) for k in range(j+1) for u in get(V,k))
