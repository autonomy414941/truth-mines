from math import comb
from pivot_lift_hasse_dd import HasseDDRing
s=1591;pivot=8;ks=[k for k in range(8,19) if s>>(k-8)&1]
a=[0]*20
for j in range(18,1,-1):
 if j<8 or j in ks:a[j]=(-comb(20,j)//19-sum(comb(k,j)*a[k] for k in range(j+1,19)))%19
g3=(comb(20,11)//19+sum(comb(k,11)*a[k] for k in range(11,19)))%19
R=HasseDDRing(16,12*g3%19,(-2,0,1));R.pairs=[];R.hasse_mark=None
w={k:i for k,i in zip(ks,[0,0,2,1,2,1,2])}
V=[R.monomial(v,0) for v in [(1,0),(7,0),(18,0)]]
off=[18,22,22,22]
def val(v):return R.evaluation(s,w,v,[2]*3,pivot)
def get(v,j):return [R.digit(x,n+j) for x,n in zip(val(v),off)]
Z=(0,0);O=(1,0)
def solve(M,b):
 rows=[r+[tuple(-x%19 for x in u)] for r,u in zip(M,b)]; n=len(M[0]);z=0;p=[]
 for j in range(n):
  i=next((i for i in range(z,len(rows)) if any(rows[i][j])),None)
  if i is None:continue
  rows[z],rows[i]=rows[i],rows[z]
  u=R.finv(rows[z][j]); rows[z]=[R.fmul(u,x) for x in rows[z]]
  for i in range(len(rows)):
   if i!=z:
    u=rows[i][j];rows[i]=[R.fadd(x,R.fmul(u,y),-1) for x,y in zip(rows[i],rows[z])]
  p.append(j);z+=1
 if any(any(row[-1]) for row in rows[z:]):return p,None
 sol=[Z]*n
 for i,j in enumerate(p):sol[j]=rows[i][-1]
 return p,sol
def add(v,delta,p):return [R.add(x,R.monomial(z,p)) for x,z in zip(v,delta)]
U=[[O if j==i else Z for i in range(3)] for j in range(3)]
b=get(V,2); A=[get(add(V,u,2),2) for u in U]
M=[[R.fadd(x,y,-1) for x in col] for y,col in zip(b,zip(*A))]
kern=None
for x in range(19):
 for y in range(19):
  z=[(x,0),(y,0),O]
  if not any(any(v) for v in get(add(V,z,1),1)):kern=z
assert kern
print('kernel',kern,flush=True)
V=add(V,[R.fmul(v,(0,1)) for v in kern],1)
P,C=solve(M,get(V,2));print('order2',P,C,flush=True);assert C is not None
V=add(V,C,2)
for j in range(3,13):
 b=get(V,j);h=get(add(V,kern,j-1),j);D=[m+[R.fadd(x,y,-1)] for m,x,y in zip(M,h,b)]
 p,v=solve(D,b);print('order',j,p,v,flush=True)
 if v is None:break
 V=add(add(V,v[:3],j),[R.fmul(x,v[-1]) for x in kern],j-1)
 assert all(not any(u) for k in range(j+1) for u in get(V,k))
