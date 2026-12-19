from itertools import combinations,product
from pivot_lift_hasse_dd import HasseDDRing
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1]
for d in (7,8):
 F=(1,0,1) if d==7 else (2,0,-4,0,1);R=HasseDDRing(10,16,F)
 Z=(0,)*R.d;O=R.one[:R.d]
 def con(n):return R.fadd(Z,O,n)
 if d==8:
  zz=(0,1,0,0);i=R.fadd(Z,R.fadd(R.fmul(zz,zz),O,-2),16)
  assert R.fmul(i,i)==con(-1)
 else:
  i=(0,1);w=(10,2);zz=next(x for x in product(range(19),repeat=2) if R.fmul(x,x)==w)
 a3=con(3);c=R.fadd(con(5),i,4)
 for b,g in product((0,1),repeat=2):
  L=[(a3,0),(a3,b),(c,0),(con(d),0),(con(7),0),(O,0),(a3,g),(O,0)]
  U=list(dict.fromkeys(L));n=len(U);W=dict(zip(ks,[U.index(a) for a in L]))
  R.hasse_mark=0;R.pairs=[(j,k) for j,k in combinations(range(n),2) if U[j][0]==U[k][0]]
  offs=[12]+[22]*n+[20]*(len(R.pairs)+1)
  def val(v):return R.evaluation(s,W,v,[2]*n,8)
  def add(v,u,k):return [R.add(x,R.monomial(y,k)) for x,y in zip(v,u)]
  def get(v,k):return [R.digit(x,o+k) for x,o in zip(val(v),offs)]
  def red(M,b,n):
   rows=[r+[R.fadd(Z,x,-1)] for r,x in zip(M,b)];p=[];k=0
   for j in range(n):
    i=next((i for i in range(k,len(rows)) if rows[i][j]!=Z),None)
    if i is None:continue
    rows[k],rows[i]=rows[i],rows[k];w=R.finv(rows[k][j]);rows[k]=[R.fmul(w,x) for x in rows[k]]
    for i in range(len(rows)):
     if i!=k:
      w=rows[i][j];rows[i]=[R.fadd(x,R.fmul(w,y),-1) for x,y in zip(rows[i],rows[k])]
    p.append(j);k+=1
   return p,rows
  def solve(M,b):
   n=len(M[0]);p,rows=red(M,b,n)
   if any(r[-1]!=Z for r in rows[len(p):]):return p,None
   u=[Z]*n
   for j,i in enumerate(p):u[i]=rows[j][-1]
   return p,u
  V=[R.monomial(x,0) for x,j in U]
  M=list(map(list,zip(*(get(add(V,[O if v==u else Z for v in range(n)],1),1) for u in range(n)))))
  B=get(V,2);p,F=red(M,B,n);free=list(set(range(n))-set(p));assert len(free)==1
  f=free[0];kern=[Z]*n;kern[f]=O
  for j,k in enumerate(p):kern[k]=R.fadd(Z,F[j][f],-1)
  V=add(V,[R.fmul(u,zz) for u in kern],1)
  p,U0=solve(M,get(V,2));assert U0 is not None
  V=add(V,U0,2)
  for k in range(3,11):
   B=get(V,k);H=get(add(V,kern,k-1),k);N=[m+[R.fadd(h,b0,-1)] for m,h,b0 in zip(M,H,B)]
   p,vv=solve(N,B)
   if vv is None:print(d,b,g,'reject',k,flush=True);break
   V=add(add(V,vv[:-1],k),[R.fmul(u,vv[-1]) for u in kern],k-1)
  else:print(d,b,g,'open',flush=True)
