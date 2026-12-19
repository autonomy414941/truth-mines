from weighted_pivot import initial_forms
from math import comb
from pivot_lift import Ring
s=727;ks=[k for k in range(8,19) if s>>(k-8)&1]
C0=[0]*20
for i in range(18,1,-1):
 if i<8 or i in ks:C0[i]=(-comb(20,i)//19-sum(comb(k,i)*C0[k] for k in range(i+1,19)))%19
g3=(comb(20,11)//19+sum(comb(k,11)*C0[k] for k in range(11,19)))%19
H,T=initial_forms(s,dict(zip(ks,range(7))),[1]*8,8,12,8)
for b,c,F,x,y in [(14,14,(-2,5,1),(0,1),(9,18)),(14,14,(-9,-4,1),(0,1),(9,18)),(1,1,(9,1,1),(16,4),(16,4))]:
 R=Ring(1,1,F);O=R.one[:2];Z=(0,0);a=(0,1)
 def v(x):return (x%19,0)
 def fp(x,n):
  y=O
  for i in range(n):y=R.fmul(y,x)
  return y
 def trim(g):
  while g and g[-1]==Z:g.pop()
  return g
 def add(g,h,k=O):
  r=[Z]*max(len(g),len(h))
  for i,x in enumerate(g):r[i]=x
  for i,x in enumerate(h):r[i]=R.fadd(r[i],R.fmul(x,k))
  return trim(r)
 def rem(g,h):
  g=g[:]; inv=R.finv(h[-1])
  while len(g)>=len(h):
   d=len(g)-len(h);q=R.fmul(g[-1],inv)
   g=add(g,[Z]*d+h,tuple(-x%19 for x in q))
  return g
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0);K=l*g3%19
 Q=[Z,v(q0),v(q1),v(q2),O]+[Z]*7+[v(l)]
 raw=(O,v(b),v(c),x,None,a,y)
 roots=sorted(set(raw)-{None,Z})
 def form(f,wt,values,dp=None):
  g=[]
  for (w,k,e),h in f.items():
   if w!=wt or (dp is not None and not e[dp]):continue
   e=list(e);coef=v(h*pow(K,-k,19))
   if dp is not None:coef=R.fmul(coef,v(e[dp]));e[dp]-=1
   for q,n in zip(values,e):
    if q is not None:coef=R.fmul(coef,fp(q,n))
   g=add(g,[Z]*e[4]+[coef])
  return g
 A=[];rhs=[]
 for u in roots:
  vv=(*raw,u); row=[Z]*len(roots)
  for i,z in enumerate(vv):
   if z in roots:
    j=roots.index(z);f=form(T,11,vv,i)
    assert len(f)<=1
    if f:row[j]=R.fadd(row[j],f[0])
  A.append(row);rhs.append(add([],form(T,12,vv),v(-1)))
 for j in range(len(roots)):
  i=next(i for i in range(j,len(roots)) if A[i][j]!=Z)
  A[j],A[i]=A[i],A[j];rhs[j],rhs[i]=rhs[i],rhs[j]
  k=R.finv(A[j][j]);A[j]=[R.fmul(n,k) for n in A[j]];rhs[j]=add([],rhs[j],k)
  for i in range(len(roots)):
   if i==j:continue
   k=A[i][j];A[i]=[R.fadd(n,R.fmul(m,k),-1) for n,m in zip(A[i],A[j])]
   rhs[i]=add(rhs[i],rhs[j],tuple(-n%19 for n in k))
 vv=(*raw,Z);F0=form(H,10,vv)
 for i,z in enumerate(vv):
  if z in roots:
   h=form(H,9,vv,i)
   assert len(h)<=1
   if h:F0=add(F0,rhs[roots.index(z)],h[0])
 while F0:Q,F0=F0,rem(Q,F0)
 inv=R.finv(Q[-1]); print(b,c,F, [R.fmul(q,inv) for q in Q],flush=True)
