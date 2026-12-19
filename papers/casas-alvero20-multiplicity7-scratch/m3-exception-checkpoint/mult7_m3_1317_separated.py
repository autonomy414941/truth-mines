from itertools import permutations
from mult7_fast_field import HasseDDRing
import sympy as s
d=s.symbols('d');P=lambda x:s.Poly(x,d,modulus=19)
xs=[P(d+x) for x in [0,1,-6,6]]
mat=[[t**12,t,P(1),P((-5*t**3-7*xs[2]*t*t).as_expr())] for t in xs]
D=P(0)
for v in permutations(range(4)):
 q=P(1)
 for i,j in enumerate(v):q=P((q*mat[i][j]).as_expr())
 D=P((D+(-1)**sum(v[i]>v[j] for i in range(4) for j in range(i+1,4))*q).as_expr())
F=[p.monic() for p,n in s.factor_list(D)[1]]
for z0 in (0,18,6,13):
 P0=P(d-z0)
 if P0 not in F:F.append(P0)
for f in F:
 h=f.degree();R=HasseDDRing(1,1,[int(f.nth(i))%19 for i in range(h+1)]);Z=(0,)*h;O=(1,*Z[1:]);X=((-int(f.nth(0)))%19,) if h==1 else (0,1,*Z[2:])
 add=R.fadd;mul=R.fmul;inv=R.finv
 def sc(a,v=O):return add(Z,v,a)
 def pw(x,k):
  r=O
  for _ in range(k):r=mul(r,x)
  return r
 r=[add(X,O,v) for v in (0,1,-6,6)]
 q2=sc(7,r[2])
 N=[[pw(y,12),y,O,add(sc(-5,pw(y,3)),mul(q2,pw(y,2)),-1)] for y in r if any(y)]
 n=0
 for j in range(3):
  k=next((k for k in range(n,len(N)) if any(N[k][j])),None)
  if k is None:continue
  N[n],N[k]=N[k],N[n];v=inv(N[n][j]);N[n]=[mul(v,y) for y in N[n]]
  for k in range(len(N)):
   if k!=n:
    v=N[k][j];N[k]=[add(x,mul(v,y),-1) for x,y in zip(N[k],N[n])]
  n+=1
 if any(any(t[-1]) for t in N[n:]):print(f.as_expr(),'inconsistent',flush=True);continue
 if n<3: print(f.as_expr(),'singular',n,flush=True);continue
 K,u,v=[t[-1] for t in N[:3]]
 if not any(K):print(f.as_expr(),'zero top coefficient',flush=True);continue
 def trim(x):
  while x and not any(x[-1]):x.pop()
  return x
 def rem(x,y):
  x=x[:];v=inv(y[-1])
  while len(x)>=len(y):
   k=len(x)-len(y);c=mul(x[-1],v)
   for j,t in enumerate(y):x[k+j]=add(x[k+j],mul(c,t),-1)
   trim(x)
  return x
 Q=[v,u,q2,sc(5)]+[Z]*8+[K];J=[sc(7,u),sc(16,q2),sc(25)]+[Z]*8+[sc(-1,K)]
 while J:Q,J=J,rem(Q,J)
 print(f.as_expr(),'inner',not any(u) and not any(v),'outer gcd',len(Q)-1,flush=True)
