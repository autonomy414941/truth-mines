import sympy as s
from itertools import permutations
from mult7_fast_field import HasseDDRing
T=s.symbols('t')
def P(x):return s.Poly(x.as_expr() if isinstance(x,s.Poly) else x,T,modulus=19)
def det(A):
 out=P(0)
 for p in permutations(range(len(A))):
  q=P(1)
  for i,j in enumerate(p):q=P(q*A[i][j])
  out=P(out+(-1)**sum(p[i]>p[j] for i in range(len(A)) for j in range(i+1,len(A)))*q)
 return out
def ring(f):
 f=f.monic();n=f.degree();R=HasseDDRing(1,1,[int(f.nth(i))%19 for i in range(n+1)])
 Z=(0,)*n;O=(1,*Z[1:]);x=((-int(f.nth(0)))%19,) if n==1 else (0,1,*Z[2:])
 return R,Z,O,x
def tests(R,Z,O,g,k,u,v,q2):
 add=R.fadd;mul=R.fmul;inv=R.finv
 def sc(c,x=O):return add(Z,x,c)
 def trim(p):
  while p and not any(p[-1]):p.pop()
  return p
 def rem(x,y):
  x=x[:];w=inv(y[-1])
  while len(x)>=len(y):
   j=len(x)-len(y);w0=mul(x[-1],w)
   for i,y0 in enumerate(y):x[i+j]=add(x[i+j],mul(w0,y0),-1)
   trim(x)
  return x
 def gcd(x,y):
  x,y=trim(x),trim(y)
  while y:x,y=y,rem(x,y)
  return len(x)-1
 E=[v,u,q2,sc(g)]+[Z]*8+[k]
 H7=[sc(7,u),sc(16,q2),sc(5*g)]+[Z]*8+[sc(-1,k)]
 H8=[u,sc(9,q2),sc(45*g)]
 return gcd(E,H7),gcd([Z]+E,H8),not any(u) and not any(v)
for M,g,h,j in [(2595,4,17,8),(1315,5,7,9)]:
 r=[P(T+c) for c in (0,12,1)];q2=P(h*T+j)
 A=[[x**12,x,P(1)] for x in r];B=[P(-g*x**3-q2*x*x) for x in r]
 D=det(A);J=[]
 for k in range(3):
  J.append(det([[B[i] if z==k else a for z,a in enumerate(row)] for i,row in enumerate(A)]))
 L,U,V=J
 print(M,'D factor degrees',[(p.degree(),n) for p,n in s.factor_list(D)[1]],'singular consistent gcd',s.gcd(D,L),flush=True)
 a=P(45*g*D);b=P(9*q2*D);c=U
 pn=[0,P(1)];qn=[0,P(0)]
 for k in range(1,13):pn.append(P(a*qn[k]-b*pn[k]));qn.append(P(-c*pn[k]))
 p=P(0);q=P(0)
 for k,w in ((13,L),(4,g*D),(3,q2*D),(2,U),(1,V)):
  p=P(p+w*a**(13-k)*pn[k]);q=P(q+w*a**(13-k)*qn[k])
 el=P(a*q*q-b*p*q+c*p*p)
 if el.is_zero:print('ZERO ELIM');continue
 for f,n in s.factor_list(el)[1]:
  f=f.monic()
  if D%f==P(0) or any(f==P(T-x) for x in (0,-12,-1)):continue
  R,Z,O,x=ring(f)
  den=s.invert(D,f)
  def z(A):return tuple(int((P(A)%f).nth(i))%19 for i in range(f.degree()))
  k,u,v=[z(A*den) for A in J]
  if not any(k):continue
  a0,b0,i0=tests(R,Z,O,g,k,u,v,z(q2))
  if (a0>0 or i0) and b0>0:print('terminal-nonzero',f.as_expr(),'outer',a0,'b',b0,'inner',i0,flush=True)
 # If the three nonzero marks are inner, the normalized cubic fixes d using its quadratic coefficient.
 f=P(q2+g*sum(r,P(0))).monic();k0=int((-f.nth(0)))%19
 if all((k0+c)%19 for c in (0,12,1)):
  R,Z,O,x=ring(f);rr=[int(l.eval(k0))%19 for l in r]
  u=(g*sum(rr[i]*rr[j] for i in range(3) for j in range(i)))%19
  v=(-g*rr[0]*rr[1]*rr[2])%19
  print('inner-nonzero',k0,tests(R,Z,O,g,Z,(u,),(v,),(int(q2.eval(k0))%19,)),flush=True)
 for x0 in (0,7,18):
  rr=[int(x.eval(x0))%19 for x in r if x.eval(x0)%19!=0];z0=int(q2.eval(x0))%19
  r0,r1=rr;t=s.symbols('k')
  def val(x):return (-t*x**12-g*x**3-z0*x*x)
  u=(val(r0)-val(r1))*pow(r0-r1,-1,19)
  v=val(r0)-u*r0
  U0=s.Poly(u,t,modulus=19);V0=s.Poly(v,t,modulus=19)
  ub0=int(U0.nth(0))%19;ub1=int(U0.nth(1))%19
  R,Z,O,_=ring(P(T))
  print('zero',x0,'u',U0.as_expr(),'v',V0.as_expr(),'inner',tests(R,Z,O,g,Z,(ub0,),(int(V0.nth(0))%19,),(z0,)),flush=True)
  b0=P(T)
  if ub1:
   k=P((-9*z0*T-45*g*T*T-ub0)*pow(ub1,-1,19))
   Ux=P(ub1*k+ub0);Vx=P(int(V0.nth(1))*k+int(V0.nth(0)))
   Rb=P(k*T**13+g*T**4+z0*T**3+Ux*T*T+Vx*T)
   for f,n in s.factor_list(Rb)[1]:
    f=f.monic();R,Z,O,b=ring(f)
    def zz(A):return tuple(int((P(A)%f).nth(i))%19 for i in range(f.degree()))
    kk,uu,vv=[zz(A) for A in (k,Ux,Vx)]
    if not any(kk):continue
    a0,b0,i0=tests(R,Z,O,g,kk,uu,vv,(z0,*Z[1:]))
    if a0>0 or i0:print('terminal-zero',x0,f.as_expr(),'outer',a0,'inner',i0,flush=True)
  else:
   for f,n in s.factor_list(P(45*g*T*T+9*z0*T+ub0))[1]:
    f=f.monic();R,Z,O,b0=ring(f)
    def sc(c,x=O):return R.fadd(Z,x,c)
    def powr(x,n):
     y=O
     for i in range(n):y=R.fmul(y,x)
     return y
    U=z0;vB=int(V0.nth(0))%19
    B=R.fadd(powr(b0,12),O,-1)
    A=R.fadd(R.fadd(R.fadd(sc(vB),b0,ub0),powr(b0,2),z0),powr(b0,3),g)
    if not any(B):
     if not any(A):print("zero-parameter",M,x0,f.as_expr(),flush=True)
     continue
    k=sc(-1,R.fmul(A,R.finv(B)))
    if not any(k):continue
    v=R.fadd(sc(vB),k,-1)
    a0,b1,i0=tests(R,Z,O,g,k,sc(ub0),v,sc(z0))
    if a0>0 or i0:print('terminal-zero',M,x0,f.as_expr(),'outer',a0,'inner',i0,flush=True)
