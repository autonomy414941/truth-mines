import sympy as S
from pivot_lift import Ring
z,t=S.symbols('z t')
for b,c,F in [(14,14,(-2,5,1)),(14,14,(-9,-4,1)),(1,1,(9,1,1))]:
 R=Ring(1,1,F);O=R.one[:2];Z=(0,0);a=(0,1)
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0)
 def v(x):return (x%19,0)
 def evaluate(P,x):
  s=Z
  for coeff in reversed(P):s=R.fadd(R.fmul(s,x),coeff)
  return s
 P=[v(0),v(q0),v(q1),v(q2),O]+[Z]*7+[v(l)]
 A=[(u,w) for u in range(19) for w in range(19) if evaluate(P,(u,w))==Z]
 L=[]
 for x in A:
  y=R.fadd(R.fadd(v(2*c),x,8),a,10)
  if y in A:L.append((x,y))
 # Independent relative-field gcd certifies that no non-linear x factors were missed.
 def trim(p):
  while p and p[-1]==Z:p.pop()
  return p
 def add(p,q):
  r=[Z]*max(len(p),len(q))
  for i,x in enumerate(p):r[i]=x
  for i,x in enumerate(q):r[i]=R.fadd(r[i],x)
  return trim(r)
 def mul(p,q):
  r=[Z]*(len(p)+len(q)-1)
  for i,x in enumerate(p):
   for j,y in enumerate(q):r[i+j]=R.fadd(r[i+j],R.fmul(x,y))
  return trim(r)
 def rem(p,q):
  p=p[:];inv=R.finv(q[-1])
  while len(p)>=len(q):
   u=R.fmul(p[-1],inv);k=len(p)-len(q)
   for j,h in enumerate(q):p[j+k]=R.fadd(p[j+k],R.fmul(h,u),-1)
   trim(p)
  return p
 B=[];Y=[v(2*c),v(8)];Y[0]=R.fadd(Y[0],a,10)
 for coeff in reversed(P):B=add(mul(B,Y) if B else [],[coeff])
 Q=P[:]
 while B:Q,B=B,rem(Q,B)
 print(b,c,F,L,'degree',len(Q)-1,flush=True)
 assert len(L)==len(Q)-1
