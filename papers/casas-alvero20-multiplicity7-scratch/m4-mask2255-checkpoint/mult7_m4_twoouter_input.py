import sympy as s
z,w,x=s.symbols('z w x')
def P(t):return s.Poly(t.as_expr() if isinstance(t,s.Poly) else t,z,modulus=19)
def fac(F):return [(p.degree(),q,str(p.monic().as_expr()) if p.degree()<=2 else '') for p,q in s.factor_list(F)[1]]
def data(b,c,d):
 q3=-11*d;q2=15*c*d+2*c*c;q1=-9*q2*b+d*b*b+6*b**3
 K=7*q1+16*q2+5*q3+6;q0=-K-1-q1-q2-q3
 return K*x**12+x**4+q3*x**3+q2*x*x+q1*x+q0,q0,K,q1,q2,q3
out=[]
for k in ('BC','BD','CD','B1'):
 Q,q0,K,q1,q2,q3=data(1 if k=='B1' else z if k[0]=='B' else 0,w if k=='BC' else z if k in ('CD','B1') else 0,0 if k=='BC' else w)
 if k=='BC':
  t=s.symbols('t')
  def E(f):return s.Poly(s.Poly(f,w).as_expr().subs(w**2,t),t)
  g=E(Q.subs(x,z));A=P(g.nth(1));B=P(g.nth(0));N=-B
  def num(v):p=E(v);return P(p.nth(0)*A+p.nth(1)*N)
  LL=num(K);U=num(q1);V=num(q0);Y=P(LL*N**6+3*N*N*A**5+V*A**6)
  F=P(Y*Y-U*U*N*A**11)
 else:
  f=s.Poly(Q.subs(x,z),w)
  A=P(f.nth(1));B=P(f.nth(0));N=-B
  def num(v):p=s.Poly(v,w);return P(p.nth(0)*A+p.nth(1)*N)
  V=num(q0)
  L=s.Poly(Q.subs(x,w),w)
  F=P(sum(P(L.nth(i))*N**i*A**(13-i) for i in range(14)))
 print(k,'degree',F.degree(),'division gcd',fac(s.gcd(A,B)),'centre incidence gcd',fac(s.gcd(V,F)),flush=True)
 print(k,'projection',fac(F),flush=True)
 QQ=Q.subs(z,1).subs(x,w);Fr=s.Poly(QQ,w,modulus=19)
 print(k,'z=1',[(i.degree(),m,str(i.monic().as_expr()) if i.degree()<=2 else '') for i,m in s.factor_list(Fr)[1]], 'zero centre',s.gcd(Fr,s.Poly(q0.subs(z,1),w,modulus=19)),flush=True)

 for f,m in s.factor_list(F)[1]:
  p=P(f.monic());h=p.degree()
  if p==P(z) or s.gcd(A,p).degree()>0:continue
  if k=='BC':
   V=P(U*A**6)%p
   if V.is_zero:print('quadratic extension',k,h,p.as_expr(),flush=True);continue
   v=P(-Y*s.invert(V,p))%p
   if v.is_zero:continue
   b,c,d=P(z),v,P(0)
  else:
   v=P(N*s.invert(A,p))%p
   if v.is_zero:continue
   b,c,d=(P(z),P(0),v) if k=='BD' else ((P(0) if k=='CD' else P(1)),P(z),v)
  out.append([k,h,*[int(p.nth(i))%19 for i in range(h+1)],*[int((f%p).nth(i))%19 for f in (b,c,d) for i in range(h)]])
 for f,m in s.factor_list(Fr)[1]:
  p=P(f.monic().as_expr().subs(w,z));h=p.degree();v=P(z)%p
  if v.is_zero:continue
  b,c,d=(P(1),v,P(0)) if k=='BC' else (P(1),P(0),v) if k=='BD' else ((P(0) if k=='CD' else P(1)),P(1),v)
  out.append([k,h,*[int(p.nth(i))%19 for i in range(h+1)],*[int((f%p).nth(i))%19 for f in (b,c,d) for i in range(h)]])
open('mult7-m4-twoouter-input.in','w').write('\n'.join(' '.join(map(str,l)) for l in out)+'\n')
