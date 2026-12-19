import sympy as S
b,c=S.symbols('b c');q1=S.Symbol('q1')
F=S.GF(19)
q2=-5*c**3-4*c**2+4*c
q3,q4=11,-2
K0=192+16*q2+5*q3+6*q4
D=lambda x,n:sum(x**j for j in range(n))
A=lambda x:7*D(x,12)+1
C=lambda x:K0*D(x,12)+q2*D(x,2)+11*D(x,3)-2*D(x,4)+16*D(x,5)
q1b=3*b**4+7*b**3-b**2+10*b*q2
P=lambda x:S.Poly(x,c,modulus=19)
for mode,H in [('grouped',q2+5),('repeat',A(1)*q1+C(1))]:
 if mode=='grouped':
  pp=P(H)
  res=S.Poly(S.Poly(A(c)*q1b+C(c),b,domain=F.poly_ring(c)).resultant(S.Poly(A(b)*q1b+C(b),b,domain=F.poly_ring(c))),c,modulus=19)
 else:
  pp=P(A(1)*C(c)-A(c)*C(1))
  bb=A(1)*q1b+C(1)
  qb=A(1)*C(b)-A(b)*C(1)
  res=S.Poly(S.Poly(bb,b,domain=F.poly_ring(c)).resultant(S.Poly(qb,b,domain=F.poly_ring(c))),c,modulus=19)
 g=S.gcd(pp,res)
 print(mode,'sieved',S.factor_list(g),'A0',S.gcd(P(A(c)),pp))
 for cc in range(1,19):
  for bb in range(1,19):
   dd={b:bb,c:cc};Q1=int(q1b.subs(dd))%19
   def ok(x):return x==1 or int((A(x)*Q1+C(x)).subs(dd))%19==0
   if int(H.subs(dd|{q1:Q1}))%19==0 and ok(bb) and ok(cc):
    K=(int(K0.subs(dd))+7*Q1)%19;q0=(-K-Q1-int(q2.subs(dd))-q3-q4-16)%19
    if K: print('CASE',cc,bb,K,q0,'repeat?',int((A(1)*Q1+C(1)).subs(dd))%19==0)
print('c=1 roots by mode and b=1 separately')
for mode,H in [('grouped',q2+5),('repeat',A(1)*q1b+C(1))]:
 h=S.Poly(H.subs(c,1),b,modulus=19);qq=S.Poly((A(b)*q1b+C(b)).subs(c,1),b,modulus=19)
 print(mode, S.factor_list(S.gcd(h,qq)),int(h.eval(1))%19)
