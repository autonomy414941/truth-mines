import sympy as S
x,z=S.symbols('x z')
for A,B in zip(open('mult8-m3-a-all.in'),open('mult8-m3-a-all.out')):
 d,*V=map(int,A.split()); G=B.split()
 if d!=2 or V[1]!=0 or V[0]!=1 or V[4] or V[6]:continue
 b,c=V[3],V[5]
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0)
 Q=lambda t:t*(l*t**11+t**3+q2*t*t+q1*t+q0)
 P=S.Poly(sum(int(v.split(',')[0])*z**i for i,v in enumerate(G[7].strip(';').split(';'))),z,modulus=19)
 print(b,c,P.as_expr(),[p.as_expr() for p,m in P.factor_list()[1]],flush=True)
 for u in range(19):
  if not P.eval(u):
   R=S.gcd(S.Poly(Q(x),x,modulus=19),S.Poly(Q(2*c+8*x+10*u),x,modulus=19))
   print('  ',u,[p.as_expr() for p,m in R.factor_list()[1]],flush=True)
