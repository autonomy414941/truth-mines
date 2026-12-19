import sympy as s
x,y=s.symbols('x y');P=lambda f:s.Poly(f,y,modulus=19)
for j in (1,2,3):
 b,c,d=[y if i==j else 0 for i in (1,2,3)]
 Q3=-11*d;Q2=15*c*d+2*c*c;Q1=-9*Q2*b+d*b*b+6*b**3
 K=7*Q1+16*Q2+5*Q3+6;Q0=-K-1-Q1-Q2-Q3
 Q=K*x**12+x**4+Q3*x**3+Q2*x*x+Q1*x+Q0
 F=P(Q.subs(x,y));G=s.gcd(F,P(Q0))
 print(j,'anchor factors',[(p.degree(),k,str(p.monic().as_expr())) for p,k in s.factor_list(F)[1]],'centre ambiguity',G.as_expr(),flush=True)
 col=s.Poly(s.diff(Q,x).subs(x,1),y,modulus=19)
 print('anchor-a repeated candidate',s.gcd(F,col).as_expr(),flush=True)
