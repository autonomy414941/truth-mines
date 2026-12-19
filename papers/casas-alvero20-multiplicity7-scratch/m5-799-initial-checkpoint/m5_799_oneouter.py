import sympy as S
y,x=S.symbols('y x')
for i in range(4):
 b,c,d,e=[y if i==j else 0 for j in range(4)]
 q4=-2*e;q3=8*d*d+3*d*e;q2=-5*c**3-4*c*c*e-4*c*d*d+8*c*d*e;q1=3*b**4+7*b**3*e+(d*d-2*d*e)*b*b+10*q2*b
 q5=16;K=7*q1+16*q2+5*q3+6*q4+12*q5;q0=-K-q5-q4-q3-q2-q1
 Q=K*x**12+q5*x**5+q4*x**4+q3*x**3+q2*x*x+q1*x+q0
 for F,n in S.factor_list(S.Poly(Q.subs(x,y),y,modulus=19))[1]:
  print(i,F.degree(),*(int(F.nth(j))%19 for j in range(F.degree()+1)))
