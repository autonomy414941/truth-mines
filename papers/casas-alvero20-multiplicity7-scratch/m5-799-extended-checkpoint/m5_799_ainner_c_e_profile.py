import sympy as S
x,b,d,A=S.symbols('x b d A')
q3=-11*d;q2=A;q1=-9*q2*b-45*q3*b*b-165*b**3
q0=-330-120*q3-36*q2-8*q1
P=x**4+q3*x**3+q2*x*x+q1*x+q0
G=S.groebner([P.subs(x,1),b*P.subs(x,b),d*P.subs(x,d)],b,d,A,modulus=19,order='grevlex')
print(G.is_zero_dimensional,flush=True)
L=G.fglm('lex') if G.is_zero_dimensional else G
for Z in L:print(Z,flush=True)
