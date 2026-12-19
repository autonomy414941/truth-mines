import sympy as S
b,d,x=S.symbols('b d x')
RR=S.GF(19).poly_ring(d)
p=-3*x**5-2*x**4+(8*d*d+3*d)*x**3+(-9-4*d*d+8*d)*x*x
D=sum(x**i for i in range(12))
F=S.div(p-p.subs(x,1),x-1,x)[0]
poly=lambda q:S.Poly(q,d,modulus=19).as_expr()
A=poly(D.subs(x,d)-D.subs(x,2-d))
B=poly(F.subs(x,2-d)-F.subs(x,d))
L=poly(-B*D.subs(x,d)-A*F.subs(x,d))
# q1 from the coefficient form
q1=3*b**4+7*b**3+(d*d-2*d)*b*b+(5-2*d*d+4*d)*b
f=S.Poly(A*q1-L,b,domain=RR)
g=S.Poly(B*(b**12-1)+A*(p.subs(x,b)-p.subs(x,1))+L*(b-1),b,domain=RR)
r=S.Poly(f.resultant(g),d,modulus=19)
print('resultant deg',r.degree(),flush=True);print('factor',S.factor_list(r)[1],flush=True)
Z=S.Poly(L,d,modulus=19)
for P,j in S.factor_list(r*Z)[1]:
 print(P.degree(),*(int(P.nth(k))%19 for k in range(P.degree()+1)),file=open('m5-798-e1-c1.in','a'))
