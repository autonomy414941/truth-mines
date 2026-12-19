import sympy as S
b,x=S.symbols('b x')
q1=3*b**4+7*b**3+5*b
p=-3*x**5-2*x**4-9*x*x+q1*x
F=S.Poly(b*(p.subs(x,b)-p.subs(x,1)*b**12),b,modulus=19)
print([(q.degree(),n) for q,n in S.factor_list(F)[1]])
for q,n in S.factor_list(F)[1]:
 print(q.degree(),*(int(q.nth(i))%19 for i in range(q.degree()+1)),file=open('m5-798-crit-zero-e1.in','a'))
