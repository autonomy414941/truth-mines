import sympy as S
b,c,d,x=S.symbols('b c d x')
RR=S.GF(19).poly_ring(c,d)
q2=-5*c**3-4*c*c-4*c*d*d+8*c*d
q1=3*b**4+7*b**3+(d*d-2*d)*b*b+10*q2*b
p=-3*x**5-2*x**4+(8*d*d+3*d)*x**3+q2*x*x
F=S.div(p-p.subs(x,1),x-1,x)[0]
fd=F.subs(x,d)
f=S.Poly(q1+fd,b,domain=RR)
g=S.Poly(b*(b-1)*(F.subs(x,b)-fd),b,domain=RR)
Hg=f.resultant(g)
R=S.GF(19).poly_ring(d)
h=S.Poly(c*(c-1)*(F.subs(x,c)-fd),c,domain=R)
J=S.Poly(Hg,c,domain=R)
z=S.Poly(h.resultant(J),d,modulus=19)
print(z.degree(),[(q.degree(),n) for q,n in S.factor_list(z)[1]],flush=True)
with open('m5-798-inner-proj.in','w') as w:
 for q,n in S.factor_list(z)[1]:print(q.degree(),*(int(q.nth(i))%19 for i in range(q.degree()+1)),file=w)
with open('m5-798-inner-proj-hg.in','w') as w:
 for (i,j),k in S.Poly(Hg,c,d,modulus=19).terms():print(i,j,int(k)%19,file=w)
