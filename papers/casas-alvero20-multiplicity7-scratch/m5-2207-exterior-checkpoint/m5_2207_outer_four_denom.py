import sympy as S
d,e=S.symbols('d e');F=S.GF(19);q3=17*d*d+4*d*e;q4=10*e;K0=180+5*q3+6*q4
D=lambda x,n:sum(x**i for i in range(n))
A=lambda x:7*D(x,12)+1
B=lambda x:16*D(x,12)+D(x,2)
C=lambda x:K0*D(x,12)+15*D(x,5)+q4*D(x,4)+q3*D(x,3)
p=S.div(A(d)*B(e)-A(e)*B(d),d-e,e)[0]
q=S.div(A(e)*C(d)-A(d)*C(e),d-e,e)[0]
P=S.Poly(p,e,domain=F.poly_ring(d));Q=S.Poly(q,e,domain=F.poly_ring(d))
R=S.Poly(P.resultant(Q),d,modulus=19)
print('det and consistency projection',R.degree(),[(a.degree(),m) for a,m in S.factor_list(R)[1]],flush=True)
for a,m in S.factor_list(R)[1]:print('factor',a.degree(),*(int(a.nth(i))%19 for i in range(a.degree()+1)),flush=True)
for polys in (p,q):
 G=S.Poly(polys,e,d,modulus=19);print('terms',len(G.terms()),flush=True)
 for (i,j),v in G.terms():print(i,j,int(v)%19,flush=True)
