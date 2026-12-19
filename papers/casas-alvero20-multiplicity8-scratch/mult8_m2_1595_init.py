import sympy as S
v,a,b,c,t=S.symbols('v a b c t')
Q=(6-4*v)*t**11+t*t-10*v*t+90*v-45
V=S.Poly(v*Q.subs(t,v),v,modulus=19)
h=v*v-v*b+2*v*c-3*v+9*a*a+a*b-c*c-8
for p,_ in V.factor_list()[1]:
 J=S.groebner([p.as_expr(),*[x*Q.subs(t,x) for x in (a,b,c)],h],a,b,c,v,modulus=19,order='grevlex',method='f5b')
 if J.is_zero_dimensional:J=J.fglm('lex')
 print(p.degree(),len(J.polys),[j.total_degree() for j in J.polys],flush=True)
 if len(J.polys)<10: print(list(J),flush=True)
