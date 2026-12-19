exec(open('check_mult9_223_proj.py').read().split('for j in')[0])
Z={a:0,b:1}
K=S.solve(P.subs(Z).subs(t,1),l)[0]
Q=S.Poly(P.subs(l,K).subs(Z),t,c,d,e,modulus=19).as_expr()
F=[x*Q.subs(t,x) for x in (c,d,e)]
A=Q.coeff(t,1); print('first obstruction',A,flush=True)
Ag=S.Poly(A,c,d,e,modulus=19).monic()
G=[S.Poly(z,c,d,e,modulus=19).rem(Ag).as_expr() for z in F]
J=S.groebner(G+[Ag.as_expr()],c,d,e,order='grevlex',method='f5b',modulus=19)
print('GB b-chart',len(J.polys),[p.total_degree() for p in J.polys],flush=True)
if J.is_zero_dimensional:
 W=J.fglm('lex');print('lex b-chart', [p.total_degree() for p in W.polys],flush=True)
 open('223-b-lex.log','w').write(str(list(W)))
