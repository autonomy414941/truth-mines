exec(open('check_mult9_143_proj.py').read().split('for idx')[0])
K=S.solve(P.subs({d:1,t:1}),l)[0]
Q=S.Poly(P.subs({d:1,l:K}),t,a,b,c,modulus=19).as_expr()
J0=S.Poly(S.diff(Q,t).subs(t,1),a,b,c,modulus=19).monic()
print('double degree restriction',J0.as_expr(),flush=True)
F=[(Q.subs(t,a)),b*Q.subs(t,b),c*Q.subs(t,c)]
F=[S.Poly(f,a,b,c,modulus=19).rem(J0).as_expr() for f in F]
J=S.groebner(F+[J0.as_expr()],a,b,c,modulus=19,order='grevlex',method='f5b')
print('basis',len(J.polys),[g.total_degree() for g in J.polys],flush=True)
if J.is_zero_dimensional:
 L=J.fglm('lex');print('lex',[g.total_degree() for g in L.polys],flush=True)
 open('143-double-done.log','w').write(str(list(L)))
