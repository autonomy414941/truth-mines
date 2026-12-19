exec(open('check_mult9_551_proj.py').read().split('K=S.solve')[0])
K=S.solve(P.subs({a:1,t:1}),l)[0]
Q=S.Poly(P.subs({a:1,l:K}),t,b,c,modulus=19).as_expr()
e0=-2*c+3*d
# Check the possible equal-witness branch first, then the unequal branch separately.
F=[b*Q.subs(t,b),c*Q.subs(t,c)]
J=S.groebner(F+[d*Q.subs(t,d),e0*Q.subs(t,e0)],d,b,c,modulus=19,order='grevlex',method='f5b')
print('initial gb deg', [v.total_degree() for v in J.polys],flush=True)
W=J.fglm('lex')
print('lex deg', [v.total_degree() for v in W.polys],flush=True)
open('551-a-lex.log','w').write(str(list(W)))
