exec(open('check_mult9_143_proj.py').read().split('for idx')[0])
from sys import argv
K=S.solve(P.subs({a:1,t:1}),l)[0]
Q=S.Poly(P.subs({a:1,l:K}),t,b,c,d,modulus=19).as_expr()
H2=ini(H,8).subs({a:1,e:d})
F=[x*Q.subs(t,x) for x in (b,c,d)]
for br,F1 in [('zero',[d]),('collision',[d*S.diff(Q,t).subs(t,d)]),('equal',[H2])]:
 if len(argv)>1 and br not in argv[1:]:continue
 J=S.groebner(F+F1,b,c,d,modulus=19,order='grevlex',method='f5b')
 print(br,'initial gb',len(J.polys), 'maxdeg',max(p.total_degree() for p in J.polys),flush=True)
 if J.is_zero_dimensional:
    L=J.fglm('lex')
    print(br,'components',[(p.degree(),m) for p,m in S.Poly(L.polys[-1].as_expr(),d,modulus=19).factor_list()[1]],flush=True)
    open('143-a-'+br+'.log','w').write(str(list(L)))
