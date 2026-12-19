exec(open('check_mult9_143_proj.py').read().split('for idx')[0])
K=S.solve(P.subs({a:0,b:1,t:1}),l)[0]
Q=S.Poly(P.subs({a:0,b:1,l:K}),t,c,d,modulus=19).as_expr()
H2=ini(H,8).subs({a:0,b:1,e:d})
F=[c*Q.subs(t,c),d*Q.subs(t,d)]
print('K,H2',K,H2,flush=True)
for typ,Z in [('equal',H2),('coll',d*S.diff(Q,t).subs(t,d)),('zero',d)]:
 j=S.groebner(F+[Z],c,d,modulus=19)
 print(typ,[p.total_degree() for p in j.polys],flush=True)
 print('d components',[(p.as_expr(),m) for p,m in S.Poly(j.polys[-1].as_expr(),d,modulus=19).factor_list()[1]],flush=True)
 if typ!='equal':print(list(j),flush=True)
 else:open('143-b-equal.log','w').write(str(list(j)))
for typ in ('equal','zero'):
 eq=S.sympify(open('143-b-equal.log').read(),locals={'c':c,'d':d}) if typ=='equal' else F+[d]
 G=S.groebner(eq,c,d,modulus=19)
 for f,_ in S.Poly(G.polys[-1].as_expr(),d,modulus=19).factor_list()[1]:
  if typ=='equal' and f.as_expr()==d:continue
  J=S.groebner([f.as_expr(),*G],c,d,modulus=19)
  print(typ,f.as_expr(),'degrees',[(S.degree(g.as_expr(),c),S.degree(g.as_expr(),d)) for g in J.polys],flush=True)
  for p0 in [K,S.diff(Q,t).subs(t,0),c]:
   L=S.groebner([*J,p0],c,d,modulus=19)
   print(' exception',p0,list(L),flush=True)
