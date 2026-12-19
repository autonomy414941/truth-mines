exec(open('check_mult9_223_inner_a.py').read().split('for js')[0])
Ps=[(1,1,1,0),(1,0,2,2),(10,0,1,1),(16,1,1,0),(14,1,14,0),(8,8,3,0),(14,18,6,1)]
for z in Ps:
 Z0={**Z,**dict(zip(V,z))}
 q=S.Poly(P.subs(Z0),t,modulus=19)
 assert q.eval(1)==0 and all(not w or q.eval(w)==0 for w in z)
 print("multiple",z,q.gcd(q.diff()).as_expr(),flush=True) if q.gcd(q.diff()).degree() else None
 hh=S.Poly(ini(H,7).subs({**Z0,g:z[-1]}),f,modulus=19)
 print(z,q.factor_list(),hh.as_expr(),hh.gcd(S.Poly(f*q.as_expr().subs(t,f),f,modulus=19)).as_expr(),flush=True)
