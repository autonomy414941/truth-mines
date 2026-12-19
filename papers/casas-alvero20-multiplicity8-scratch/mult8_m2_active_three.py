import sympy as S
from weighted_pivot import initial_forms,show
v,t=S.symbols('v t')
Q=(6-4*v)*t**11+t*t-10*v*t+90*v-45
V=S.Poly(v*Q.subs(t,v),v,modulus=19)
for s in (299,587,659,1227):
 ks=[k for k in range(8,19) if s>>(k-8)&1];ys=S.symbols(f'y:{len(ks)-2}');X=(1,v,*ys)
 H,E=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*len(X),9,11,8)
 f=S.Poly(sum(c*S.prod(x**j for x,j in zip(X,m)) for m,c in show(H,10).items()),*ys,v,modulus=19).as_expr()
 a,b,c=[y for y in ys if y in f.free_symbols]
 cc=S.Poly(-(f-c*f.coeff(c))*pow(int(f.coeff(c)),-1,19),a,b,v,modulus=19).as_expr()
 F=[a*Q.subs(t,a),b*Q.subs(t,b),cc*Q.subs(t,cc)]
 print('mask',s,'last',cc,flush=True)
 for p,_ in V.factor_list()[1]:
  J=S.groebner([p.as_expr(),*F],a,b,v,modulus=19)
  print(p.degree(),list(J) if max(g.total_degree() for g in J.polys)<=7 else [g.total_degree() for g in J.polys],flush=True)
