import sympy as S
from weighted_pivot import initial_forms,show
v,t=S.symbols('v t')
Q=(6-4*v)*t**11+t*t-10*v*t+90*v-45
V=S.Poly(v*Q.subs(t,v),v,modulus=19)
for s in (459,467,739,1219,1299,1563):
 ks=[k for k in range(8,19) if s>>(k-8)&1];ys=S.symbols(f'y:{len(ks)-2}');X=(1,v,*ys)
 H,E=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*(len(ks)+1),9,12,8)
 f=lambda n:sum(c*S.prod(x**j for x,j in zip(X,m)) for m,c in show(H,n).items())
 yy=[y for y in ys if y not in f(10).free_symbols]
 h=S.Poly(f(11).subs({y:v for y in ys if y not in yy}),*yy,v,modulus=19).as_expr()
 print('necessary',s,yy,h,flush=True)
 for p,n in V.factor_list()[1]:
  J=S.groebner([p.as_expr(),*[y*Q.subs(t,y) for y in yy],h],*yy,v,modulus=19)
  print(p.degree(),list(J),flush=True)
