import sympy as S
from weighted_pivot import initial_forms,show
v,u,w,t=S.symbols('v u w t')
Q=(6-4*v)*t**11+t*t-10*v*t+90*v-45
V=S.Poly(v*Q.subs(t,v),v,modulus=19)
for s in (459,467,739,1219,1299,1563):
 ks=[k for k in range(8,19) if s>>(k-8)&1]
 H,E=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*(len(ks)+1),9,12,8)
 X=(1,v,*S.symbols(f"y:{len(ks)-2}"))
 f0=sum(c*S.prod(x**j for x,j in zip(X,m)) for m,c in show(H,10).items()); y=sorted(f0.free_symbols-{v},key=str); assert len(y)==2; u,w=y
 f=S.Poly(sum(c*S.prod(x**j for x,j in zip(X,m)) for m,c in show(H,10).items()),v,u,w,modulus=19).as_expr()
 w0=-(f-w*f.coeff(w))*pow(int(f.coeff(w)),-1,19)
 for p,n in V.factor_list()[1]:
  J=S.groebner([p.as_expr(),u*Q.subs(t,u), (w*Q.subs(t,w)).subs(w,w0)],u,v,modulus=19)
  print(s,p.degree(),list(J),flush=True)
  if list(J)!=[1]:print('force w',S.Poly(w0,v,u,modulus=19).as_expr(),flush=True)
