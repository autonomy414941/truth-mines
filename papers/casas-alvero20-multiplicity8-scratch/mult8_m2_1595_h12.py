import sympy as S
from weighted_pivot import initial_forms,show
v,w,b,t=S.symbols('v w b t')
Q=(6-4*v)*t**11+t*t-10*v*t+90*v-45
V=S.Poly(v*Q.subs(t,v),v,modulus=19)
s=1595;ks=[k for k in range(8,19) if s>>(k-8)&1]
H,T=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*8,9,13,8)
for raw in ((1,v,w,1,v,1,v),(1,1,w,1,b,1,1)):
 h=S.Poly(sum(c*S.prod(x**e for x,e in zip(raw,k)) for k,c in show(H,12).items()),w,b,v,modulus=19).as_expr()
 print('H12',raw,h,flush=True)
 for p,_ in V.factor_list()[1]:
  if raw[1]==1 and p.as_expr()!=v-1 or raw[1]!=1 and p.as_expr() in [v-9,v-1]:continue
  X=(w,b,v) if raw[1]==1 else (w,v)
  F=[p.as_expr(),w*Q.subs(t,w),h]
  if raw[1]==1:F.append(b*Q.subs(t,b))
  print(p.degree(),list(S.groebner(F,*X,modulus=19)),flush=True)
