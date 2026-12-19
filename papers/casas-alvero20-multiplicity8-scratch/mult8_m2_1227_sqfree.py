import sympy as S
from weighted_pivot import initial_forms,show
v,u,w,t=S.symbols('v u w t')
Q=(6-4*v)*t**11+t*t-10*v*t+90*v-45
V=S.Poly(v*Q.subs(t,v),v,modulus=19)
s=1227;ks=[k for k in range(8,19) if s>>(k-8)&1]
X=(1,v,u,w,u,v)
H,E=initial_forms(s,dict(zip(ks,range(len(ks)))),[1]*7,9,11,8)
h=S.Poly(sum(c*S.prod(x**e for x,e in zip(X,k)) for k,c in show(H,11).items()),u,w,v,modulus=19).as_expr()
print(h,flush=True)
for f,_ in V.factor_list()[1]:
 if f.as_expr()==v-9:continue
 J=S.groebner([f.as_expr(),u*Q.subs(t,u),w*Q.subs(t,w),h],u,w,v,modulus=19)
 print(f.degree(),list(J),flush=True)
