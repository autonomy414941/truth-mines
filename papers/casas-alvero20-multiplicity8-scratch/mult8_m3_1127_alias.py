import sympy as S
from weighted_pivot import initial_forms
s=1127;ks=[k for k in range(8,19) if s>>(k-8)&1];r,b,c,t=S.symbols('r b c t')
H,T=initial_forms(s,dict(zip(ks,[0,1,2,1,2,2])),[1]*4,8,14,8)
w=min(k for k,v,e in H)
assert w==11
F=S.Poly(sum(g*S.prod(a**i for a,i in zip((1,b,c,0),e)) for (u,v,e),g in H.items() if u==w),b,c,modulus=19).as_expr()
G=S.sympify(open('mult8-m3-a-low.gb').read())
J=S.groebner([*G,F],b,c,modulus=19)
print('H1',F)
print([(P.degree(b),P.degree(c)) for P in J.polys])
print([P.as_expr() for P in J.polys if P.total_degree()<25])
