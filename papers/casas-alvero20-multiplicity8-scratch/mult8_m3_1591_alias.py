exec(open('mult8_m3_727_quad.py').read().split('for b,c,F')[0])
from weighted_pivot import initial_forms
b,c,t=S.symbols('b c t')
s=1591;ks=[k for k in range(8,19) if s>>(k-8)&1]
for slots in ([0,1,1,1,1,1,1],):
 H,T=initial_forms(s,dict(zip(ks,slots)),[1]*3,8,15,8)
 W=min(w for w,v,e in H)
 F=S.Poly(sum(g*b**e[1] for (w,v,e),g in H.items() if w==W),b,modulus=19)
 q2=-11*b;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0)
 Q=S.Poly(b*(l*b**11+b**3+q2*b*b+q1*b+q0),b,modulus=19)
 print(W,F.as_expr(),S.gcd(F,Q).as_expr())
