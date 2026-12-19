import sympy as S
b,c,t=S.symbols('b c t')
q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165
K=-(1+q2+q1+q0)
Q=S.Poly(K*t**11+t**3+q2*t*t+q1*t+q0,b,c,t,modulus=19).as_expr()
G=S.groebner([b*Q.subs(t,b),c*Q.subs(t,c)],b,c,modulus=19)
print([p.total_degree() for p in G.polys],flush=True)
fs=S.Poly(G.polys[-1].as_expr(),c,modulus=19).factor_list()[1]
print([(p.degree(),m) for p,m in fs],flush=True)
open('mult8-m3-a-low.gb','w').write(str(list(G)))
for m in [Q.subs(t,0),K]:
 Z=S.groebner([*G,m],b,c,modulus=19)
 print('special',list(Z),flush=True)
