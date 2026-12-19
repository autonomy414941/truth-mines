import sympy as S
c,d,t=S.symbols('c d t');q3=-12*d
q2=-11*c*q3-66*c*c
# a=0 inner, b=1 outer, q0=q1=0. H9(1) fixes q2, q3.
F=10*q2+55*q3+220
K=-(1+q3+q2)
Q=S.Poly(K*t**11+t**4+q3*t**3+q2*t**2,c,d,t,modulus=19).as_expr()
G=S.groebner([F,c*Q.subs(t,c),d*Q.subs(t,d)],d,c,modulus=19)
print(list(G),flush=True)
print(S.factor_list(G.polys[-1].as_expr(),modulus=19),flush=True)
print('q2=0 special',list(S.groebner([*G,q2],d,c,modulus=19)),flush=True)
