exec(open('check_mult9_223_proj.py').read().split('for j in')[0])
Z={a:0,b:0,c:1}
K=S.solve(P.subs(Z).subs(t,1),l)[0]
Q=S.Poly(P.subs(l,K).subs(Z),t,d,e,modulus=19).as_expr()
F=[d*Q.subs(t,d),e*Q.subs(t,e),Q.coeff(t,2)]
J=S.groebner(F,d,e,modulus=19)
print(list(J),flush=True)
R=S.Poly(Q.subs({d:-2,e:-2}),t,modulus=19);p=S.Poly(ini(H,7).subs({**Z,d:-2,e:-2,g:-2}),f,modulus=19)
print(K.subs({d:-2,e:-2})%19,R.factor_list(),p,p.gcd(S.Poly(f*R.as_expr().subs(t,f),f,modulus=19)),flush=True)
