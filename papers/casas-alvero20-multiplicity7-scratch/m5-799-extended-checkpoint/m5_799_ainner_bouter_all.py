import sympy as S
x,c,d,e=S.symbols('x c d e')
q4=-2*e;q3=8*d*d+3*d*e;q2=-5*c**3-4*c*c*e-4*c*d*d+8*c*d*e;q1=3+7*e+d*d-2*d*e+10*q2
P=(-16-q4-q3-q2)*x**10+16*x**3+q4*x*x+q3*x+q2
f=S.Poly(q1,e);U=f.nth(1);V=f.nth(0)
Pc=P.subs(x,c);Pd=P.subs(x,d)
def A(Q):
 Q=S.Poly(Q,e)
 return S.Poly(Q.nth(0)*U-Q.nth(1)*V,c,d,modulus=19).as_expr()
F,G=[A(Q) for Q in (Pc,Pd)]
Z=S.groebner([F,G],c,d,modulus=19,order='grevlex');print('Gdim',Z.is_zero_dimensional,len(Z),flush=True)
Y=Z.reduce(U)[1];print('U reduce',Y,flush=True)
N=S.Poly(S.together(P.subs(x,e).subs(e,-V/U)).as_numer_denom()[0],c,d,modulus=19).as_expr()
W=S.groebner([F,G,Z.reduce(N)[1]],c,d,modulus=19,order='grevlex')
print('main',W.is_zero_dimensional,len(W),flush=True)
if W.is_zero_dimensional:
 for t in W.fglm('lex'):print(t,flush=True)
S0=S.groebner([U,V,Pc,Pd],c,d,e,modulus=19,order='grevlex')
print('exception',S0.is_zero_dimensional,len(S0),flush=True)
X=S.groebner([*S0,S0.reduce(P.subs(x,e))[1]],c,d,e,modulus=19,order='grevlex');print('exception final',X.is_zero_dimensional,len(X),list(X),flush=True)
if X.is_zero_dimensional:
 for t in X.fglm('lex'):print(t,flush=True)
