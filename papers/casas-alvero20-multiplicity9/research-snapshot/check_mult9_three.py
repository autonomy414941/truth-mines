import sympy as S
from weighted_pivot import initial_forms
a,b,c,t=S.symbols('a b c t')
U=(a,b,c,t)
for s in (328,648):
 K=[k for k in range(9,19) if s>>(k-9)&1]
 H,T=initial_forms(s,dict(zip(K,range(3))),[1]*4,9,12,9)
 def h(f,j):
  return S.Poly(sum(k*S.prod(x**i for x,i in zip(U,e)) for (w,p,e),k in f.items() if w==j),*U,modulus=19).as_expr()
 def rows(F):
  rem=S.rem(F,(t-a)*(t-b)*(t-c),t)
  return [rem.coeff(t,k) for k in range(3)]
 F=[h(H,10)]+rows(h(T,10))
 G=S.groebner(F,a,b,c,order="grevlex",modulus=19)
 print(s,'GB',len(G.polys),flush=True)
 J=G.fglm(order='lex') if G.is_zero_dimensional else G
 print('lex',[g.total_degree() for g in J.polys],flush=True)
 if s==648:print(list(J),flush=True)
 if J.is_zero_dimensional:
  print('factors',[(d.degree(),k) for d,k in S.Poly(J.polys[-1].as_expr(),c,modulus=19).factor_list()[1]],flush=True)
