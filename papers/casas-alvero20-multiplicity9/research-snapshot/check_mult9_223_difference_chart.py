from pathlib import Path
import sympy as S
from math import comb
x,a,b,c,e=S.symbols('x a b c e')
p=lambda g:S.Poly(g,x,a,b,c,e,modulus=19)
for sign in (-1,1):
 R=(a,b,c,1,0,sign*6)
 D=p(S.prod(x-r for r in R))
 L=p((x+e)**10).rem(D)
 U=p((x+e)**9)*L
 coeff=[U.as_expr().coeff(x,i) for i in range(15)]
 F=[S.Poly(sum(comb(i,9+j)*coeff[i]*r**(i-9-j) for i in range(9+j,15)),a,b,c,e,modulus=19) for j,r in enumerate(R[:5])]
 print(sign,[(g.total_degree(),len(g.terms())) for g in F],flush=True)
 Path(f'223-diff-{sign:+d}.in').write_text('\n'.join(str(g.as_expr()).replace('**','^') for g in F)+'\n')
