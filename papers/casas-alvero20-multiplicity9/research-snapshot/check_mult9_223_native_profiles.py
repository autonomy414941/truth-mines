import sympy as S
from glob import glob
from pathlib import Path
for fn in glob('223-outer-native-good-*.gb'):
 x=Path(fn).read_text().strip()
 if x=='1':continue
 ys=S.symbols('y:2');L=[S.sympify(j.replace('^','**'),locals={str(y):y for y in ys}) for j in x.splitlines()]
 J=S.groebner(L,*ys,modulus=19,method='f5b')
 assert J.is_zero_dimensional
 k=[(v.degree(),n) for v,n in S.Poly(J.polys[-1].as_expr(),ys[-1],modulus=19).factor_list()[1]]
 print(fn,[g.total_degree() for g in J.polys],k,flush=True)
 Path(fn+'.lex').write_text(str(list(J)))
