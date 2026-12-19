import sympy as S
from pathlib import Path
c,z,u=S.symbols('c z u')
def out(label,f,e,C,Z):
 V=f.gens[0];d=f.degree()
 def arr(z):return [int((S.Poly(z,V,modulus=19)%f).nth(j))%19 for j in range(d)]
 print(' '.join(map(str,[label,d,*[int(f.nth(j))%19 for j in range(d+1)],*arr(e),*arr(C),*arr(Z)])),flush=True)
A,B,R,N=S.sympify(Path('mult8-m6-fz-a0-e1-data').read_text())
for j,(f,m) in enumerate(S.Poly(R,c,modulus=19).factor_list()[1]):
 if f in (S.Poly(c,c,modulus=19),S.Poly(c-1,c,modulus=19)):continue
 a=S.Poly(A,c,modulus=19)%f;b=S.Poly(B,c,modulus=19)%f
 if a.is_zero:
  if b.is_zero:print('denominator zero',j,f.as_expr(),file=__import__('sys').stderr)
  continue
 zz=(-b*S.invert(a,f))%f
 out(f'E1:{j}',f,1,c,zz.as_expr())
for ch in [0,1]:
 for j,(f,m) in enumerate(S.Poly(N.subs(c,ch),z,modulus=19).factor_list()[1]):
  out(f'E1C{ch}:{j}',f,1,ch,z)
D=S.sympify(Path('mult8-m6-fz-a0-d1-data').read_text())
for j,(f,m) in enumerate(S.Poly(D,c,modulus=19).factor_list()[1]):
 if f in (S.Poly(c,c,modulus=19),S.Poly(c-1,c,modulus=19)):continue
 out(f'D1:{j}',f,0,c,-3)
for ch in [0,1]:
 out(f'D1C{ch}',S.Poly(u,u,modulus=19),0,ch,-3)
out('C1',S.Poly(u,u,modulus=19),0,1,0)
