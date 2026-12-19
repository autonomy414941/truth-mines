import sympy as S
import subprocess
b,c=S.symbols('b c');B=list(map(lambda g:S.Poly(g,b,c,modulus=19),S.sympify(open('mult8-m3-a-low.gb').read())))
bc=S.Poly(B[1].as_expr(),b);C,F=bc.all_coeffs()
data=[]
I=S.Poly(c*c+1,c,modulus=19);assert I.is_irreducible
def add(f,bv,cv,m):
 d=f.degree()
 if d==1:fv=-f.nth(0)%19;f=I;bv=S.Poly(bv.eval(fv),c,modulus=19);cv=S.Poly(cv.eval(fv),c,modulus=19)
 data.append((f,bv,cv,m))
for f,m in S.Poly(B[-1].as_expr(),c,modulus=19).factor_list()[1]:
 d=f.degree()
 A=S.Poly(C,c,modulus=19)%f
 if not A.is_zero:
  bv=(-S.Poly(F,c,modulus=19)*S.invert(A,f))%f
  add(f,bv,S.Poly(c,c,modulus=19)%f,m)
 else:
  assert d==1
  cv=-f.nth(0)%19
  L=S.Poly(B[0].as_expr().subs(c,cv),b,modulus=19)
  for g,n in L.factor_list()[1]:
   g=S.Poly(g.as_expr().subs(b,c),c,modulus=19)
   add(g,S.Poly(c,c,modulus=19)%g,S.Poly(cv,c,modulus=19),max(m,n))
t=''.join(' '.join(map(str,[f.degree(),*[f.nth(i)%19 for i in range(f.degree()+1)],*[bv.nth(i)%19 for i in range(f.degree())],*[cv.nth(i)%19 for i in range(f.degree())]]))+'\n' for f,bv,cv,m in data)
open('mult8-m3-a-all.in','w').write(t)
with open('mult8-m3-a-all.in') as i,open('mult8-m3-a-all.out','w') as o:subprocess.run(['./mult8_m3_a_all'],stdin=i,stdout=o,text=True,check=True)
for (f,bv,cv,m),line in zip(data,open('mult8-m3-a-all.out')):print(f.degree(),m,str(bv.as_expr())[:18],str(cv.as_expr())[:18],[w for w in line.split() if ':' in w and len(w)<12],flush=True)
