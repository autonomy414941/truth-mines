import sympy as S
import subprocess
b,c=S.symbols('b c');B=list(map(lambda g:S.Poly(g,b,c,modulus=19),S.sympify(open('mult8-m3-a-low.gb').read())))
bc=S.Poly(B[1].as_expr(),b);C,F=bc.all_coeffs()
data=[]
for f,m in S.Poly(B[-1].as_expr(),c,modulus=19).factor_list()[1]:
 d=f.degree()
 A=S.Poly(C,c,modulus=19)%f
 if not A.is_zero:
  bv=(-S.Poly(F,c,modulus=19)*S.invert(A,f))%f
  data.append((f,bv,m))
 else:
  assert d==1
  cv=-f.nth(0)%19
  L=S.Poly(B[0].as_expr().subs(c,cv),b,modulus=19)
  for g,n in L.factor_list()[1]:
   if g.degree()==1:data.append((f,S.Poly(-g.nth(0),c,modulus=19),max(m,n)))
   else:print('nonlinear exceptional',cv,g)
t=''.join(' '.join(map(str,[f.degree(),*[f.nth(i)%19 for i in range(f.degree()+1)],*[bv.nth(i)%19 for i in range(f.degree())]]))+'\n' for f,bv,m in data)
open('mult8-m3-a-pairs.in','w').write(t)
r=subprocess.run(['./mult8_m3_a_pairs'],input=t,text=True,check=True,capture_output=True)
open('mult8-m3-a-pairs.out','w').write(r.stdout)
for (f,bv,m),line in zip(data,r.stdout.splitlines()):print(f.degree(),m, str(f.as_expr())[:22], str(bv.as_expr())[:18],line[:220] if f.degree()<=2 else [w for w in line.split() if ':' in w and len(w)<12])
