exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from subprocess import run,TimeoutExpired
from pathlib import Path
from sys import argv
M=int(argv[1])
assert S.Poly(HH-7*(f-e)**2+5*(d-e)**2,d,e,f,modulus=19).is_zero
for js in product(range(M+1),repeat=4):
 if set(js)-{0,1}!=set(range(2,M+1)) or any(js.index(i)>js.index(i+1) for i in range(2,M)):continue
 Y=S.symbols(f'y:{M-1}');xx=[0,1,*Y];sub=dict(zip(V,[xx[j] for j in js]))
 dd,ee=xx[js[-2]],xx[js[-1]]; D=S.Poly(S.prod(t-y for y in xx[1:]),t,*Y,modulus=19)
 p=S.Poly(Q.subs(sub),t,*Y,modulus=19);rem=p.rem(D).as_expr()
 for sign in (-1,1):
  f0=ee+sign*6*(dd-ee)
  G=S.Poly(f0*p.as_expr().subs(t,f0),*Y,modulus=19).as_expr()
  rows=[rem.coeff(t,j) for j in range(D.degree(t))]+[G]
  data='\n'.join(str(g).replace('**','^') for g in rows if g)+'\n'
  fn=f'223-line-{M}-'+''.join(map(str,js))+f'-{sign:+d}'
  Path(fn+'.in').write_text(data)
  try:pr=run(['./flat_gb',*map(str,Y)],input=data,text=True,capture_output=True,timeout=80 if M==5 else 9,check=True)
  except TimeoutExpired:print(js,sign,'timeout',flush=True);continue
  Path(fn+'.gb').write_text(pr.stdout)
  print(js,sign,'unit' if pr.stdout.strip()=='1' else 'GB '+str(len(pr.stdout.splitlines())),flush=True)
