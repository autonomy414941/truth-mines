exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from subprocess import run,TimeoutExpired
from pathlib import Path
from sys import argv
mmax=int(argv[1]) if len(argv)>1 else 3
for js in sorted(product(range(mmax+1),repeat=4),key=lambda j:max(j)):
 m=max(js)
 if m<3 or (len(argv)>2 and m!=mmax):continue
 if set(js)-{0,1}!=set(range(2,m+1)) or any(js.index(i)>js.index(i+1) for i in range(2,m)):continue
 Y=S.symbols(f'y:{m-1}');xx=[0,1,*Y]; Z0=dict(zip(V,[xx[j] for j in js]))
 p=S.Poly(Q.subs(Z0),t,*Y,modulus=19)
 den=S.Poly(S.prod(t-x for x in xx[1:]),t,*Y,modulus=19)
 r=p.rem(den).as_expr()
 F=[r.coeff(t,i) for i in range(den.degree(t))]
 w=S.Poly(HH.subs(Z0),f)
 A,B,C=[S.Poly(w.nth(j),*Y,modulus=19) for j in (2,1,0)]
 ai=pow(int(A.as_expr()),-1,19)
 p0,p1=S.Poly(0,*Y,modulus=19),S.Poly(0,*Y,modulus=19)
 for j in range(p.degree(t)+1,-1,-1):
  pj=S.Poly(p.as_expr().coeff(t,j-1),*Y,modulus=19) if j>1 else S.Poly(0,*Y,modulus=19)
  p0,p1=pj-ai*C*p1,p0-ai*B*p1
 H7=(A*p0*p0-B*p0*p1+C*p1*p1).as_expr()
 for mode,x in [('equal',H7),('zero',p.as_expr().subs(t,0)),('double',S.diff(p.as_expr(),t).subs(t,xx[js[-1]]))]:
  if mode=='zero' and js[-1]!=0:continue
  if mode=='double' and js[-1]==0:continue
  data='\n'.join(str(z).replace('**','^') for z in [*F,x] if z)+'\n'
  name='223-outer-native-good-'+''.join(map(str,js))+'-'+mode
  Path(name+'.in').write_text(data)
  try:raw=run(['./flat_gb',*map(str,Y)],input=data,text=True,capture_output=True,timeout=5,check=True)
  except TimeoutExpired:print(js,mode,'timeout',flush=True);continue
  Path(name+'.gb').write_text(raw.stdout)
  print(js,mode,'unit' if raw.stdout.strip()=='1' else 'GB '+str(len(raw.stdout.splitlines())),flush=True)
