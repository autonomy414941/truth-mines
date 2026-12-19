exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from subprocess import run,TimeoutExpired
from pathlib import Path
Y=S.symbols('y:3');xx=[0,1,*Y]
for js in product(range(5),repeat=4):
 if set(js)-{0,1}!={2,3,4} or not js.index(2)<js.index(3)<js.index(4):continue
 id0=''.join(map(str,js));old=Path('223-outer-m4-'+id0+'-equal.gb')
 if old.exists() and old.read_text().strip()=='1':continue
 Z=dict(zip(V,[xx[j] for j in js]))
 for i,root in enumerate((*xx,f)):
  yy=Y+((f,) if root==f else ())
  D=S.prod(t-y for y in xx[1:])*((t-f) if root==f else 1)
  q=S.Poly(Q.subs(Z),t,*yy,modulus=19)
  R=q.rem(S.Poly(D,t,*yy,modulus=19)).as_expr()
  rows=[R.coeff(t,j) for j in range(S.degree(D,t))]+[HH.subs(Z).subs(f,root)]
  data='\n'.join(str(r).replace('**','^') for r in rows if r)+'\n'
  fn=f'223-m4s-{id0}-{i}'
  Path(fn+'.in').write_text(data)
  try:pr=run(['./flat_gb',*map(str,yy)],input=data,text=True,capture_output=True,timeout=4,check=True)
  except TimeoutExpired:print(id0,i,'timeout',flush=True);continue
  Path(fn+'.gb').write_text(pr.stdout)
  print(id0,i,'unit' if pr.stdout.strip()=='1' else 'GB '+str(len(pr.stdout.splitlines())),flush=True)
