exec(open('check_mult9_223_equal_projection.py').read().split("print('projection")[0])
from subprocess import run,TimeoutExpired
for s in (-1,1):
 f0=1+s*6*(d-1)
 v=S.symbols('v')
 def finite(expr,ys=(b,c,d)):return S.Poly(expr,*ys,modulus=19)
 rows=[finite(x) for x in F[:2]]+[finite(Q.subs(t,f0)*f0*(f0-1))]
 D0=finite(D*(d-1)*d)
 for j,z in enumerate(rows):
  G=z.gcd(D0)
  while G.total_degree()>0 and not z.is_zero:
   z=z.exquo(G);G=z.gcd(D0)
  rows[j]=z
 # Also rule out the artificial rows with coincident designated new ratios.
 sep=(b-c)*(b-d)*(c-d)*b*c*(b-1)*(c-1)
 xyz=(b,c,d,v)
 sat=finite(v*D0.as_expr()*sep-1,xyz)
 fn=f'223-pl-{s:+d}';Path(fn+'.in').write_text('\n'.join(str(z.as_expr()).replace('**','^') for z in [*rows,sat])+'\n')
 try:out=run(['./flat_gb',*map(str,xyz)],input=Path(fn+'.in').read_text(),text=True,capture_output=True,timeout=45,check=True)
 except TimeoutExpired:print(s,'timeout',flush=True);continue
 Path(fn+'.gb').write_text(out.stdout)
 print(s,'unit' if out.stdout.strip()=='1' else 'GB '+str(len(out.stdout.splitlines())),flush=True)
