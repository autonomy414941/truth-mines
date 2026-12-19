exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from subprocess import run,TimeoutExpired
from pathlib import Path
for i,root in enumerate((0,1,b,c,d,e,f)):
 Y=(b,c,d,e)+((f,) if root==f else ())
 D=S.prod(t-y for y in (1,b,c,d,e))*((t-f) if root==f else 1)
 p=S.Poly(Q,t,*Y,modulus=19)
 R=p.rem(S.Poly(D,t,*Y,modulus=19)).as_expr()
 F=[R.coeff(t,j) for j in range(S.degree(D,t))]
 F.append(HH.subs(f,root))
 data='\n'.join(str(g).replace('**','^') for g in F if g)+'\n'
 fn=f'223-four-split-{i}'
 Path(fn+'.in').write_text(data)
 try:out=run(['./flat_gb',*map(str,Y)],input=data,text=True,capture_output=True,timeout=20,check=True)
 except TimeoutExpired:print(i,'timeout',flush=True);continue
 Path(fn+'.gb').write_text(out.stdout)
 print(i,'unit' if out.stdout.strip()=='1' else 'GB '+str(len(out.stdout.splitlines())),flush=True)
