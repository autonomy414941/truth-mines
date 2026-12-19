exec(open('mult8_m2_1595_init.py').read().split('for p,')[0])
from subprocess import run,TimeoutExpired
from pathlib import Path
for i,(p,_) in enumerate(V.factor_list()[1]):
 G=[p.as_expr(),*[x*Q.subs(t,x) for x in (a,b,c)],h]
 X=(a,b,c,v)
 if p.degree()==1:
  v0=-int(p.monic().TC())%19
  G=[g.subs(v,v0) for g in G];X=X[:3]
 F='\n'.join(str(S.Poly(g,*X,modulus=19).as_expr()).replace('**','^') for g in G if g)+'\n'
 fn=f'1595-{i}';Path(fn+'.in').write_text(F)
 try:r=run(['./flat_gb',*map(str,X)],input=F,text=True,capture_output=True,timeout=28,check=True)
 except TimeoutExpired: print(i,p.degree(),'timeout',flush=True);continue
 Path(fn+'.gb').write_text(r.stdout);print(i,p.degree(),'unit' if r.stdout.strip()=='1' else f'GB {len(r.stdout.splitlines())}',flush=True)
