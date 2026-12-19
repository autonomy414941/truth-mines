import sympy as S
from pathlib import Path
from subprocess import run,TimeoutExpired
from sys import argv
from math import comb
t,b,c,d,e=S.symbols('t b c d e')
p=lambda g:S.Poly(g,t,b,c,d,e,modulus=19)
for sign in map(int,argv[1:] or ('-1','1')):
 f=e+sign*6*(d-e);roots=(1,b,c,d,e,f);D=p(S.prod(t-x for x in roots))
 L=p(t**10).rem(D).as_expr()
 coeff=[L.coeff(t,i) for i in range(6)]
 F=[S.Poly(sum(comb(9+i,9+j)*coeff[i]*x**(i-j) for i in range(j,6)),b,c,d,e,modulus=19) for j,x in enumerate(roots[:5])]
 print(sign,'row degrees and terms',[(g.total_degree(),len(g.terms())) for g in F],flush=True)
 inp='\n'.join(str(g.as_expr()).replace("**","^") for g in F)+'\n'
 fn=f'223-interp-{sign:+d}'
 Path(fn+'.in').write_text(inp);Path(fn+'.sep').write_text(str(S.prod(roots)*S.prod(x-y for i,x in enumerate(roots) for y in roots[i+1:])*coeff[-1]))
 try:pr=run(['./flat_gb','b','c','d','e'],input=inp,text=True,capture_output=True,timeout=105,check=True)
 except TimeoutExpired as err:print(sign,'timeout tail',str(err.stderr)[-340:],flush=True);continue
 print(sign,'unit' if pr.stdout.strip()=='1' else 'GB '+str(len(pr.stdout.splitlines())),flush=True)
 Path(fn+'.gb').write_text(pr.stdout)
