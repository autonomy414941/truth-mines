exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from subprocess import run,TimeoutExpired
from pathlib import Path
from sys import argv
mode=argv[1]
for js in product(range(5),repeat=4):
 if set(js)-{0,1}!={2,3,4} or not js.index(2)<js.index(3)<js.index(4):continue
 Y=S.symbols('y:3');xx=[0,1,*Y]; sub=dict(zip(V,[xx[j] for j in js]))
 den=S.prod(t-x for x in xx[1:])
 x0=xx[js[-1]]
 if mode=='double' and x0==0:continue
 if mode=='zero' and x0!=0:continue
 if mode=='double':den*=t-x0
 Y0=Y+(f,) if mode=='equal' else Y
 p=S.Poly(Q.subs(sub),t,*Y0,modulus=19)
 r=p.rem(S.Poly(den,t,*Y0,modulus=19)).as_expr()
 G=[r.coeff(t,j) for j in range(S.degree(den,t))]
 if mode=='equal':G.extend((HH.subs(sub),f*p.as_expr().subs(t,f)))
 if mode=='zero':G.append(p.as_expr().subs(t,0))
 data='\n'.join(str(row).replace('**','^') for row in G if row)+'\n'
 name='223-outer-m4-'+''.join(map(str,js))+'-'+mode;Path(name+'.in').write_text(data)
 try:raw=run(['./flat_gb',*map(str,Y0)],input=data,text=True,capture_output=True,timeout=8,check=True)
 except TimeoutExpired:print(js,mode,'timeout',flush=True);continue
 Path(name+'.gb').write_text(raw.stdout)
 print(js,mode,'unit' if raw.stdout.strip()=='1' else 'GB '+str(len(raw.stdout.splitlines())),flush=True)
