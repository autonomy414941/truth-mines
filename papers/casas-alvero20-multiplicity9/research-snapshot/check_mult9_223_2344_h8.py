exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from subprocess import run,TimeoutExpired
from pathlib import Path
ys=S.symbols('y:3');B,C,D=ys
H8=ini(H,8).subs({a:1,b:B,c:C,d:D,e:D,f:D,g:D},simultaneous=True)
print(H8,flush=True)
p=Path('223-line-4-2344--1.gb').read_text()+str(H8).replace('**','^')+'\n'
Path('223-2344-h8.in').write_text(p)
out=run(['./flat_gb',*map(str,ys)],input=p,text=True,capture_output=True,timeout=70,check=True)
Path('223-2344-h8.gb').write_text(out.stdout)
print(out.stdout[:300],len(out.stdout.splitlines()),flush=True)
