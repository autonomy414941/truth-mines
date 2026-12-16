import re
from fractions import Fraction as F
from pathlib import Path
source=Path('independent-interval-filter.py').read_text().split('for f in sorted(')[0].replace('range(35)','range(120)')
env={}
exec(compile(source,'independent interval engine','exec'),env)
test,I=env['test'],env['I']
tot=[]
for f in sorted(Path('.').glob('algebraic-cert-?.log')):
 for l in f.read_text().splitlines():
  i,k,data=l.split(' ',2);i=int(i)
  obj=re.sub(r'(-?\d+)/(\d+)',r'F(\1,\2)',data.split(' secs ')[0])
  for deg,_,h,Is in eval(obj,{'__builtins__':{},'F':F}):
   for (a,b),_ in Is:
    A,B=test(I(a),i,k),test(I(b),i,k)
    sign=lambda X: -1 if X.b<0 else 1 if X.a>0 else 0
    sa,sb=sign(A),sign(B)
    tot.append(sa*sb)
    print(i,k,deg,h,(a,b),sa,sb)
print('genuine crossings:',tot.count(-1),'same endpoint sign:',tot.count(1),'unknown sign:',tot.count(0))
