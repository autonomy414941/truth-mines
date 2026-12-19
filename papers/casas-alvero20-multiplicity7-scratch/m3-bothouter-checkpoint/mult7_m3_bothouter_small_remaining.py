import sys
from itertools import product
mode=int(sys.argv[1])
for l in open('mult7-m3-bothouter-small-cubic.out'):
 if l.startswith('open '):
  _,t,j,m,n,*v=l.split();j,m,n=map(int,(j,m,n))
  if j!=mode:continue
  v=list(map(int,v));J=[i for i,x in enumerate(v) if x==-1]
  for t in product(range(13),repeat=len(J)):
   for i,x in zip(J,t):v[i]=x
   print(m,n,*v)
