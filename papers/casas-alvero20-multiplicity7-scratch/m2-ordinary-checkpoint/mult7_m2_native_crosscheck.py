from itertools import islice
from pivot_lift_hasse_dd import HasseDDRing
from collections import Counter
import subprocess
fc=Counter()
for mode in ('b0','b1','balg-0'):
 proot='mult7-m2-'+mode+'-fields.out'
 f=open(proot)
 h=list(map(int,next(f).split()));d=h[0];z=(0,)*d;o=(1,*z[1:])
 if mode.startswith('balg'):
  P=tuple(h[2:3+d]);b=tuple(h[3+d:]);assert len(P)==d+1 and len(b)==d
  roots=[z,o,b]+[r for l in f if (r:=tuple(map(int,l.split()[1:]))) not in (o,b)]
 else:
  P=tuple(h[1:] or map(int,next(f).split()));assert len(P)==d+1
  roots=[z,o]+[r for l in f if (r:=tuple(map(int,l.split())))!=o]
 F1=d
 cases=0
 for l in islice(open('mult7-m2-'+mode+'-candidates.out'),0,100,3):
  m,q,g,n,*r=map(int,l.split());ks=r[:n];r=r[n:]
  if mode=='balg-0' and any(roots[j]==(2,*z[1:]) for j in r):continue
  ix=list(dict.fromkeys(j for j in r if j))
  w={k:(ix.index(j) if j else None) for k,j in zip(ks,r)}
  R=HasseDDRing(10,({'b0':16,'b1':10,'balg-0':1}[mode]*g)%19,P,precision=2);R.hasse_mark=w[7];R.pairs=[]
  v=[roots[i] for i in ix]
  a=R.reject(m,w,[1]*len(ix),v,[11]+[12]*len(ix)+[11],4,7)
  kind=('balg' if mode.startswith('balg') else mode)
  seed='b1' if kind=='balg' else kind
  cli=[f'./mult7_m2_{kind}_native_complete',proot,f'mult7-m2-{seed}-seed.in']
  if kind=='balg':cli+=['1']
  out=subprocess.run(cli,input=l,text=True,capture_output=True,check=True)
  assert not out.stdout and int(out.stderr.split()[0])==a[0]+1,(out,a)
  print(mode,m,','.join(map(str,r)),a,flush=True)
  fc[mode]+=1
  if fc[mode]>=4:break
print(fc)
