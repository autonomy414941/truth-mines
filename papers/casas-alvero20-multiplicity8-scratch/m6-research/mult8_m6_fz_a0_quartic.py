from itertools import product
from math import comb
from collections import Counter
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
s=447;ks=[k for k in range(8,19) if s>>(k-8)&1];cc=Counter()
for gtuple in [(0,),(1,),(0,1,0,0,0,0)]:
 for B in [(1,0,0,0),(1,3,1,18)]:
  if len(gtuple)==6:F=(-3,-3,1,1,1,1,1)
  elif B[-1]==0:F=(1,0,1)
  else:F=(0,1)
  R=HasseDDRing(5,11,F)
  n=R.d;Z=(0,)*n;O=R.one[:n];vg=tuple(gtuple)+(0,)*(n-len(gtuple))
  V=lambda a: R.fadd(Z,O,a)
  def power(x,k):
   y=O
   while k:
    if k&1:y=R.fmul(y,x)
    x=R.fmul(x,x);k//=2
   return y
  if B[-1]==0:
   I=next(y for z in range(19) if (y:=power(R.fadd(vg if n==6 else (0,1),O,z),(19**n-1)//4))!=Z and R.fmul(y,y)==V(-1))
   P=[Z,O,V(-1),I,R.fadd(Z,I,-1)]
  else:P=[V(j) for j in [0,1,3,4,18]]
  for f,y in product(P,repeat=2):
   if f==y:continue
   for gij in ([vg] if any(vg) else P):
    if n==2 and ((f[1] or y[1] or gij[1])==18):continue
    alpha=R.fmul(R.fadd(V(5),R.fmul(vg,vg),-7),R.finv(R.fadd(Z,R.fadd(f,y,-1),11)))
    assert any(alpha)
    L=[R.fadd(Z,alpha,a) for a in B]+[O,R.fmul(alpha,f),gij if any(vg) else R.fmul(alpha,gij),R.fmul(alpha,y)]
    ww=[2,2,2,2,1,2,1 if any(vg) else 2,2]
    edges=[None if v==Z else (v,w) for v,w in zip(L,ww)];U=list(dict.fromkeys(t for t in edges if t is not None))
    W={j:(U.index(v) if v in U else None) for j,v in zip(ks,edges)}
    rr=[x for x,w in U];weights=[w for x,w in U]
    R.hasse_mark=W[8];R.pairs=[];offs=[7]+[11 if w==1 else 15 for w in weights]+[13]
    z=rk(R,s,W,weights,rr,offs,6,8)
    if z=='not-singular':z=R.reject(s,W,weights,rr,offs,6,8)
    good=isinstance(z,tuple) and (isinstance(z[0],int) and isinstance(z[1],tuple) or z==(1,2) or z[0]=='half-next' and z[1]==2)
    cc[len(gtuple),B,good]+=1
    if not good:print('open',gtuple,B,f,y,gij,z,flush=True)
  print('passed',gtuple,B,dict(cc),flush=True)
