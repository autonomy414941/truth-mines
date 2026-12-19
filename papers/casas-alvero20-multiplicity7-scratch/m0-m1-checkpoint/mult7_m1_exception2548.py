from itertools import product
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
mode=__import__('sys').argv[1];m=2548;ks=[9,11,12,13,14,15,18];C=Counter()
def run(F,K,B):
 U=list(dict.fromkeys(x for x in B if x is not None));W=dict(zip(ks,[U.index(x) if x is not None else None for x in B]))
 R=HasseDDRing(11,K,F,precision=20);R.pairs=[];R.hasse_mark=None
 z=R.reject(m,W,[1]*len(U),U,[12]+[12]*len(U),20,7)
 C[z[0] if z else 'open']+=1
 if not z:print('open',mode,B,flush=True)
if mode=='outer':
 l=open('mult7-m1-fields.out').read().splitlines();D,*F=map(int,l[0].split());F=tuple(F);Z=(0,)*20;O=(1,*Z[1:]);X=[Z,O]+[x for z in l[1:] if (x:=tuple(map(int,z.split())))!=O]
 R=HasseDDRing(1,1,F,precision=20);tab={v:j for j,v in enumerate(X)}
 def f19(x):
  y=O;n=19
  while n:
   if n&1:y=R.fmul(y,x)
   x=R.fmul(x,x);n//=2
  return y
 frob=[tab[f19(x)] for x in X];Q12=[R.fadd(Z,R.fmul(x,x),4) for x in X];Q13=[R.fadd(Z,R.fmul(x,x),16) for x in X]
 third={R.fadd(Z,x,-11):j for j,x in enumerate(X)}
 seen=set()
 for i,j,k in product(range(13),repeat=3):
  h=third.get(R.fadd(Q12[j],Q13[k]))
  if h is None:continue
  p=(i,j,k,h);g=p;orb=[p]
  while (g:=tuple(frob[x] for x in g))!=p:orb.append(g)
  key=min(orb)
  if key in seen:continue
  seen.add(key);B=[O]+[X[x] if x else None for x in p]+[O,O];ff=F
  if all(x is None or not any(x[1:]) for x in B):ff=(0,1);B=[(x[0],) if x is not None else None for x in B]
  run(ff,16,B)
else:
 F=(1,)*11;Z=(0,)*10;O=(1,*Z[1:])
 X=[tuple(int(i==k) for i in range(10)) for k in range(10)]+[(18,)*10]
 seen=set()
 for u in range(8):
  A0=(2 if u&1 else 0)+(1 if u&2 else 0)+(16 if u&4 else 0)
  B0=(11 if u&1 else 0)+(1 if u&2 else 0)+(5 if u&4 else 0)
  aa=(4*(5+B0)-A0)%19;bb=(16*(5+B0-A0))%19
  assert aa and bb
  for r in product(range(-1,11),repeat=4):
   _,b,c,d=r
   if b>=0 or c>=0:
    if (aa+bb)%19 or b!=c:continue
   anchor=next((x for x in r if x>=0),None)
   z=tuple((x-anchor)%11 if x>=0 else -1 for x in r);f=z;orb=[z]
   while (f:=tuple(x*8%11 if x>=0 else -1 for x in f))!=z:orb.append(f)
   z=min(orb)
   for v in product([False,True],repeat=z.count(-1)):
    k=(u,z,v)
    if k in seen:continue
    seen.add(k);it=iter(v)
    B=[Z if u&1 else None]+[X[x] if x>=0 else (Z if next(it) else None) for x in z]+[Z if u&2 else None,Z if u&4 else None]
    ff=F
    if all(x is None or not any(x[1:]) for x in B):ff=(0,1);B=[(x[0],) if x is not None else None for x in B]
    run(ff,14,B)
print(mode,dict(C),flush=True)

