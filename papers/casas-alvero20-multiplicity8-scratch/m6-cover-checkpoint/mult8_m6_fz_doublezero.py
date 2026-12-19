from itertools import combinations
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
s=447;ks=[8,9,10,11,12,13,15,16];C=Counter()
for l in open('mult8-m6-fz-doublezero-fields.out'):
 n,*v=map(int,l.split());F=tuple(v[:n+1]);d=tuple(v[n+1:2*n+1]);g=tuple(v[2*n+1:]);Z=(0,)*n;O=(1,)+Z[1:]
 R=HasseDDRing(5,3,F,precision=20);R.hasse_mark=0
 P=[O,Z,O,O,O,Z,g,Z]
 def layouts(i,L,m):
  if i==8:yield L;return
  r=P[i]
  if r==Z:
   yield from layouts(i+1,L+[None],m)
   for j in range(min(2,m+1)):yield from layouts(i+1,L+[(r,j)],max(m,j+1))
  else:yield from layouts(i+1,L+[(r,0)],m)
 for L in layouts(0,[],0):
  U=list(dict.fromkeys(w for w in L if w is not None));X=[x for x,j in U];W=dict(zip(ks,[U.index(a) if a is not None else None for a in L]))
  R.pairs=[(i,j) for i,j in combinations(range(len(U)),2) if X[i]==X[j]]
  off=[6]+[11]*len(U)+[10]*(len(R.pairs)+1)
  try:
   z=rk(R,s,W,[1]*len(X),X,off,8,8)
   if z=='not-singular':z=R.reject(s,W,[1]*len(X),X,off,8,8)
  except (AssertionError,StopIteration):z='engine'
  good=isinstance(z,tuple) and (isinstance(z[0],int) and isinstance(z[1],tuple) or z==(1,2) or z[0]=='half-next' and z[1]==2)
  C[(n,good)]+=1
  if not good:print('open',n,g,L,z,flush=True)
 print('factor',g,dict(C),flush=True)

