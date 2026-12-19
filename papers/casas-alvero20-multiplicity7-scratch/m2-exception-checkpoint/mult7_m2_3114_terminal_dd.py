from itertools import combinations
from collections import Counter
from pivot_lift_hasse_dd import HasseDDRing
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace('R=HasseDDRing(2*self.e,self.K,self.pol)','R=HasseDDRing(2*self.e,self.K,self.pol,precision=20)').replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
m=3114;ks=[8,10,12,17,18];C=Counter()
def tests(F,K,O,Z,P,root,allow0,bound,simple0=False):
 R=HasseDDRing(10,K,F,precision=20);R.hasse_mark=None;R.pairs=[]
 def layouts(i,L,n):
  if i==len(P):yield L;return
  r=P[i]
  if r is None:yield from layouts(i+1,L+[None],n);return
  if r==root:
   if allow0:yield from layouts(i+1,L+[None],n)
   for j in range(min(bound,n+1)):yield from layouts(i+1,L+[(r,j)],max(n,j+1))
  else:
   if simple0 and r==Z:yield from layouts(i+1,L+[None],n)
   yield from layouts(i+1,L+[(r,0)],n)
 for L in layouts(0,[],0):
  U=list(dict.fromkeys(x for x in L if x is not None));X=[x for x,j in U];W=dict(zip(ks,[U.index(t) if t is not None else None for t in L]))
  if len(U)==0:
   h=R.reject(m,W,[],[],[11],26,7)
  else:
   R.pairs=[(i,j) for i,j in combinations(range(len(U)),2)]
   off=[11]+[11]*len(U)+[11]*len(R.pairs)
   try:
    h=rk(R,m,W,[1]*len(U),X,off,8,7)
    if h=='not-singular':h=R.reject(m,W,[1]*len(U),X,off,26,7)
   except (AssertionError,StopIteration):h='engine'
  good=isinstance(h,tuple) and (isinstance(h[0],int) and isinstance(h[1],tuple) or h==(1,2) or h[0]=='half-next' and h[1]==2)
  C[good]+=1
  if not good:print('open',F,K,L,h,flush=True)
for l in open('mult7-m2-3106-terminal-fields.out'):
 d,*v=map(int,l.split());F=tuple(v[:d+1]);g=tuple(v[2*d+1:]);O=(1,)+(0,)*(d-1);Z=(0,)*d
 tests(F,3,O,Z,[O,O,O,g if any(g) else None,O],O,False,2)
F=(0,1);O=(1,);Z=(0,)
for g in [Z,O]:tests(F,3,O,Z,[Z,Z,Z,g,Z],Z,True,2)
for l in open('mult7-m2-3114-terminal-fields.out'):
 d,*v=map(int,l.split());F=tuple(v[:d+1]);g=tuple(v[2*d+1:]);O=(1,)+(0,)*(d-1);Z=(0,)*d
 b=(8,)+Z[1:];u=(6,)+Z[1:];tests(F,14,O,Z,[O,Z,u,g,b],b,False,2,True)
print(dict(C),flush=True)

