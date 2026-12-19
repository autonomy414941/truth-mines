exec(open('mult8_m3_1127_dig.py').read().split('simple(15')[0])
R=HasseDDRing(8,setup(1,1),(5,6,-1,6,1));R.pairs=[];R.hasse_mark=None
O=R.one[:4];Z=(0,)*4;t=(0,1,0,0)
def pwr(x,n):
 y=O
 while n:
  if n&1:y=R.fmul(y,x)
  x=R.fmul(x,x);n//=2
 return y
a=pwr(t,19**2+1);assert any(a[1:])
def f(x,C):
 y=Z
 for c in reversed(C):y=R.fadd(R.fmul(y,x),O,c)
 return y
K=[(9,1,1),(5,3,1),(-6,-9,1)]
F=[[] for _ in K]
for u in range(19):
 for v in range(19):
  x=tuple((u*o+v*w)%19 for o,w in zip(O,a))
  for i,C in enumerate(K):
   if f(x,C)==Z:F[i].append(x)
assert [len(g) for g in F]==[2,2,2]
rs=[Z,O]+sum(F,[])+[pwr(t,19**j) for j in range(4)]
x=F[2][0];y=tuple(((-10*o-16*w)*8)%19 for o,w in zip(O,x))
assert x!=y and y in rs
for v in rs:
 L=(O,O,O,v,x,y);U=sorted(set(L)-{Z});W={k:U.index(q) if q!=Z else None for k,q in zip(ks,L)}
 try:print(v,R.reject(s,W,[1]*len(U),U,[9]+[11]*len(U),6,8),flush=True)
 except StopIteration:print(v,'singular',flush=True)
