from pivot_lift_hasse_dd import HasseDDRing
from collections import Counter
s=open('mult7_m2_b12_half_all.py').read()
exec(s[:s.index('def powr')])
R=HasseDDRing(9,1,(0,1),precision=4)
M=1317
W={7:0,9:1,12:1,15:2,17:1};R.hasse_mark=0;R.pairs=[(1,2)]
O=(1,);Z=(0,)
def E(v):
 a,d,w=v
 e=R.add(d,R.mul(w,R.monomial(O,1)),-1)
 H,ea,ed,ee,dd,na=R.evaluation(M,W,[a,d,e],[1]*3,7)
 return [H,ea,R.add(ed,ea,-1),dd,na]
V=[R.monomial((1,),0),R.monomial((2,),0),R.monomial((1,),0)]
off=[12,12,12,11,11]
initial=[[(i,R.digit(x,i)) for i in range(j+1) if any(R.digit(x,i))] for x,j in zip(E(V),off)]
print('initial',initial,flush=True)
assert not any(initial)
for n in range(1,10):
 A=E(V)
 h=[R.digit(x,j+n) for x,j in zip(A,off)]
 M0=[]
 for i in range(len(V)):
  T=V[:];T[i]=R.add(T[i],R.monomial(O,n))
  M0.append([R.fadd(R.digit(x,j+n),k,-1) for x,j,k in zip(E(T),off,h)])
 J=list(map(list,zip(*M0)))
 r,c,P=solve(R,J,h)
 # Separate full-rank anchor/difference equations to justify arbitrary ramification.
 qq,_,_=solve(R,J[1:],h[1:])
 print(n,'rank',r,'anchor_rank',qq,'forcing',h,'solution',c,flush=True)
 assert len(qq)==len(V)
 if c is None:break
 V=[R.add(x,R.monomial(y,n)) for x,y in zip(V,c)]
else:print("OPEN")
