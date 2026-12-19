from pivot_lift_hasse_dd import HasseDDRing
from itertools import combinations
s=open('mult7_m2_b12_half_all.py').read()
exec(s[:s.index('def powr')])
for M,K,r in [(2595,11,[15,15,18,11,0]),(1315,4,[18,2,18,11,0])]:
 ks=[k for k in range(7,19) if M>>(k-7)&1];ix=list(dict.fromkeys(x for x in r if x));W={k:None if not v else ix.index(v) for k,v in zip(ks,r)}
 R=HasseDDRing(9,K,(0,1),precision=4);R.hasse_mark=W[7];R.pairs=[]
 def F(V):return R.evaluation(M,W,V,[1]*len(ix),7)
 V=[R.monomial((q,),0) for q in ix];O=(1,);Z=(0,)
 off=[10]+[12]*len(ix)+[11]
 start=[[(j,R.digit(x,j)) for j in range(a+1) if any(R.digit(x,j))] for x,a in zip(F(V),off)]
 print(M,'start',start,flush=True)
 assert not any(start)
 for n in range(1,9):
  b=[R.digit(x,i+n) for x,i in zip(F(V),off)];M0=[]
  for j in range(len(V)):
   T=V[:];T[j]=R.add(T[j],R.monomial(O,n))
   M0.append([R.fadd(R.digit(x,i+n),y,-1) for x,i,y in zip(F(T),off,b)])
  N=list(map(list,zip(*M0)));k,c,A=solve(R,N,b)
  print('h',n,'rank',len(k),'of',len(V),'forcing',b,'solution',c,'matrix',N if n==1 else None,flush=True)
  if c is None or len(k)!=len(V):break
  V=[R.add(x,R.monomial(y,n)) for x,y in zip(V,c)]
