from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
M=2255;ks=[7,8,9,10,13,14,18];g=6
for b,c,d,r,s,u in [(9,9,10,6,9,6),(11,11,8,8,8,5),(5,0,11,5,0,11),(1,0,16,16,16,0)]:
 qi=-9*(15*c*d+2*c*c)*b+d*b*b+6*b**3
 K=(7*qi+16*(15*c*d+2*c*c)-55*d+6)*g%19
 vals=[1,b,c,d,u,r,s];ix=list(dict.fromkeys(x for x in vals if x));W={k:(ix.index(z) if z else None) for k,z in zip(ks,vals)}
 R=HasseDDRing(8,K,(0,1),precision=7);O=(1,);Z=(0,);R.hasse_mark=W[7];R.pairs=[]
 def F(V):return R.evaluation(M,W,V,[1]*len(ix),7)
 V=[R.monomial((x,),0) for x in ix];off=[9]+[12]*len(ix)+[11]
 assert all(not any(R.digit(x,j)) for x,o in zip(F(V),off) for j in range(o+1))
 for n in range(1,20):
  B=[R.digit(x,o+n) for x,o in zip(F(V),off)]
  L=[]
  for j in range(len(V)):
   T=V[:];T[j]=R.add(T[j],R.monomial(O,n));L.append([R.fadd(R.digit(x,o+n),v,-1) for x,o,v in zip(F(T),off,B)])
  P,C,A=solve(R,list(map(list,zip(*L))),B)
  assert len(P)==len(V),(vals,n,P)
  if C is None:print(vals,'K',K,'reject',n,flush=True);break
  V=[R.add(x,R.monomial(v,n)) for x,v in zip(V,C)]
 else:print('OPEN',vals)
