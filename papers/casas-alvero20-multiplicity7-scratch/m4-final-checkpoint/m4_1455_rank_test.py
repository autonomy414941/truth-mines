from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
M=1455;ks=[7,8,9,10,12,14,15,17];g=10
for r,t,s in [(0,15,0),(0,17,1),(17,1,15)]:
 for u,P in [(0,(0,1)),(1,(0,1)),(17,(0,1)),(15,(0,1)),(None,(-8,3,-5,1)),(None,(8,5,-5,-8,1,0,1))]:
  n=len(P)-1;a=(1,)+(0,)*(n-1);z=(0,)*n
  def sc(x):return (x,)+(0,)*(n-1)
  vals=[a,z,sc(15),a,sc(r),sc(u) if u is not None else (0,1)+(0,)*(n-2),sc(t),sc(s)]
  ix=list(dict.fromkeys(x for x in vals if any(x)));W={k:(ix.index(v) if any(v) else None) for k,v in zip(ks,vals)}
  R=HasseDDRing(8,16*g%19,tuple(x%19 for x in P),precision=7);R.hasse_mark=W[7];R.pairs=[]
  def F(V):return R.evaluation(M,W,V,[1]*len(ix),7)
  V=[R.monomial(v,0) for v in ix];off=[9]+[12]*len(ix)+[11]
  B=[R.digit(x,o+1) for x,o in zip(F(V),off)]
  L=[]
  for j in range(len(V)):
   T=V[:];T[j]=R.add(T[j],R.monomial(a,1));L.append([R.fadd(R.digit(x,o+1),v,-1) for x,o,v in zip(F(T),off,B)])
  Piv,C,A=solve(R,list(map(list,zip(*L))),B)
  print(r,s,u,n,len(Piv),len(V),'inconsistent' if C is None else 'consistent',flush=True)
