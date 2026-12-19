from pivot_lift_hasse_dd import HasseDDRing
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
data={}
for l in open('mult7-m4-singleouter-pairs.out'):
 if l.startswith('TABLE '):
  mode,d,i,j=map(int,l.split()[1:]);roots=[];data[mode]=[roots,None]
 elif l.startswith('MOD '):data[mode][1]=tuple(map(int,l.split()[1:]))
 elif l.startswith('ROOT '):roots.append(tuple(map(int,l.split()[2:])))
for l in open('mult7-m4-singleouter-cubic.out'):
 if not l.startswith('open '):continue
 _,_,mode,M,n,*v=l.split();mode,M,n=map(int,(mode,M,n));v=list(map(int,v));assert mode==7
 roots,P=data[mode];d=len(P)-1;g={367:17,1455:10}[M];O=(1,)+(0,)*(d-1)
 K=18*g%19;R=HasseDDRing(8,K,P,precision=4)
 ix=list(dict.fromkeys(j for j in v if j));ks=[k for k in range(7,19) if M>>(k-7)&1]
 W=dict(zip(ks,[None if not j else ix.index(j) for j in v]))
 R.hasse_mark=W[7];R.pairs=[]
 r=[roots[i] for i in ix];off=[9]+[12]*len(ix)+[11]
 def ev(V):return R.evaluation(M,W,V,[1]*len(ix),7)
 V=[R.monomial(x,0) for x in r]
 assert all(not any(R.digit(y,h)) for y,o in zip(ev(V),off) for h in range(o+1))
 for n in range(1,10):
  B=[R.digit(y,o+n) for y,o in zip(ev(V),off)]
  L=[]
  for j in range(len(V)):
   T=V[:];T[j]=R.add(T[j],R.monomial(O,n))
   L.append([R.fadd(R.digit(y,o+n),c,-1) for y,o,c in zip(ev(T),off,B)])
  piv,c,A=solve(R,list(map(list,zip(*L))),B)
  print(M,n,'rank',len(piv),'of',len(V),'inconsistent',c is None,flush=True)
  assert len(piv)==len(V)
  if c is None:break
  V=[R.add(x,R.monomial(y,n)) for x,y in zip(V,c)]
 else:print('OPEN',M)
