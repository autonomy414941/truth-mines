from m5_native_ring import FastExt,Field
from itertools import product
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
keys=set()
for l in open('m5-2207-one-more-atlas.log'):
 p=list(map(int,l.split()[1:]));j,n=p[:2]
 if (j,n)!=(1,2):continue
 P=tuple(p[2:5]);a,b,_,_,e,u,r,K,q0=[tuple(p[i:i+2]) for i in range(5,len(p),2)]
 if any(u+r) or K!=(2,0) or (P,b) in keys:continue
 keys.add((P,b)); print('base',P,b)
 z=(0,0);o=(1,0);f=Field(1,1,P);sc=lambda x,y:f.fadd(z,y,x)
 W={7:0,8:1,9:None,10:None,11:None,14:None,18:None}
 R=FastExt(14,K,P,precision=5);R.hasse_mark=0;R.pairs=[]
 F=lambda V:R.evaluation(2207,W,V,[2,2],7)
 off=[16,24,24,22];V=[R.monomial(a,0),R.monomial(b,0)]
 digit=lambda q,k:[R.digit(y,z0+k) for y,z0 in zip(q,off)]
 J=[]
 for i in range(2):
  vv=V[:];vv[i]=R.add(vv[i],R.monomial(o,1))
  J.append([R.fadd(x,y,-1) for x,y in zip(digit(F(vv),1),digit(F(V),1))])
 J=list(map(list,zip(*J)));piv,C,AP=solve(R,J,digit(F(V),1));assert piv==[0] and C is not None
 ker=[sc(-1,AP[0][1]),o]
 def move(V,w,k):return [R.add(v,R.monomial(x,k)) for v,x in zip(V,w)]
 q2=[sc(10,R.fadd(R.fadd(a,b),c,-2)) for a,b,c in zip(digit(F(move(V,ker,1)),2),digit(F(move(V,[sc(-1,x) for x in ker],1)),2),digit(F(V),2))]
 piv,C,AP=solve(R,[r+[q] for r,q in zip(J,q2)],digit(F(V),2))
 assert piv==[0,2] and C is not None
 lambdas=[e for e in product(range(19),repeat=2) if R.fmul(e,e)==C[2]]
 print('lambda2',C[2],'roots',lambdas)
 if not lambdas:
  alpha,beta=C[2]
  G=((alpha*alpha-P[1]*alpha*beta+P[0]*beta*beta)%19,0,(-2*alpha+P[1]*beta)%19,0,1)
  emb=lambda e:((e[0]-e[1]*alpha*pow(beta,-1,19))%19,0,e[1]*pow(beta,-1,19)%19,0)
  R=FastExt(14,emb(K),G,precision=5);R.hasse_mark=0;R.pairs=[]
  o,z=emb(o),emb(z);V=[R.monomial(emb(a),0),R.monomial(emb(b),0)]
  ker=[emb(x) for x in ker];C=[emb(x) for x in C]
  lambdas=[(0,1,0,0),(0,18,0,0)]
 for lam in lambdas:
  Z=move(V,[R.fmul(lam,x) for x in ker],1)
  Z=move(Z,[C[0],z],2)
  assert not any(any(x) for x in digit(F(Z),2))
  for m in range(3,13):
   assert all(not any(any(x) for x in digit(F(Z),k)) for k in range(m))
   aa=[(o,z,m),(*ker,m-1)];J1=[]
   B=digit(F(Z),m)
   for a1,b1,k in aa:J1.append([R.fadd(x,y,-1) for x,y in zip(digit(F(move(Z,[a1,b1],k)),m),B)])
   rk,c,A=solve(R,list(map(list,zip(*J1))),B)
   if len(rk)!=2 or c is None:
    print('stop',m,lam,rk,c,A,flush=True)
    break
   Z=move(move(Z,[c[0],z],m),[R.fmul(c[1],x) for x in ker],m-1)
  else:print('open',lam,flush=True)
