from m5_native_ring import FastExt,Field
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,14,18]
profiles=(2,3,4,5,7,8)
for j,l in enumerate(open('m5-weighted-inner-profiles.log')):
 if j not in profiles:continue
 n,*v=map(int,l.split()[1:]);G=tuple(v[:n+1]);p=v[n+1:];low,*q=([tuple(p[i:i+n]) for i in range(0,5*n,n)],*([tuple(p[i:i+n]) for i in range(5*n,len(p),n)]))
 a,b,c,d,e=low
 R=Field(1,1,G);o=(1,)+(0,)*(n-1)
 de=R.fadd(d,e,-1);sq=R.fmul(de,de);K=R.finv(R.fadd(sq,sq))
 raw=low+[e,e];rr=list(dict.fromkeys(x for x in raw if any(x)));W={k:(rr.index(x) if any(x) else None) for k,x in zip(ks,raw)}
 R=FastExt(2,K,G,precision=7);R.hasse_mark=W[7];R.pairs=[]
 def F(V):return R.evaluation(2207,W,V,[1]*len(V),7)
 offsets=[4]+[7]*len(rr)+[6]
 V=[R.monomial(x,0) for x in rr]
 for m in range(1,6):
  if any(any(R.digit(q,k)) for q,o1 in zip(F(V),offsets) for k in range(o1+m)):
   print('leading',j,m,[(i,k,R.digit(q,k)) for i,(q,o1) in enumerate(zip(F(V),offsets)) for k in range(o1+m) if any(R.digit(q,k))]);break
  B=[R.digit(q,o1+m) for q,o1 in zip(F(V),offsets)];L=[]
  for i in range(len(V)):
   T=V[:];T[i]=R.add(T[i],R.monomial(o,m))
   L.append([R.fadd(R.digit(q,o1+m),w,-1) for q,o1,w in zip(F(T),offsets,B)])
  ps,C,A=solve(R,list(map(list,zip(*L))),B)
  if len(ps)!=len(V):print('rank',j,m,len(ps),len(V),C is None);break
  if C is None:print('reject',j,m);break
  V=[R.add(x,R.monomial(w,m)) for x,w in zip(V,C)]
 else: print('open',j)
