from m5_native_ring import FastExt
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
ks=[7,8,9,10,11,14,18];o=(1,)
cases=[(17,[1,2],(0,None,1,None,None,None,None),[5,1],[1,0],4),
       (7,[1,0,7],(0,None,1,2,2,2,2),[1,1,1],[8,3,0],3),
       (7,[1,0,7],(0,1,None,2,2,2,2),[0,1,0],[5,0,16],3)]
for k,(K,res,ww,ker,Cstart,amp) in enumerate(cases):
 R=FastExt(14,(K,),(0,1),precision=5);R.hasse_mark=0;R.pairs=[]
 W=dict(zip(ks,ww));F=lambda V:R.evaluation(2207,W,V,[2]*len(V),7)
 off=[16]+[24]*len(res)+[22]; V=[R.monomial((x,),0) for x in res]
 digit=lambda q,m:[R.digit(y,o1+m) for y,o1 in zip(q,off)]
 def move(V,w,k):return [R.add(v,R.monomial((x%19,),k)) for v,x in zip(V,w)]
 free=next(i for i,(x,y) in enumerate(zip(ker,Cstart)) if x==1 and y==0)
 for lam in (amp,19-amp):
  Z=move(move(V,[lam*x for x in ker],1),Cstart,2)
  for m in range(3,12):
   assert all(not any(any(x) for x in digit(F(Z),h)) for h in range(m)),(k,lam,m)
   C=[([int(i==j) for i in range(len(V))],m) for j in range(len(V)) if j!=free]+[(ker,m-1)]
   B=digit(F(Z),m)
   J=[[R.fadd(x,b,-1) for x,b in zip(digit(F(move(Z,w,t)),m),B)] for w,t in C]
   I,L,A=solve(R,list(map(list,zip(*J))),B)
   if L is None or len(I)!=len(V):print(k,lam,m,I,L,A,flush=True);break
   for (w,t),l in zip(C,L):Z=move(Z,[x*l[0] for x in w],t)
  else:print(k,lam,'open',flush=True)
