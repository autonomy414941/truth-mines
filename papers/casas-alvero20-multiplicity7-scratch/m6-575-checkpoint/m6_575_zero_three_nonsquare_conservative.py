from m5_native_ring import FastExt
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
for e,f in [(1,0),(0,1)]:
 for u in [(0,1),(0,18)]:
  R=FastExt(12,(8,0),(6,0,1),precision=5);R.hasse_mark=0;R.pairs=[]
  W={7:0,8:1,9:None,10:1,11:(2 if e else None),12:(2 if f else None),16:(2 if f else None)}
  F=lambda V:R.evaluation(575,W,V,[2,2,3],7)
  V=[R.monomial(x,0) for x in [(1,0),(4,0),u]];off=[18,24,24,24,22]
  for n in range(1,8):
   assert all(not any(R.digit(q,j)) for q,a in zip(F(V),off) for j in range(a+n)),(e,f,u,n)
   B=[R.digit(q,a+n) for q,a in zip(F(V),off)]
   J=[]
   for i in range(3):
    T=V[:];T[i]=R.add(T[i],R.monomial((1,0),n));J.append([R.fadd(R.digit(q,a+n),w,-1) for q,a,w in zip(F(T),off,B)])
   I,C,A=solve(R,list(map(list,zip(*J))),B)
   if len(I)!=3 or C is None:print(e,f,u,n,I,C,A,flush=True);break
   V=[R.add(x,R.monomial(w,n)) for x,w in zip(V,C)]
  else:print('open',e,f,u)
