from m5_native_ring import FastExt
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
for bindex in (1,2):
 R=FastExt(6,(14,),(0,1),precision=5);R.hasse_mark=0;R.pairs=[(1,2)]
 W={7:0,8:bindex,9:None,10:None,11:None,12:1,16:2}
 F=lambda V:R.evaluation(575,W,V,[1,1,1],7)
 off=[7,12,12,12,11,11];V=[R.monomial((x,),0) for x in (4,1,1)]
 for n in range(1,9):
  assert all(not any(R.digit(y,j)) for y,i in zip(F(V),off) for j in range(i+n))
  B=[R.digit(y,i+n) for y,i in zip(F(V),off)];J=[]
  for j in range(3):
   U=V[:];U[j]=R.add(U[j],R.monomial((1,),n))
   J.append([R.fadd(R.digit(y,i+n),w,-1) for y,i,w in zip(F(U),off,B)])
  I,C,A=solve(R,list(map(list,zip(*J))),B)
  if C is None or len(I)!=3:print(bindex,n,I,C,A);break
  V=[R.add(v,R.monomial(w,n)) for v,w in zip(V,C)]
 else:print('open',bindex)
