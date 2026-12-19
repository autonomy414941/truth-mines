from m5_native_ring import FastExt
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
R=FastExt(21,(7,0,0),(5,0,0,1),precision=4);R.hasse_mark=0;R.pairs=[]
o=(1,0,0);z=(0,0,0);lam=(0,1,0)
W={7:0,8:1,9:1,10:2,11:2,14:2,18:2}
V=[R.monomial((1,0,0),0),R.monomial(z,0),R.monomial((7,0,0),0)]
F=lambda V:R.evaluation(2207,W,V,[3,3,3],7)
off=[24,36,36,36,33]
digit=lambda Q,m:[R.digit(y,o+m) for y,o in zip(Q,off)]
def move(V,w,k):return [R.add(v,R.monomial(x,k)) for v,x in zip(V,w)]
Z=move(V,[lam]*3,1)
assert all(not any(any(x) for x in digit(F(Z),j)) for j in range(-24,0) if min(off)+j>=0)
for m in range(3,14):
 assert all(not any(any(x) for x in digit(F(Z),j)) for j in range(m))
 cols=[([o,z,z],m),([z,o,z],m)]
 if m>=4:cols.append(([o,o,o],m-2))
 B=digit(F(Z),m)
 J=[[R.fadd(x,y,-1) for x,y in zip(digit(F(move(Z,v,k)),m),B)] for v,k in cols]
 I,C,A=solve(R,list(map(list,zip(*J))),B)
 print(m,I,C,A,flush=True)
 if C is None or len(I)!=len(cols):break
 for (v,k),a in zip(cols,C):Z=move(Z,[R.fmul(a,x) for x in v],k)
