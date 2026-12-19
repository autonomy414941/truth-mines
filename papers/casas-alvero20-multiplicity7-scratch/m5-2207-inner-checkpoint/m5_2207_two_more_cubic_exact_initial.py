from m5_native_ring import FastExt
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
R=FastExt(21,(7,0,0),(17,0,0,1),precision=4);R.hasse_mark=0;R.pairs=[]
o=(1,0,0);z=(0,0,0);lam=(0,1,0)
W={7:0,8:1,9:1,10:2,11:2,14:2,18:2}
V=[R.monomial((1,0,0),0),R.monomial(z,0),R.monomial((7,0,0),0)]
F=lambda V:R.evaluation(2207,W,V,[3,3,3],7)
off=[24,36,36,36,33]
digit=lambda Q,m:[R.digit(y,o+m) for y,o in zip(Q,off)]
def move(V,w,k):return [R.add(v,R.monomial(x,k)) for v,x in zip(V,w)]
B=digit(F(V),3)
X=digit(F(move(V,[o]*3,1)),3)
D=[R.fadd(x,b,-1) for x,b in zip(X,B)]
J=[]
for i in range(2):
 v=[z]*3;v[i]=o
 J.append([R.fadd(x,b,-1) for x,b in zip(digit(F(move(V,v,3)),3),B)])
I,C,A=solve(R,[row+[d] for row,d in zip(map(list,zip(*J)),D)],B)
print(I,C,A)
