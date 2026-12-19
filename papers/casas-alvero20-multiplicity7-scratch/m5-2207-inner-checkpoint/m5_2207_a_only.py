from m5_native_ring import FastExt
import sympy as S
x=S.Symbol('x');E=lambda x:9*x**12+15*x**5+14
g=S.gcd(S.Poly(x*E(x),x,modulus=19),S.Poly(x*E(13*x),x,modulus=19))
print('gcd',g)
s=open('mult7_m2_b12_half_all.py').read();exec(s[:s.index('def powr')])
R=FastExt(7,(9,),(0,1),precision=5);R.hasse_mark=0;R.pairs=[]
W={7:0,8:None,9:None,10:None,11:None,14:None,18:None}
off=[9,12,11];V=[R.monomial((1,),0)]
F=lambda V:R.evaluation(2207,W,V,[1],7)
print('leading',[(i,j,R.digit(q,j)) for i,(q,o) in enumerate(zip(F(V),off)) for j in range(o+1) if any(R.digit(q,j))])
for m in range(1,5):
 B=[R.digit(q,o+m) for q,o in zip(F(V),off)]
 L=[R.fadd(R.digit(q,o+m),b,-1) for q,o,b in zip(F([R.add(V[0],R.monomial((1,),m))]),off,B)]
 pp,C,Z=solve(R,[[x] for x in L],B)
 print(m,pp,C,Z)
 if C is None or len(pp)!=1:break
 V=[R.add(V[0],R.monomial(C[0],m))]
