import sympy as S
from math import comb
from collections import Counter
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0].replace(' assert any(s)',' if not any(s):return ("integer-corner", tuple(free))'))
s=287;ks=[k for k in range(8,19) if s>>(k-8)&1];t=S.symbols('t')
def test(R,L,off):
 Z=(0,)*R.d;U=list(dict.fromkeys(x for x in L if x!=Z));W={k:(U.index(x) if x in U else None) for k,x in zip(ks,L)}
 R.pairs=[];R.hasse_mark=None;oo=[off[0]]+[off[1]]*len(U)
 a=rk(R,s,W,[1]*len(U),U,oo,9,8)
 return R.reject(s,W,[1]*len(U),U,oo,9,8) if a=='not-singular' else a
for A in [(10,4,1,1,0),(1,1,0,18,1),(18,1,0,18,1),(1,1,7,18,1),(18,1,7,18,1),(6,6,6,7,1),(18,18,18,0,1)]:
 q=[0]*5+[1]
 for i in reversed(range(5)):q[i]=-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,6))%19
 Q=S.Poly(sum(v*t**i for i,v in enumerate(q)),t,modulus=19);assert Q.nth(0) and Q.gcd(Q.diff()).degree()==0
 d,e=A[-2:];K=pow((2*(d-e)**2)%19,-1,19)
 result=test(HasseDDRing(2,K),[(x,) for x in (*A,e)],(4,7))
 print('rho1/2',A,result,flush=True)
 for f,m in [(S.Poly(t,t,modulus=19),1),*Q.factor_list()[1]]:
  k=f.degree();R=HasseDDRing(1,1,tuple(int(f.nth(i)) for i in range(k+1)),precision=20)
  v=(-int(f.nth(0))%19,) if k==1 else (0,1,*([0]*(k-2)));Z=(0,)*k;O=R.one[:k]
  B=R.fadd(R.fadd(Z,O,13*e),v,6)
  if B==Z:continue
  scale=R.fadd(Z,R.finv(B),-1)
  L=[R.fadd(Z,scale,a) for a in A]+[R.fmul(scale,v)]
  print('rho1',A,f.as_expr(),test(R,L,(2,6)),flush=True)
