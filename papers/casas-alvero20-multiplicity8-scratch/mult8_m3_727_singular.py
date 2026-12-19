import sympy as S
from itertools import product
exec(open('mult8_m3_727_dig.py').read().split('simple(15')[0])
exec(open('mult8_m3_b_next.py').read().split('HasseDDRing.reject=rk')[0])
t=S.symbols('t')
P0=[(14,0,17),(0,1,10),(10,1,14),(13,1,0),(17,1,13),(1,10,13),(13,10,14),(10,13,1),(14,13,14),(17,13,0),(17,14,10)]
P1=[(7,1,7),(18,1,0),(1,7,0),(0,18,7)]
for b,c,profiles in ((13,0,P0),(1,18,P1)):
 q2=-11*c;q1=-10*q2*b-55*b*b;q0=-9*q1-45*q2-165;l=-(1+q2+q1+q0)
 Q=S.Poly(t*(l*t**11+t**3+q2*t*t+q1*t+q0),t,modulus=19)
 for f,m in Q.factor_list()[1]:
  d=f.degree();Z=(0,)*d;mod=tuple(int(f.nth(i)) for i in range(d+1))
  R=HasseDDRing(8,setup(b,c),mod); R.hasse_mark=None
  def v(n):return (n%19,*Z[1:])
  a=(-int(f.nth(0))%19) if d==1 else 'a'
  for x,u,y in profiles:
   A=[1,b,c,x,a,u,y];ii=[j for j in range(2,len(A)) if A[j]==13]
   for ss in product([13,32],repeat=len(ii)):
    L=A[:]
    for j,k in zip(ii,ss):L[j]=k
    U=sorted(set(L)-{0},key=str); W={k:U.index(i) if i else None for k,i in zip(ks,L)}
    R.pairs=[(U.index(13),U.index(32))] if 13 in U and 32 in U else []
    off=[9]+[11]*len(U)+[10]*len(R.pairs)
    rr=[(0,1,*Z[2:]) if i=='a' else v(13 if i==32 else i) for i in U]
    ans=rk(R,s,W,[1]*len(U),rr,off,5,8)
    if ans=='not-singular':ans=R.reject(s,W,[1]*len(U),rr,off,5,8)
    print(b,c,str(f.as_expr()),L,ans,flush=True)
simple(15,1,[1,15,1,11,1,13,11])
