import sympy as S
from math import comb
from weighted_pivot import initial_forms
a,b,c,d,u,t=S.symbols('a b c d u t')
for s,slots in [(399,[0,1,2,3,4,3]),(1103,[0,1,2,3,3,3])]:
 ks=[k for k in range(8,19) if s>>(k-8)&1]
 H,T=initial_forms(s,dict(zip(ks,slots)),[1]*6,7,13,8)
 coef=[0]*20
 for i in range(18,1,-1):
  if i<8 or i in ks:coef[i]=(-comb(20,i)//19-sum(comb(k,i)*coef[k] for k in range(i+1,19)))%19
 g4=(comb(20,12)//19+sum(comb(k,12)*coef[k] for k in range(12,19)))%19
 L=min(w for w,v,e in H)
 print(s,'initial',L,flush=True)
 for cc,dd in [(0,13),(1,7)]:
  q3=-12*dd;q2=-11*cc*q3-66*cc*cc;K=-(1+q3+q2)
  Q=lambda t:S.Poly(t*(K*t**11+t**4+q3*t**3+q2*t*t),t,modulus=19)
  F=S.Poly(sum(g*pow((K*g4)%19,-v,19)*S.prod(x**j for x,j in zip((0,1,cc,dd,u,0),e)) for (w,v,e),g in H.items() if w==L),u,modulus=19)
  print(cc,dd,F.as_expr(),S.gcd(F,Q(u)).as_expr(),K*g4%19,flush=True)
