import sympy as S
from math import comb
from itertools import product
u,v,t=S.symbols('u v t')
D=S.GF(19).frac_field(u)
for B in product(range(4),repeat=3):
 if list(dict.fromkeys(j for j in B if j>1))!=[2,3]:continue
 A=[1]+[(0,1,u,v)[j] for j in B]
 q=[0]*4+[1]
 for i in reversed(range(4)):
  q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,5)),u,v,modulus=19).as_expr()
 K=-sum(q);Q=S.Poly(K*t**11+sum(c*t**j for j,c in enumerate(q)),t,u,v,modulus=19);P=Q.exquo(S.Poly(t-1,t,u,v,modulus=19)).as_expr()
 F=S.Poly(P.subs(t,u),v,domain=D)
 QE=S.Poly(P-P.subs(t,u),t,u,v,modulus=19).exquo(S.Poly(t-u,t,u,v,modulus=19)).as_expr()
 G=S.Poly(QE.subs(t,v),v,domain=D)
 print('start',B,F.degree(),G.degree(),flush=True)
 RR=S.Poly(S.cancel(F.resultant(G)),u,domain=S.QQ).clear_denoms(convert=True);assert RR[0]%19;R=S.Poly(RR[1].as_expr(),u,modulus=19)
 if R.is_zero:print('positive-degree generic common factor',B,flush=True);continue
 fs=R.factor_list()[1]
 print('result',B,R.degree(),[(z.degree(),k) for z,k in fs],flush=True)
 open('mult8-m4-outer-two-'+''.join(map(str,B))+'.txt','w').write(str([F.as_expr(),G.as_expr(),R.as_expr()]))
