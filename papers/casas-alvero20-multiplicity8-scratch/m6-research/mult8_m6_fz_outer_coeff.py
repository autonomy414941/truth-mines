import sympy as S
from math import comb
from pathlib import Path
t,y,z,e,c=S.symbols('t y z e c')
for mode in (1,0):
 q4=4 if mode else 0
 q3=z if mode else -3
 q2=-11*q3*y-66*q4*y*y-1001*y**4
 q=[0,0,q2,q3,q4,0,1]
 r1=sum(q)
 num=S.Poly(sum(q[j]*y**j for j in range(2,7))-r1*y**11,y,z,modulus=19)
 den=S.Poly(y**11-y,y,z,modulus=19)
 lin=S.Poly(y*(y-1),y,z,modulus=19);D=den.exquo(lin).as_expr();U=num.exquo(lin).as_expr()
 L=-U-D*r1
 Q=[0,U,*[D*w for w in q[2:]]]
 P=L*t**10+sum(v*t**(i-1) for i,v in enumerate(Q) if i)
 H8=sum(comb(8+i,8)*Q[i]*t**(i-1) for i in range(1,7))
 H9=sum(comb(8+i,9)*Q[i]*t**(i-1) for i in range(1,7))
 H11=sum(comb(8+i,11)*Q[i]*t**(i-3) for i in range(3,7))
 out=[P,H8,H9,H11,0,Q[1],Q[3],1,D,y,y-1,1,1,1,1,1]
 P=[S.Poly(S.sympify(h).subs({y:e,z:c}),t,e,c,modulus=19).as_expr() for h in out]
 print(mode,[(S.Poly(z,t,e,c,modulus=19).total_degree(),len(S.Poly(z,t,e,c,modulus=19).terms())) for z in P[:9]],flush=True)
 Path(f'mult8-m6-fz-outer-coeff-{mode}.in').write_text('\n'.join(str(v).replace('**','^') for v in P)+'\n')
