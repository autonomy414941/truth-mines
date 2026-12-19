from weighted_pivot import initial_forms as F
from math import comb
from collections import defaultdict
import inspect,sympy as S
exec(inspect.getsource(F).replace('return graded_form(h),graded_form(tail)','return h,tail'))
D,b,f=S.symbols('D b f')
H,Q=initial_forms(575,{7:0,8:1,9:2,10:3,11:2,12:2,16:4},[1]*6,24,96,7)
def poly(x,j):
 co=defaultdict(int)
 for z,k in Q.items():
  if z[4] or sum(z)!=6 or z[1]+z[2]!=j:continue
  dd=z[3]+(z[5] if x==3 else 0)
  co[(dd,z[1],z[2])]+=k
 return S.Poly(sum((k//19%19)*D**dd*b**u*f**v for (dd,u,v),k in co.items()),D,b,f,modulus=19).as_expr()
P=lambda z:S.Poly(z,D,b,f,modulus=19).as_expr()
qa=[poly(0,j) for j in range(4)];qd=[poly(3,j) for j in range(4)]
R=[P(6*qa[j]-5*qd[j]-(16*f*qa[j-1] if j else 0)) for j in range(4)]
print('R0,R1',R[:2])
for delta in (1,7,11):
 B=b if delta==11 else f
 V=lambda z:P(z.subs(D,delta).subs(b,B))
 D1=P(V(-qa[1])*pow(int(V(S.diff(qa[0],D)))%19,-1,19))
 print('delta',delta,'D1',D1,'quadratic',V(R[2]))
 print('cubic',P(V(R[3])+V(S.diff(R[2],D))*D1))
