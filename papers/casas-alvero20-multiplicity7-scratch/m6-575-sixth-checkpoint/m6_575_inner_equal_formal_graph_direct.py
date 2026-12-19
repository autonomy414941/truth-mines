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

t=S.symbols("t")
def norm(u):return S.Poly(u,t,modulus=19).as_expr()
qa=[poly(0,j) for j in range(7)];qd=[poly(3,j) for j in range(7)]
for delta,b0,f0 in [(1,1,1),(7,1,1),(11,1,1),(11,1,0),(1,0,0),(7,0,0),(11,0,0)]:
 J=sum(P(u).subs({b:b0,f:f0})*t**j for j,u in enumerate(qa))
 H=sum(P(u).subs({b:b0,f:f0})*t**j for j,u in enumerate(qd))
 T=delta;Jac=int(S.diff(J,D).subs({D:delta,t:0}))%19
 for n in range(1,7):
  a=S.Poly(J.subs(D,T),t,modulus=19).nth(n);T=norm(T-a*pow(Jac,-1,19)*t**n)
 out=S.Poly(H.subs(D,T),t,modulus=19)
 if delta==1:print("DIRECT",S.Poly(J.subs(D,1),t,modulus=19).as_expr())
 print(delta,b0,f0,"first terms",[(n,int(out.nth(n))) for n in range(1,7) if out.nth(n)])
