from weighted_pivot import initial_forms as F
from math import comb
from collections import defaultdict
import inspect,sympy as S
exec(inspect.getsource(F).replace('return graded_form(h),graded_form(tail)','return h,tail'))
a,d,w,f,D,h=S.symbols('a d w f D h')
# b=c=r=f, e=f+w; x is the final Taylor argument.
H,Q=initial_forms(575,{7:0,8:1,9:1,10:2,11:3,12:1,16:1},[1]*6,24,96,7)
def poly(T,x,cut):
 co=defaultdict(int)
 for z,k in T.items():
  A=z[0]+(z[5] if x==0 else 0);d0=z[2]+(z[5] if x==2 else 0)
  for j in range(z[3]+1):
   h0=(A,d0,z[1]+z[3]-j,j)
   if 2*(A+d0)+3*(h0[2]+h0[3])<=cut:co[h0]+=k*comb(z[3],j)
 return co
def grade(co,p,wt):
 return S.Poly(sum(((k//19)%19 if p else k%19)*D**v*f**u*w**i for (a,v,u,i),k in co.items() if 2*(a+v)+3*(u+i)==wt),D,f,w,modulus=19).as_expr()
qa=poly(Q,0,21);qd=poly(Q,2,21);hh=poly(H,0,9)
P=lambda z:S.Poly(z,D,f,w,modulus=19).as_expr()
J=grade(qa,1,12)
L=grade(qa,1,13)
D1=P(-L.subs(D,7)*pow(int(S.diff(J,D).subs(D,7))%19,-1,19))
print('J',J,'D1',D1)
# Rgood = a^2(6Q(a)-5Q(d))-16 a f Q(a)+7 a^6 H1
def combrow(i):
 return P(6*grade(qa,1,i+12)-5*grade(qd,1,i+12)-16*f*grade(qa,1,i+11)+7*grade(hh,1,i+4))
print('r0',combrow(0),'r1',combrow(1),'r2',combrow(2))
print('r3',combrow(3))
print('second at D=7',P(combrow(2).subs(D,7)))
print('effective cube',P(combrow(3).subs(D,7)+S.diff(combrow(2),D).subs(D,7)*D1))

J0=J.subs(f,0);Jac=int(S.diff(J0,D).subs(D,7))%19
D2=P(-combrow(0).subs(D,7)*0-grade(qa,1,14).subs({f:0,D:7})*pow(Jac,-1,19))
R4=P(combrow(4).subs({f:0,D:7})+S.diff(combrow(2),D).subs({f:0,D:7})*D2)
print('D2',D2,'R4',R4,'R4 balanced',S.Poly(R4,w,modulus=19).rem(S.Poly(w*w-10,w,modulus=19)).as_expr())
