from collections import defaultdict
from weighted_pivot import initial_forms as F
import inspect,sympy as S
src=inspect.getsource(F).replace('return graded_form(h),graded_form(tail)','return h,tail');from math import comb;exec(src)
small=S.symbols('b c e f r')
_,Q=initial_forms(575,{7:0,8:1,9:2,10:0,11:4,12:5,16:6},[1]*8,24,96,7)
coefs=defaultdict(int)
for u,h in Q.items():
 ne=(u[0]+u[3]+u[7],u[1],u[2],u[4],u[5],u[6]);coefs[ne]+=h
groups=defaultdict(lambda:0)
for (A,*u),h in coefs.items():
 h%=19**5;p=0
 if not h:continue
 while h%19==0:p+=1;h//=19
 L=sum(u)
 if (p<=4 and A+L<=14):
  groups[p,A,L]+=h%19*S.prod(z**i for z,i in zip(small,u))
for k,v in sorted(groups.items()):
 h=S.Poly(v,*small,modulus=19).as_expr()
 if h!=0: print(k,h)
