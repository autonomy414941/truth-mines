from collections import defaultdict
from weighted_pivot import initial_forms as F
import inspect,sympy as S
src=inspect.getsource(F).replace('return graded_form(h),graded_form(tail)','return h,tail');from math import comb;exec(src)
a,d,b,c,e,f,r=S.symbols('a d b c e f r');small=(b,c,e,f,r)
_,Q=initial_forms(575,{7:0,8:1,9:2,10:3,11:4,12:5,16:6},[1]*8,24,96,7)
coefs=defaultdict(int)
for u,h in Q.items():
 for v,i in [(6,0),(-5,3)]:
  ne=list(u[:-1]);ne[i]+=u[-1];coefs[tuple(ne)]+=v*h
groups=defaultdict(lambda:0)
for u,h in coefs.items():
 A=u[0]+u[3];L=sum(u)-A
 h%=19**5;p=0
 if not h:continue
 while h%19==0:p+=1;h//=19
 if p<=4 and A+L<=14:
  groups[p,A,L]+=h%19*d**u[3]*S.prod(z**u[j] for z,j in zip(small,(1,2,4,5,6)))
for k,v in sorted(groups.items()):
 if k in ((0,12,0),(1,5,1),(1,4,2),(1,7,0),(1,6,0)) or (k[0]==2 and k[1]+k[2]<6):
  print(k, 'poly',S.Poly(v,d,*small,modulus=19).as_expr())
  for delta in (1,7,11): print('  delta',delta,S.Poly(v.subs(d,delta),*small,modulus=19).as_expr())
