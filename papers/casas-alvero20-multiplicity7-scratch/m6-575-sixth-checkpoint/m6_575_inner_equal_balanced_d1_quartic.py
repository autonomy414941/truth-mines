from weighted_pivot import initial_forms as F
from math import comb
from collections import defaultdict
import inspect,sympy as S
exec(inspect.getsource(F).replace('return graded_form(h),graded_form(tail)','return h,tail'))
a,d,w,f,D,h=S.symbols('a d w f D h')

H,Q=initial_forms(575,{7:0,8:1,9:None,10:0,11:2,12:None,16:None},[1]*4,24,96,7)
B=S.symbols("B")
def gen(T,wt):
 co=defaultdict(int)
 for (a,b,e,x),h in T.items():co[a+x,b+e]+=h*2**e
 return S.Poly(sum((h//19%19)*B**m for (a,m),h in co.items() if 2*a+3*m==wt),B,modulus=19)
def res(wt):return gen(Q,12+wt)+10*gen(H,4+wt)
for n in range(5):
 v=res(n);print(n,v.as_expr(),v.rem(S.Poly(B**2-12,B,modulus=19)).as_expr())
