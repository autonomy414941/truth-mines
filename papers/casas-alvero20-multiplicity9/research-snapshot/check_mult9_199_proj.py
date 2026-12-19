import sympy as S
from weighted_pivot import initial_forms
a,b,c,d,e,t,l,u=S.symbols('a b c d e t l u')
U=(a,b,c,d,e,t)
H,T=initial_forms(199,{9:0,10:1,11:2,15:3,16:4},[1]*6,7,12,9)
def ini(R,N):
 return sum(k*S.prod(x**i for x,i in zip(U,j)) for (w,p,j),k in R.items() if w==N)
P=ini(T,10)+(l-1)*t**10
for i,y in enumerate((a,b,c)):
 sub=dict.fromkeys(U[:i],0);sub[y]=1
 V=U[i+1:3]+(l,u)
 eq=[(x*P.subs(t,x)).subs(sub) for x in U[:3]]+[l*u-1]
 J=S.groebner(eq,*V,modulus=19,order='grevlex')
 print(i,len(J.polys), J.is_zero_dimensional,flush=True)
 if J.is_zero_dimensional:
  J=J.fglm('lex')
  print('lex',list(J),flush=True)
