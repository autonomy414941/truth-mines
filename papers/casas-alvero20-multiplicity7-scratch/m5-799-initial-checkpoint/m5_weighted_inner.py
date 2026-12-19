from math import comb
import sympy as S
x=S.symbols('x')
for s in range(1,6):
 W=S.symbols('a:'+str(s));q={s:1}
 for i in range(s-1,-1,-1):
  q[i]=-sum((comb(7+j,7+i)%19)*q[j]*W[i]**(j-i) for j in range(i+1,s+1))
 Q=sum(q[i]*x**i for i in range(s+1))
 for j,t in enumerate(W):
  sub={k:0 for k in W[:j]};sub[t]=1
  V=W[j+1:];eq=[S.expand((w*Q.subs(x,w)).subs(sub)) for w in W if sub.get(w,1)!=0]
  if V:
   G=S.groebner(eq,*V,modulus=19,order='grevlex')
   print(s,j,'empty' if list(G)==[1] else ('finite' if G.is_zero_dimensional else 'positive'),len(G),flush=True)
   if list(G)!=[1] and s<=4:print(list(G),flush=True)
  else:print(s,j,'direct',[int(a)%19 for a in eq],flush=True)
