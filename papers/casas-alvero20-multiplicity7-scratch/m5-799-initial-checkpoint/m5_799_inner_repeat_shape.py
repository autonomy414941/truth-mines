from math import comb
import sympy as S
x,b,d,e=S.symbols('x b d e');W=[1,b,0,d,e];V=[b,d,e];origin={b:14,d:14,e:14}
def P(s):
 q={s:1}
 for i in range(4,-1,-1):q[i]=-sum(comb(7+j,7+i)*q[j]*W[i]**(j-i) for j in range(i+1,s+1) if j in q)
 return sum(q[j]*x**j for j in q)
F=S.Matrix([P(5).subs(x,w) for w in [1,b,d,e]]);J=F.jacobian(V).subs(origin).applyfunc(lambda x:int(x)%19)
def col(s):return [int(x)%19 for x in s]
print('J',J.tolist()); print('t',col(P(6).subs(origin).subs(x,w) for w in (1,14,14,14)))
print('w',[pow(w,12,19) for w in (1,14,14,14)])
from itertools import product
s,t=S.symbols('s t')
for pat in product(range(2),repeat=3):
 if pat[0]:continue
 vals=dict(zip(V,[(s,t)[i] for i in pat]))
 p=P(5).subs(vals,simultaneous=True);p6=P(6).subs(vals,simultaneous=True)
 def eq(p):
  return [p.subs(x,1),p.subs(x,s),S.cancel((p.subs(x,s)-p.subs(x,t))/(s-t))]
 J=S.Matrix(eq(p)).jacobian([s,t]).subs({s:14,t:14}).applyfunc(lambda x:int(x)%19)
 print(pat,'J',J.tolist(),'t',col(v.subs({s:14,t:14}) for v in eq(p6)),'w',col(v.subs({s:14,t:14}) for v in eq(x**12)),flush=True)
