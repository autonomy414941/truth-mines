from math import comb
import sympy as S
x=S.symbols('x');v=S.symbols('a:6')
def words(n,c=0):
 if not n:yield ();return
 for i in range(c+2):
  for w in words(n-1,max(i,c)):yield (i,)+w
from collections import Counter
C=Counter()
for word in words(5):
 r=max(word)
 if r==0:continue
 roots=[0,1]+list(v[2:r+1]); W=[roots[i] for i in word];vars=list(v[2:r+1])
 if r>=4:
  if r==4:
   extra=12*W[4]-sum(roots[1:])
   P=S.Poly(S.prod(x-y for y in roots[1:]+[extra]),x)
  else:
   # Substitute one independent root in the linear equation sum(roots)=12*w4.
   eq=sum(roots[1:])-12*W[4];Y=vars[-1];val=S.solve(eq,Y)[0]
   roots=[S.sympify(y).subs(Y,val) for y in roots]
   W=[roots[i] for i in word];vars.pop()
   P=S.Poly(S.prod(x-y for y in roots[1:]),x)
  es=[S.expand(sum(comb(7+j,7+i)*P.nth(j)*W[i]**(j-i) for j in range(i,6))) for i in range(4)]
 else:
  q={5:1}
  for i in range(4,-1,-1):
   q[i]=-sum((comb(7+j,7+i)%19)*q[j]*W[i]**(j-i) for j in range(i+1,6))
  es=[S.expand(sum(q[j]*w**j for j in range(6))) for w in roots[1:]]
 es=[S.together(k).as_numer_denom()[0] for k in es]
 if vars:
  G=S.groebner(es,*vars,modulus=19,order='grevlex')
  if list(G)==[1]:C[r,'empty']+=1;continue
  C[r,'live']+=1;print(word,'live',vars,[(g) for g in (G.fglm('lex') if G.is_zero_dimensional else G)],flush=True)
 elif any(int(k)%19 for k in es):C[r,'empty']+=1;continue
 else:C[r,'live']+=1;print(word,'live-fixed',flush=True)
print(dict(C),flush=True)
