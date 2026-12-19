from math import comb
import sympy as S
from collections import Counter
x=S.symbols('x');v=S.symbols('a:7')
def words(n,c=0):
 if not n:yield ();return
 for i in range(c+2):
  for w in words(n-1,max(i,c)):yield (i,)+w
C=Counter();n=6;first=comb(7+n,7+n-1)%19
for r in range(5,n+1):
 for word in words(n):
  if max(word)!=r:continue
  if word[0]==0: print(word,"empty by zero multiplicity",flush=True);continue
  print(word,"start",flush=True)
  roots=[0,1]+list(v[2:r+1]);W=[roots[i] for i in word];var=list(v[2:r+1])
  if r==n-2:
   B=S.Poly(S.prod(x-y for y in roots[1:]),x)
   q5=-(comb(13,12)%19)*W[5]
   q4=-(comb(13,11)%19)*W[4]**2-(comb(12,11)%19)*q5*W[4]
   aa=q5-B.nth(3);bb=q4-B.nth(2)-aa*B.nth(3)
   P=B*S.Poly(x*x+aa*x+bb,x)
   es=[S.expand(sum((comb(7+j,7+i)%19)*P.nth(j)*W[i]**(j-i) for j in range(i,n+1))) for i in range(n-2)]
  elif r>=n-1:
   if r==n-1:
    extra=first*W[n-1]-sum(roots[1:]);P=S.Poly(S.prod(x-y for y in roots[1:]+[extra]),x)
   else:
    eq=sum(roots[1:])-first*W[n-1];Y=var[-1];val=S.solve(eq,Y)[0]
    roots=[S.sympify(y).subs(Y,val) for y in roots];W=[roots[i] for i in word];var.pop()
    P=S.Poly(S.prod(x-y for y in roots[1:]),x)
   es=[S.expand(sum((comb(7+j,7+i)%19)*P.nth(j)*W[i]**(j-i) for j in range(i,n+1))) for i in range(n-1)]
  else:
   q={n:1}
   for i in range(n-1,-1,-1):q[i]=-sum((comb(7+j,7+i)%19)*q[j]*W[i]**(j-i) for j in range(i+1,n+1))
   es=[S.expand(sum(q[j]*w**j for j in range(n+1))) for w in roots[1:]]
  es=[S.together(k).as_numer_denom()[0] for k in es]
  if var:
   G=S.groebner(es,*var,modulus=19,order='grevlex',method='f5b')
   if list(G)==[1]:C[r,'empty']+=1;continue
   C[r,'live']+=1;print(word,'live',var,[(g) for g in (G.fglm('lex') if G.is_zero_dimensional else G)],flush=True)
  elif any(int(k)%19 for k in es):C[r,'empty']+=1
  else:C[r,'live']+=1;print(word,'live-fixed',flush=True)
 print('completed',r,C[r,'empty'],C[r,'live'],flush=True)
