import sympy as S
from math import comb
from itertools import combinations
from collections import Counter
x,y=S.symbols('x y');ans=Counter()
for r in range(3,4):
 for ids in combinations(range(5),r):
  var=list((x,y,S.Symbol("w"))[:r]);v=[0]*5+[1]
  for k,w in zip(ids,var):v[k]=w
  q=[0]*6+[-1]
  for j in range(5,-1,-1):
   q[j]=-sum((comb(7+k,7+j)%19)*q[k]*v[j]**(k-j) for k in range(j+1,7))
  K=8*sum(j*q[j] for j in range(1,7))*(-1)
  def Q(z):return K*z**12+sum(q[j]*z**j for j in range(7))
  eqs=[Q(1)]+[Q(w) for w in var]+([q[1]] if 0 not in ids else [])
  eqs=list(map(S.expand,eqs))
  if not var:
   assert any(int(m)%19 for m in eqs);print(ids,'empty');continue
  # Saturate the nonzero angular witnesses and K; this is a pure residue calculation.
  z=S.Symbol('inv');eqs.append(z*K*S.prod(var)-1)
  G=S.groebner(eqs,z,*var,modulus=19,order='grevlex')
  if list(G)==[1]:print(ids,'empty',flush=True);ans['empty']+=1;continue
  print(ids,'live',list(G.fglm('lex') if G.is_zero_dimensional else G),flush=True);ans['live']+=1
print(ans)
