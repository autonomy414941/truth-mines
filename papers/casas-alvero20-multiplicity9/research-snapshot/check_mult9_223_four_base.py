exec(open('check_mult9_223_outer_a_partial.py').read().split('for js')[0])
from itertools import permutations
G=[S.lambdify((b,c,d,e),S.Poly(Q,t).nth(i),'math') for i in range(11)]
def value(q,x):return sum(qj*pow(x,j,19) for j,qj in enumerate(q))%19
Kf=S.lambdify((b,c,d,e),K,'math')
for js in permutations(range(2,19),4):
 if Kf(*js)%19==0:continue
 q=[g(*js)%19 for g in G]
 if any(value(q,z) for z in js):continue
 b0,c0,d0,e0=js
 for v in (-1,1):
  z=(e0+6*v*(d0-e0))%19
  if z in (0,1,*js) or value(q,z):continue
  print(v,js,z,q,flush=True)
print("base scan complete",flush=True)
