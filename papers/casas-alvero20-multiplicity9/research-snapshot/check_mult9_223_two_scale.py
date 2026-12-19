exec(open('check_mult9_223_inner_profiles.py').read().split('for z in')[0])
from pivot_lift import Ring
for z in Ps:
 q=S.Poly(P.subs({**Z,**dict(zip(V,z))}),t,modulus=19)
 for J in [S.Poly(t,t,modulus=19)]+[k.monic() for k,_ in q.factor_list()[1]]:
  n=J.degree(); R=Ring(5,6,tuple(int(J.nth(i)) for i in range(n+1)))
  zs=tuple(int(S.Poly(t,t,modulus=19).rem(J).nth(i))%19 for i in range(n))
  l0=z[-1];L=(l0,)+(0,)*(n-1)
  if L==zs:continue
  def times(x,k):return tuple(i*k%19 for i in x)
  A=times(R.finv(R.fadd(zs,L,-1)),-7*pow(8,-1,19))
  vs=[R.one[:n]]; W={15:0}
  for k,v in zip([9,10,11,12,13,16],[times(A,j) for j in (1,*z)]+[R.fmul(A,zs)]):
   if not any(v):W[k]=None;continue
   if v not in vs[1:]:vs.append(v)
   W[k]=vs.index(v,1)
  h,q0=initial_forms(223,W,[1]+[2]*len(vs),5,18,9)
  try:r=R.reject(223,W,[1]+[2]*(len(vs)-1),vs,[7,10]+[15]*(len(vs)-1),4,9)
  except StopIteration:r='singular'
  except AssertionError:r='initial'
  print(z,J.as_expr(),r,flush=True)
