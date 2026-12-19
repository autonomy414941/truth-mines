s=open('m5_798_palette.py').read();exec(s[:s.index('from collections import Counter')])
from functools import lru_cache
from collections import Counter
mul=lru_cache(8192)(mul)
pw=lru_cache(4096)(pw)
def terms(D,w,i):
 return [(k[2][:-1],v) for k,v in D.items() if k[:2]==(w,1) and k[2][-1]==i]
def E(T,V):
 out=z
 for ex,c in T:
  t=a
  for w,k in zip(V,ex):
   if k:t=mul(t,pw(w,k))
  out=add(out,t,c)
 return out
def DE(T,V,A):
 out=z
 for ex,c in T:
  for j,k in enumerate(ex):
   if k and any(A[j]):
    t=sc(c*k,A[j])
    for i,l in enumerate(ex):
     l-=int(i==j)
     if l:t=mul(t,pw(V[i],l))
    out=add(out,t)
 return out
H2=terms(H,10,0);H3=terms(H,11,0);Q3=terms(Q,11,0);H4=terms(H,12,0);Q4=terms(Q,12,0)
T3=Q3+[(m,-14*k) for m,k in H3];T4=Q4+[(m,-14*k) for m,k in H4]
psi=[terms(Q,13,i) for i in range(1,6)]
C=Counter()
for b,c,d,e,u in product(palette,repeat=5):
 V=[b,c,d,e,u,e]
 if next((x for x in V if any(x)),z)!=a:continue
 if any(E(H2,V)) or any(E(T3,V)):continue
 Cv=[E(T,V) for T in psi]
 def f(x):
  out=z
  for i,q in enumerate(Cv,1):out=add(out,mul(q,pw(x,i)))
  return out
 W0=[vel(x) for x in V]
 W1=[sc(8,mul(x,add(f(a),f(x),-1))) for x in V]
 g0=add(E(H3,V),DE(H2,V,W0));g1=DE(H2,V,W1)
 h1=add(E(T4,V),DE(T3,V,W0));h2=DE(T3,V,W1)
 if any(g1):
  u0=sc(-1,mul(g0,R.finv(g1)))
  if any(u0) and not any(add(add(a,mul(h1,u0)),mul(h2,pw(u0,2)))):
   print('LINEAR',V,u0,flush=True);C['linear']+=1
 elif not any(g0):
  if not any(h2):
   if any(h1):print('LINEAR',V,sc(-1,R.finv(h1)),flush=True);C['linear']+=1
  else:
   print('QUADRATIC',V,h1,h2,flush=True);C['quadratic']+=1
 C['eligible']+=1
print(dict(C),flush=True)
