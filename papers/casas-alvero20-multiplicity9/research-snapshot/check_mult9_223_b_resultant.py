exec(open('check_mult9_223_b.py').read().split('Ag=S.Poly')[0])
R=S.cancel((Q-A*t)/t**2)
Aa=S.Poly(A,e)
L=[S.Poly(R.subs(t,x),e) for x in (c,d)]
assert all(y.degree()<=1 for y in L)
B=[S.Poly(y.nth(0)*Aa.nth(1)-y.nth(1)*Aa.nth(0),c,d,modulus=19).as_expr() for y in L]
print('degrees',*[S.Poly(z,c,d).total_degree() for z in B],flush=True)
D=Aa.nth(1); N=-Aa.nth(0)
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from check_outer_111 import gd
for branch,L0 in [('generic',B),('exception',[D,N])]:
 RR=S.Poly(S.resultant(*L0,c),d,modulus=19)
 assert RR
 print(branch,'resultant',RR.degree(),[(j.degree(),n) for j,n in RR.factor_list()[1]],flush=True)
 for ff,_ in RR.factor_list()[1]:
  E=MonogenicFiniteExtension(ff.monic())
  z=E.convert(d)
  def u(g):
   return E.convert(S.Poly(g,d,modulus=19).rem(ff).as_expr())
  def ex(g):
   p=S.Poly(g,c);return [u(p.nth(i)) for i in range(p.degree()+1)]
  C=gd(*map(ex,L0),E)
  if len(C)<=1:continue
  print(branch,'D-component',ff.degree(),'Cdegree',len(C)-1,flush=True)
  profiles=[]
  if len(C)==2:profiles=[(E,-C[0]/C[1],z)]
  else:
   assert ff.degree()==1
   Cpoly=S.Poly(sum(int(str(x))*c**i for i,x in enumerate(C)),c,modulus=19)
   for pf,_ in Cpoly.factor_list()[1]:
    EP=MonogenicFiniteExtension(pf.monic())
    profiles.append((EP,EP.convert(c),EP.convert(int(str(z)))))
  for EP,x,y in profiles:
   def ev(q,vs):
    ans=EP.zero; gs=tuple(w for w,_ in vs)
    for powers,j in S.Poly(q,*gs).terms():
     term=EP.convert(int(j.p)*pow(int(j.q),-1,19)%19)
     for i,(_,v) in zip(powers,vs):term*=v**i
     ans+=term
    return ans
   if not x or not y:continue # separately closed zero profiles
   de=ev(D,[(c,x),(d,y)]);nn=ev(N,[(c,x),(d,y)])
   if branch=='generic':
    if not de:continue
    Es=[nn/de]
   else:
    assert not de and not nn
    def at(q):
     h=S.Poly(q,e)
     return [ev(h.nth(i),[(c,x),(d,y)]) for i in range(h.degree()+1)]
    HH=gd(at(R.subs(t,c)),at(R.subs(t,d)),EP)
    print('exception e gcd',len(HH)-1,flush=True)
    if len(HH)<=1:continue
    assert len(HH)==2
    Es=[-HH[0]/HH[1]]
   for u0 in Es:
    if not u0:continue
    vals=[(c,x),(d,y),(e,u0)]
    if not ev(K,vals) or ev(R.subs(t,e),vals):continue
    H7=ini(H,7).subs({**Z,g:e})
    def ff(q):
     p=S.Poly(q,f)
     return [ev(p.nth(i),vals) for i in range(p.degree()+1)]
    Fg=gd(ff(H7),ff(f*Q.subs(t,f)),EP)
    print('valid',EP.mod.degree(),x,y,u0,'double?',not ev(S.diff(Q,t).subs(t,e),vals),'f gcd',len(Fg)-1,Fg,flush=True)
