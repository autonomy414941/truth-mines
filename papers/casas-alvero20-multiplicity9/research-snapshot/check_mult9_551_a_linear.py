exec(open('check_mult9_551_proj.py').read().split('K=S.solve')[0])
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from check_outer_111 import gd
k=S.solve(P.subs({a:1,t:1}),l)[0]
q=S.Poly(P.subs({a:1,l:k}),t,b,c,modulus=19).as_expr()
h=S.Poly((-2*c+3*d)*q.subs(t,-2*c+3*d),d,b,c,modulus=19).as_expr()
B0=S.sympify(open('551-a-low.log').read(),locals={'b':b,'c':c})
for C in range(19):
 if int(B0[-1].subs(c,C))%19:continue
 J=S.groebner([p.subs(c,C) for p in B0[:-1]],b,modulus=19)
 for f,n in J.polys[0].factor_list()[1]:
  E=MonogenicFiniteExtension(f.monic())
  p=lambda z:S.Poly(z.subs(c,C),b,modulus=19).rem(f).as_expr()
  hh=S.Poly(h.subs(c,C),d);qq=S.Poly(d*q.subs({t:d,c:C}),d)
  H1=[E.convert(p(hh.nth(i))) for i in range(hh.degree()+1)]
  Q1=[E.convert(p(qq.nth(i))) for i in range(qq.degree()+1)]
  D=gd(H1,Q1,E)
  print(C,f.as_expr(),'d degree',len(D)-1,flush=True)
  if len(D)>2:print("D",D,flush=True);continue
  if len(D)<2:continue
  d0=-D[0]/D[1]
  vi=[E.one,E.convert(b),E.convert(C),d0]
  K=E.convert(p(k)); q0=E.convert(p(q.subs(t,0)))
  print('profile',d0,K,'q0',q0,flush=True)
  if (not q0 and not all(vi)) or d0!=E.convert(C) or not E.convert(p(S.diff(q,t).subs(t,c))): print('special layout',flush=True);continue
  assert K
  rr=S.symbols('rr')
  def form(R,N):return sum(j*rr**nu*S.prod(x**i for x,i in zip(U,ex)) for (w,nu,ex),j in R.items() if w==N)
  vs=[*vi,1/K]
  def ev(g):
   gf=S.Poly(g,a,b,c,d,rr,modulus=19)
   return sum((E.convert(j)*__import__('functools').reduce(lambda p,v:p*v,(z**i for z,i in zip(vs,ex)),E.one) for ex,j in gf.terms()),E.zero)
  if not q0 and not all(vi):continue
  ys=[y for y,z in zip(U[:3],vi) if z]
  F=[form(H,9).subs({d:c,e:c})]+[form(T,10).subs({d:c,e:c}).subs(t,y) for y in ys]
  G=[form(H,10).subs({d:c,e:c})]+[form(T,11).subs({d:c,e:c}).subs(t,y) for y in ys]
  if ev(F[0]):print("initial H1",flush=True);continue
  assert not any(ev(g) for g in F)
  M=[[ev(S.diff(g,y)) for y in ys]+[ev(h)] for g,h in zip(F,G)]
  r=0
  for j in range(len(ys)):
   i=next((i for i in range(r,len(M)) if M[i][j]),None)
   if i is None:continue
   M[r],M[i]=M[i],M[r]; z=M[r][j];M[r]=[x/z for x in M[r]]
   for i in range(len(M)):
    if i!=r:
     z=M[i][j];M[i]=[x-z*y for x,y in zip(M[i],M[r])]
   r+=1
  print('digit',len(ys),r,any(row[-1] for row in M[r:]),flush=True)
