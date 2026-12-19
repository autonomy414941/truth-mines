exec(open('check_mult9_551_proj.py').read().split('K=S.solve')[0])
k=S.solve(P.subs({a:1,t:1}),l)[0]
q=S.Poly(P.subs({a:1,l:k}),t,b,c,modulus=19).as_expr()
h=S.Poly((-2*c+3*d)*q.subs(t,-2*c+3*d),d,b,c,modulus=19).as_expr()
B0=S.sympify(open('551-a-low.log').read(),locals={'b':b,'c':c})
for f,m in S.Poly(B0[-1],c,modulus=19).factor_list()[1]:
 J=S.groebner([f.as_expr(),*B0[:-1]],b,c,modulus=19)
 print(f.degree(),m,[S.degree(x,b) for x in J.polys],flush=True)
 for lab,w in [('constant',q.subs(t,0)),('scale',k),('b0',b),('c0',c)]:
  L=S.groebner([*J,w],b,c,modulus=19)
  if list(L)!=[1]:print(' special',lab,list(L) if f.degree()<2 else [S.degree(x,b) for x in L.polys],flush=True)
 if f.degree()>1:
  F=J.polys[0].as_expr(); assert S.degree(F,b)==1 and F.coeff(b)==1
  B=b-F
  s=lambda u:S.Poly(S.expand(u),c,modulus=19).rem(f).as_expr()
  hh=S.Poly(h.subs(b,B),d); qq=S.Poly((d*q.subs(t,d)).subs(b,B),d)
  from sympy.polys.agca.extensions import MonogenicFiniteExtension
  from check_outer_111 import gd,cv
  E=MonogenicFiniteExtension(f.monic())
  H1=[E.convert(s(hh.nth(i))) for i in range(hh.degree()+1)]
  Q1=[E.convert(s(qq.nth(i))) for i in range(qq.degree()+1)]
  D=gd(H1,Q1,E)
  print(' ddegree',len(D)-1,flush=True)
  if len(D)==2:
    d0=-D[0]/D[1]
    print('d=c',d0==E.convert(c),'Qprime c',E.convert(s(S.diff(q,t).subs(t,c).subs(b,B)))!=E.zero,flush=True)
  else:print('D',D,flush=True)
  d0=-D[0]/D[1]
  vi=[E.one,E.convert(s(B)),E.convert(c),d0]
  ys=[y for y,z in zip(U[:3],vi) if z]
  rr=S.symbols('rr')
  def form(R,N):return sum(j*rr**nu*S.prod(x**i for x,i in zip(U,ex)) for (w,nu,ex),j in R.items() if w==N)
  K=E.convert(s(k.subs(b,B)))
  vs=[*vi,1/K]
  def ev(g):
   gf=S.Poly(g,a,b,c,d,rr,modulus=19)
   return sum((E.convert(j)*__import__('functools').reduce(lambda p,v:p*v, (z**i for z,i in zip(vs,ex)),E.one) for ex,j in gf.terms()),E.zero)
  F=[form(H,9).subs({d:c,e:c})]+[form(T,10).subs({d:c,e:c}).subs(t,y) for y in ys]
  G=[form(H,10).subs({d:c,e:c})]+[form(T,11).subs({d:c,e:c}).subs(t,y) for y in ys]
  if ev(F[0]):print("initial H1",flush=True);continue
  assert not any(ev(g) for g in F)
  M=[[ev(S.diff(g,y)) for y in ys]+[ev(h)] for g,h in zip(F,G)]
  def elim(M,n):
   r=0
   for k in range(n):
    i=next((i for i in range(r,len(M)) if M[i][k]),None)
    if i is None:continue
    M[r],M[i]=M[i],M[r]
    z=M[r][k];M[r]=[x/z for x in M[r]]
    for i in range(len(M)):
     if i!=r:
      z=M[i][k];M[i]=[x-z*y for x,y in zip(M[i],M[r])]
    r+=1
   return r,M
  rank,M=elim(M,len(ys))
  print(' digits',len(ys),rank,any(row[-1] for row in M[rank:]),flush=True)
