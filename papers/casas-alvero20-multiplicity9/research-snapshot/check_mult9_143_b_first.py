exec(open('check_mult9_143_b_chart.py').read().split("for typ,Z")[0])
from itertools import product
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from functools import reduce
for typ, rel, x in [('equal',H2,d),('zero',d,c)]:
 G=S.groebner(F+[rel],*( (c,d) if x==d else (d,c)),modulus=19)
 for f,_ in S.Poly(G.polys[-1].as_expr(),x,modulus=19).factor_list()[1]:
  if f.as_expr()==x:continue
  A=MonogenicFiniteExtension(f.monic())
  J=S.groebner([*G,f.as_expr()],*( (c,d) if x==d else (d,c)),modulus=19)
  if x==d:
   g=J.polys[0].as_expr(); assert g.coeff(c)==1
   c0,d0=c-g,d
  else:c0,d0=c,0
  z0={b:1,c:c0,d:d0,a:0}
  scale=A.convert(K.subs(z0,simultaneous=True))
  assert scale
  # Group zero ratios as exact center or the unique inner root.
  for I in product((0,1),repeat=1 if x==d else 3):
   vs=[A.one,A.convert(c0)]
   W={10:0,11:1}
   if x==d:
    vs.append(A.convert(d0)); W.update({12:2,16:2}); rem=[9]
   else:rem=[9,12,16]
   n0=len(vs)
   if any(I):vs.append(A.zero)
   W.update({j:n0 if i else None for j,i in zip(rem,I)})
   n=len(vs);X=S.symbols(f'y:{n+1}');tt=X[-1]
   hh,qq=initial_forms(143,W,[1]*(n+1),6,13,9)
   j0=min(z[0] for z in hh)
   def form(R,N):
    return [(j,nu,k) for (w,nu,k),j in R.items() if w==N]
   def apply(L,j=None,der=None):
    w=vs+[vs[j] if j is not None else A.zero]
    val=A.zero
    for u,nu,k0 in L:
     k=list(k0)
     d0=0
     if der is not None:
      d0=k[der];k[der]-=bool(k[der])
     else:d0=1
     if not d0:continue
     V=A.convert(u*d0)/scale**nu*reduce(lambda x,y:x*y,(v**i for v,i in zip(w,k)),A.one)
     val+=V
    return val
   if apply(form(hh,j0)):print(typ,f.degree(),I,'initial H',flush=True);continue
   assert not any(apply(form(qq,10),j=j) for j in range(n))
   M=[[apply(form(hh,j0),der=k) for k in range(n)]+[apply(form(hh,j0+1))]]
   for j in range(n):
    M.append([apply(form(qq,10),j=j,der=k)+(apply(form(qq,10),j=j,der=n) if k==j else A.zero) for k in range(n)]+[apply(form(qq,11),j=j)])
   r=0
   for j in range(n):
    i=next((i for i in range(r,len(M)) if M[i][j]),None)
    if i is None:continue
    M[r],M[i]=M[i],M[r];z=M[r][j];M[r]=[x/z for x in M[r]]
    for i in range(len(M)):
     if i!=r:
      z=M[i][j];M[i]=[x-z*y for x,y in zip(M[i],M[r])]
    r+=1
   print(typ,f.degree(),I,j0,'rank',r,n,'defect',int(any(row[-1] for row in M[r:])),flush=True)
