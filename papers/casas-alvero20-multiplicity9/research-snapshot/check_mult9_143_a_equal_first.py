exec(open('check_mult9_143_a_equal_profiles.py').read().split('for f,')[0])
from functools import reduce
from itertools import combinations
def run(A,B,C):
 p=lambda g:S.Poly(g,b,c,modulus=19)
 ev=lambda g:sum((A.convert(j)*B**i*C**k for (i,k),j in p(g).terms()),A.zero)
 scale=ev(K.subs(d,c)); assert scale
 raw=[A.one,B,C]; vs=[];W={}
 for j,v in zip((9,10,11,12,16),raw+[C,C]):
  if not v:W[j]=None;continue
  # Keeping different designated roots with a shared nonzero ratio as separate unknowns
  # is a relaxation, except for the forced triple alias at orders 11,12,16.
  if j>=12:W[j]=W[11]
  else:W[j]=len(vs);vs.append(v)
 n=len(vs)
 hh,qq=initial_forms(143,W,[1]*(n+1),6,13,9)
 PYMARK=0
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
 if apply(form(hh,j0)):print(str(B),str(C),A.mod.degree(),'initial H',flush=True);return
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
 print(str(B),str(C),A.mod.degree(),j0,'rank',r,n,'defect',int(any(row[-1] for row in M[r:])),flush=True)
for f,_ in S.Poly(L[-1],c,modulus=19).factor_list()[1]:
 J=S.groebner([f.as_expr(),*L[:-1]],b,c,modulus=19)
 R=J.polys[0].as_expr()
 if f.degree()>1:
  A=MonogenicFiniteExtension(f.monic()); assert R.coeff(b)==1
  run(A,A.convert(b-R),A.convert(c))
 else:
  C=-int(f.monic().TC())%19
  for g,_ in S.Poly(R,b,modulus=19).factor_list()[1]:
   A=MonogenicFiniteExtension(g.monic())
   run(A,A.convert(b),A.convert(C))
