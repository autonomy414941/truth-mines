import sympy as S
from math import comb
from pathlib import Path
t,e,z,c,l=S.symbols('t e z c l');P=lambda x,*v:S.Poly(x,*v,modulus=19)
L=lambda x:sum(x**i for i in range(11))
def go(k,E0):
 if E0 is None:
  g=1+k*(e-1) if k else 1
  u,v=(e,g) if k else (1,e)
  # Remove anchor collision e=1, plus e=0 or g=0 dealt with by the special-e part.
  D=P(L(v)-L(u),e).exquo(P(v-u,e))
  cvars=(0,1,e,g) if k else (0,1,e)
  bname=f'mult8-m6-f1-extra-delta-{k}'
 else:
  h=(E0 or (1+k*(E0-1))%19) if k else 1
  u,v=h,e
  D=P(L(v)-L(u),e).exquo(P(v-u,e))
  cvars=(e,)
  bname=f'mult8-m6-f1-extra-es-{k}-{E0}'
 Res=[];invalid=[]
 for f,m in D.factor_list()[1]:
  for c0 in cvars:
   if E0 is None:
    if f.degree()==1 and ((-int(f.nth(0))%19) in {0,1,(1-pow(k,-1,19))%19} if k else (-int(f.nth(0))%19) in {0,1}):continue
    E=e
   else:
    if f.degree()==1 and (-int(f.nth(0))%19) in {0,1,h}:continue
    E=E0
   q=[0,0,0,z,11*E+4*E*E,5,1]
   q[2]=-sum(comb(8+j,10)*q[j]*c0**(j-2) for j in range(3,7))
   N=lambda x:sum(q[i]*sum(x**j for j in range(i)) for i in range(2,7))
   A=S.Poly(N(v)-N(u),z)
   s0=P(A.nth(0),e)%f;s1=P(A.nth(1),e)%f
   if s1.is_zero:
    if s0.is_zero:invalid.append((f.as_expr(),c0))
    continue
   z0=((-s0*S.invert(s1,f))%f).as_expr()
   q[1]=-N(u)-l*L(u);q[0]=-l-sum(q)
   Q=l*t**11+sum(q[i]*t**i for i in range(7))
   O=[c,c,Q]+[sum(comb(8+i,j)*q[i]*t**(8+i-j) for i in range(j-8,7)) for j in (8,9,11)]+[q[1],q[3],l,1,1,1,1,1]
   Res.append((f,c0,z0,[P(S.sympify(x).subs(z,z0),t,l,c,e) for x in O]))
 print(bname,'count',len(Res),'free',invalid,flush=True)
 with open(bname+'.in','w') as out,open(bname+'.index','w') as data:
  print(len(Res),file=out)
  for i,(f,c0,z0,O) in enumerate(Res):
   print(i,f.as_expr(),c0,z0,file=data)
   d=f.degree();print(d,*[int(f.nth(i))%19 for i in range(d+1)],file=out)
   for p in O:
    w={}
    for (i,j,r,h),a in p.terms():w[i,j,r]=w.get((i,j,r),0)+a*e**h
    w={k:P(x,e)%f for k,x in w.items()}
    A=[(*k,*[int(x.nth(i))%19 for i in range(d)]) for k,x in w.items() if not x.is_zero]
    print(len(A),file=out)
    for r in A:print(*r,file=out)
for k in [0,6,13]:
 go(k,None)
 for E in ([0,1] if not k else [0,(1-pow(k,-1,19))%19]):go(k,E)

