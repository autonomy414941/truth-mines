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
 found={}
 for line in Path(bname+'.out').read_text().splitlines():
  if line.startswith('e '): idx=int(line.split()[1])
  if line.startswith('z gcd 1 z+('): found[idx]=(-int(line.split('(')[-1].rstrip(')')))%19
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
 for i,(f,c0,z0,O) in enumerate(Res):
  if i not in found:continue
  assert f.degree()==1
  x=-int(f.nth(0))%19;l0=found[i]
  W=[P(v.as_expr().subs({l:l0,e:x,c:0}),t) for v in O[2:6]]
  q=W[0];A,B,D=[S.gcd(q,p) for p in W[1:]]
  if q.degree()!=11:continue
  e0=x if E0 is None else E0
  c0=int(S.sympify(c0).subs(e,x))%19
  g0=(1+k*(e0-1))%19 if k else 0
  PP.append((bname,i,k,[-x%19,1],q,A,B,D,e0,c0,g0))
PP=[]
for k in [0,6,13]:
 go(k,None)
 for E in ([0,1] if not k else [0,(1-pow(k,-1,19))%19]):go(k,E)


with open('mult8-m6-f1-extra-normal.in','w') as f,open('mult8-m6-f1-extra-normal-index','w') as g:
 print(len(PP),file=f)
 for ix,(fn,j,k,F,Q,A,B,D,e,C,g0) in enumerate(PP):
  print(ix,fn,j,file=g)
  print(ix,1,k,*F,file=f)
  for W in (Q,A,B,D):print(W.degree()+1,*[int(W.nth(j))%19 for j in range(W.degree()+1)],file=f)
  print(e,C,g0,file=f)
 print(PP)
