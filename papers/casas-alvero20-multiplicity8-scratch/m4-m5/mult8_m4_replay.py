import sympy as S
from math import comb
from itertools import product
from pathlib import Path
import subprocess
u,v,t=S.symbols('u v t')
def reduce(P,x=u):
 p=S.Poly(P,x,domain=S.QQ)
 return S.Poly.from_dict({e:int(r.p)*pow(int(r.q),-1,19)%19 for e,r in p.terms()},(x,),modulus=19)
def elem(z,f):
 r=reduce(z)%f
 return [int(r.nth(i))%19 for i in range(f.degree())]
def write(B,j,f,P=None,Q=None):
 out=[f'{B[0]}{B[1]}{B[2]}:{j}',f.degree(),*B]
 A=[list(S.Poly(p,v).all_coeffs())[::-1] for p in [P,Q]] if P is not None else [[],[]]
 out.extend(len(p)-1 for p in A)
 out.extend(int(f.nth(i))%19 for i in range(f.degree()+1))
 for p in A:
  for h in p:out.extend(elem(h,f))
 return ' '.join(map(str,out))
all=[]
for B in product(range(4),repeat=3):
 if list(dict.fromkeys(j for j in B if j>1))!=list(range(2,1+max(B))):continue
 if max(B)<=1:all.append(write(B,0,S.Poly(u,u,modulus=19)));continue
 A=[1]+[(0,1,u,v)[j] for j in B]
 if max(B)==2:
  q=[0]*4+[1]
  for i in reversed(range(4)):q[i]=S.Poly(-sum(comb(8+j,8+i)*q[j]*A[i]**(j-i) for j in range(i+1,5)),u,modulus=19).as_expr()
  P=S.Poly(-sum(q)*t**11+sum(c*t**j for j,c in enumerate(q)),t,u,modulus=19)
  L=reduce(P.exquo(S.Poly(t-1,t,u,modulus=19)).as_expr().subs(t,u))
  for j,(f,m) in enumerate(L.factor_list()[1]):
   if f not in (S.Poly(u,u,modulus=19),S.Poly(u-1,u,modulus=19)):all.append(write(B,j,f))
 else:
  fpath=Path(f'mult8-m4-outer-two-{B[0]}{B[1]}{B[2]}.txt')
  if not fpath.exists():continue
  F,G,L=S.sympify(fpath.read_text());L=reduce(L)
  for j,(f,m) in enumerate(L.factor_list()[1]):
   if f not in (S.Poly(u,u,modulus=19),S.Poly(u-1,u,modulus=19)):all.append(write(B,j,f,F,G))
open('mult8-m4-replay.in','w').write('\n'.join(all)+'\n')
with open('mult8-m4-replay.in') as i,open('mult8-m4-replay.out','w') as o:subprocess.run(['./mult8_m4_replay'],stdin=i,stdout=o,text=True,check=True)
from collections import Counter
ls=open('mult8-m4-replay.out').read().splitlines()
print('total',len(ls))
print(Counter(' '.join(l.split()[1:2]) if len(l.split())<4 else l[l.index(' R='):] for l in ls))
for line in ls:
 if not ('p399=0 p1103=0' in line or line.endswith('colliding') or line.endswith('gcd 0') or line.endswith('illegal-leading')):print(line)
