import sympy as S
import numpy as np
from subprocess import run
from itertools import product
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from check_outer_111 import gd
v,t=S.symbols('v t')
Q=(6-4*v)*t**11+t*t-10*v*t+90*v-45
V=S.Poly(v*Q.subs(t,v),v,modulus=19)
for f,_ in V.factor_list()[1]:
 F=MonogenicFiniteExtension(f.monic());g=f.degree();v0=F.convert(v)
 def cv(q):return F.convert(S.Poly(q,v,modulus=19).rem(f).as_expr())
 def vector(q):return [int(S.Poly(S.sympify(str(q),locals={'v':v}),v,modulus=19).nth(i))%19 for i in range(g)]
 def fldmat(q):return np.array([vector(q*F.convert(v)**i) for i in range(g)],dtype='int32').T
 def trim(q):
  while q and not q[-1]:q.pop()
  return q
 PP=[cv(S.Poly(t*Q,t).nth(j)) for j in range(13)]
 fv=-int(f.monic().TC())%19 if g==1 else None
 mon=PP[-1];assert mon;PP=[c/mon for c in PP]
 def divide(U,z):
  w=[F.zero]*(len(U)-1)
  for i in range(len(w)-1,-1,-1):w[i]=U[i+1]+(z*w[i+1] if i+1<len(w) else F.zero)
  assert not (U[0]+z*w[0])
  return w
 if fv==9:PP=divide(PP,F.one) # remove one of the duplicate factors at 1
 PA=divide(PP,v0)
 na,nc=len(PA)-1,len(PP)-1
 ja,jc=[fldmat(-q) for q in PA[:-1]],[fldmat(-q) for q in PP[:-1]]
 def ash(x):
  s=np.zeros_like(x);s[1:]=x[:-1]
  for i,A in enumerate(ja):s[i]+=(x[-1]@A.T)
  return s%19
 def csh(x):
  s=np.zeros_like(x);s[:,1:]=x[:,:-1]
  for i,A in enumerate(jc):s[:,i]+=(x[:,-1]@A.T)
  return s%19
 Mv=fldmat(v0);Hv=fldmat(-v0*v0+3*v0+8)
 def nm(x):return (x@Hv.T-2*csh(x)@Mv.T-9*ash(ash(x))+csh(csh(x)))%19
 def dm(x):return (ash(x)-x@Mv.T)%19
 I=np.zeros((na,nc,g),dtype='int32');I[0,0,0]=1
 def ap(x,fun,n):
  for i in range(n):x=fun(x)
  return x
 G=fldmat(6-4*v0);C=fldmat(90*v0-45)
 F0=(ap(I,nm,12)@G.T+ap(ap(I,dm,9),nm,3)-10*ap(ap(I,dm,10),nm,2)@Mv.T+ap(ap(I,dm,11),nm,1)@C.T)%19
 N=na*nc*g;B0=np.zeros((N,N),dtype='uint8');base=F0
 for i in range(na):
  q=base
  for j in range(nc):
   for k in range(g):B0[:,(i*nc+j)*g+k]=(q@fldmat(F.convert(v)**k).T%19).reshape(N)
   q=csh(q)
  base=ash(base)
 r=run(['./gf19_matrix_rank',str(N)],input=B0.tobytes(),capture_output=True,check=True)
 nul=N-int(r.stdout);assert nul%g==0
 ha=[v0*v0-3*v0+9*v0*v0-8,2*v0,-F.one]
 gcd=gd(PP,ha,F)
 print('v',str(v0),'degree',g,'a neq v nullity',nul//g,'a=v allowed c gcd',gcd,flush=True)
 def Pval(q):return sum(cv(S.Poly(t*Q,t).nth(i))*q**i for i in range(13))
 for a0,c0 in product((F.zero,F.one,v0),repeat=2):
  if a0==v0 or Pval(a0) or Pval(c0):continue
  b0=-(v0*v0+2*v0*c0-3*v0+9*a0*a0-c0*c0-8)/(a0-v0)
  if not Pval(b0):print('known',str(a0),str(b0),str(c0),flush=True)
