import sympy as s, numpy as np, pickle, mpmath as mp
from stable import *
P0s,q0,h0,a0=s.symbols('P t L c')
p=P0s;t=q0
R0=p+1
AA=p*p-t*t
L0=h0
F0= (p*p/(2*AA)-s.S(1)/3-p*t*t/(2*AA)*L0)/(p-t)
def L(u):return n*m*u.diff(m)+(p-n*n)*u.diff(n)+m*(t*u.diff(p)+p*u.diff(t)-u.diff(L0)/t)-2*n*z*u.diff(z)
def getGrad(u):
 dP=u.diff(p)+u.diff(L0)*(1-p*L0)/AA
 dt=u.diff(t)-u.diff(L0)*(p/t-t*L0)/AA
 return [u,u.diff(n)+m*dt,u.diff(m)+n*dt+m*dP,u.diff(z)]
def fun(F):
 S=m*F
 W=((3*n+m)*S-L(S))/2
 Gp=z*(R0*(3+z*z)*S-W*(4*n+p/n+m)+L(W))/(2*g)
 return s.lambdify((m,n,z,p,t,L0),getGrad(S)+getGrad(W)+getGrad(Gp),'mpmath',cse=True)
gf=fun(F0)
M=pickle.load(open('staM','rb'))
mf=s.lambdify((m,n,z,b)+S0s+W0s+p0s,M,'numpy',cse=True)
mp.mp.dps=45
def getv(p,t,z,fn=gf):
 a=mp.mpf(p);d=mp.mpf(t)
 if a==d:d=d*(1+mp.mpf('1e-7'))
 m=mp.sqrt(2*(a+1));n=d/m
 A=a*a-d*d
 L0=mp.acosh(a/d)/mp.sqrt(A) if A>0 else mp.acos(a/d)/mp.sqrt(-A)
 q=fn(m,n,mp.mpf(z),a,d,L0)
 return np.array(q,float)
def inp(p,t,z,c,fn=gf):
 m=np.sqrt(2*(p+1));n=t/m
 b=np.sqrt(max((1-p*p+t*t-(p+1)**2*z*z)/(2*(p+1)),0))
 return mf(m,n,z,b,*(-c*getv(p,t,z,fn)))
def mine(p,t,z,c):
 M=inp(p,t,z,c)
 return np.linalg.eigvalsh(M)[0]
if __name__=='__main__':
 for x in (1.01,1.2,2,3,5,10,100,500):
  for a in (1,.7,.01,-.5):
   t=(x*x-a)**.5
   z=np.sqrt(1-a)/(2*(x+1))
   mm=inp(x,t,z,2.)
   print('r,t,z',round(x,4),round(t,4),round(z,4),'CV error',np.max(abs(mm[3,:])), 'min',[round(mine(x,t,z,c),6) for c in (1.25,1.5,2.,2.5,3.)])
