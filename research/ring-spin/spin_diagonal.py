"""Algebraic comparison along the complexified common radial coordinate."""
from ring_metric import *
from sympy import factor as fa, cancel as ca, diff
z=s.symbols('z')
def on(e):return fa(ca(e).subs(y,x))
def tr(e):return on(diff(ca(e),x))
g0=G(x)
P=2*H(x,x)/(1-n)**2
K1=(x-y)**2*Z(y,x)/H(y,x)
K2=-(x-y)**2*Z(x,y)/H(y,x)
K12=on(-(x-y)*J(x,y)/H(y,x))
L=tr(K1+K2)
b1=on(beta[1]); b2=on(beta[0])
W=tr(1-f)
H0=fa((L+2*K12).subs({sqrt(n):z,n:z**2}))
B0=fa(((b1+b2)**2/W).subs({sqrt(n):z,n:z**2}))
def op(a):return fa(2*G(x).subs(n,z**2)*diff(a,x)-diff(G(x),x).subs(n,z**2)*a)
r0=fa(op(H0)+4*P.subs(n,z**2))
r1=op(B0)
if __name__=='__main__':
    for name,X in dict(K=on(K1),L=L,K12=K12,b1=b1,b2=b2,W=W,H0=H0,B0=B0,r0=r0,r1=r1).items():
        print(name,X,flush=True)
