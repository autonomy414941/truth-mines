"""Exact checks for the nested moving-fold window."""

import sympy as s


def need(ok):
    if not ok:
        raise RuntimeError("nested moving-fold invariant failed")


K,D=s.symbols("K D",positive=True)
g,ell,v,a=s.symbols("gamma ell v a",real=True)
x0,x1=v-D/2,v+D/2
mean=K*((1-a)*x0**2+a*x1**2)+g
need(s.expand(mean-(K*(v*v+D*D/4+(2*a-1)*v*D)+g))==0)
need(s.expand(K*(x1*x1-x0*x0)/D-2*K*v)==0)
pol=s.expand(4*K*D**6*mean.subs({v:1/(2*K*D**3),a:(1+ell)/2}))
need(pol==K**2*D**8+4*K*g*D**6+2*K*ell*D**4+1)

Y,U=s.symbols("Y U",real=True)
Psi=K*Y**2+g+1/(U-Y)**2   # folded test lies below the singleton
fold={K:3/D**4,Y:-D/3,U:2*D/3,g:-4/(3*D**2)}
need(s.simplify((K*U**2+g).subs(fold))==0)
need(s.simplify(Psi.subs(fold))==0)
need(s.simplify(s.diff(Psi,Y).subs(fold))==0)
need(s.simplify((s.diff(Psi,Y,2)-4*K).subs(fold))==0)
need(s.simplify((2*K*U).subs(fold))==4/D**3)
need(s.simplify((g+4*s.sqrt(3*K)/9).subs(fold))==0)

p,T,d=s.symbols("rho tau d",positive=True)
N,B,W,h=s.symbols("N B W h",real=True)
epsilon=p**3
small_gap=p**4*T
S=p**12*T**3
need(s.cancel(S/small_gap**3)==1)
need(s.cancel(small_gap/epsilon)==p*T)
need(s.cancel(small_gap**2/epsilon**2)==p**2*T**2)
r=epsilon*d*s.sqrt(1+B**2)
omega=s.symbols("omega",positive=True)
need(s.simplify((epsilon**4*omega/r**3).subs(omega,N*d**3*(1+B**2)**s.Rational(3,2))
                -epsilon*N)==0)
need(s.cancel(epsilon*N*(epsilon*d*B)/(epsilon**2*d))==N*B)
need(s.cancel((h*epsilon**2*d*W)/(epsilon**2*d))==h*W)

Q=N**2/(8*K)-ell*N*d/2+K*d**2/2
def logder(f):
    return d*s.diff(f,d)-3*N*s.diff(f,N)
L2=s.expand(logder(logder(Q)))
need(s.expand(L2-9*N*N/(2*K)+2*ell*N*d-2*K*d*d)==0)
need(s.expand(L2-2*K*(d-ell*N/(2*K))**2-(9-ell**2)*N*N/(2*K))==0)
print("Nested moving fold: outer polynomial, secondary fold, chart scales and convexity verified")
