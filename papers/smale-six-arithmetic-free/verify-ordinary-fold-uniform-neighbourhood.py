"""Exact scale algebra and normal matrices for a deep-negative fold."""

import sympy as s


def need(ok):
    if not ok:
        raise RuntimeError("deep-negative fold invariant failed")


p,a,tau=s.symbols("rho a tau", positive=True)
q=p**3
S=q**4*a**3
S_pair=S*tau**3
delta_h=p**4*a
delta_s=q*a
l_h=delta_h*tau
l_s=delta_s*tau
for left,right in [
    (S,delta_h**3),
    (S,q*delta_s**3),
    (S_pair,l_h**3),
    (S_pair,q*l_s**3),
    (delta_h**2/q**2,p**2*a**2),
    (delta_s**2/q**2,a**2),
    (l_h**2/(q*delta_s),p**2*a*tau**2),
    (l_h**2/delta_s**2,p**2*tau**2),
    (S/q**4,a**3),
    (S/q**3,q*a**3),
    (S/delta_s**2,q*delta_s),
    (S_pair/l_s**2,q*l_s),
    (l_s/delta_s,tau),
]:
    need(s.cancel(left-right)==0)

h,b,lam,w=s.symbols("h b lam w",positive=True)
stiff=s.diag(h,0)
T_h=s.diag(-2,1)
effective=stiff-h*T_h
need(effective==s.diag(3*h,-h))
need(effective-3*h*T_h==s.diag(9*h,-4*h))
b_eff=b+2*w*lam
need(s.simplify(b_eff>0)==True)
need(s.simplify(3*b_eff>0)==True)

x,y,c=s.symbols("x y c",nonnegative=True)
# Row excess of the normalized one-dimensional shape normal block.
need(s.expand((b+2*(x+y))-2*x-2*y)==b)

K,Y=s.symbols("K Y",positive=True)
need((2*K*Y).subs(Y,1/s.sqrt(K))==2*s.sqrt(K))
need((-2*K*Y).subs(Y,1/s.sqrt(K))==-2*s.sqrt(K))
print("Deep-negative fold: branch signs, mixed scales, and normal matrices verified")
