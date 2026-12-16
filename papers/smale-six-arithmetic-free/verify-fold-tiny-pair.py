from sympy import Poly, expand, symbols
A,K,k,d,u,l=symbols('A K k d u l')
def need(ok):
    if not ok:
        raise RuntimeError("fold local elimination identity failed")
f=lambda x: A+K*x*x
p,q=f(u+d/2),f(u-d/2)
need(expand(p-q-2*K*u*d)==0)
m=(1+l)*p/2+(1-l)*q/2
P=Poly(expand(4*K*d**6*m.subs(u,k/(2*K*d**3))),d)
need(P.as_expr()==K**2*d**8+4*A*K*d**6+2*K*l*k*d**4+k*k)
need(P.degree()==8 and P.LC()==K*K)
print("fold tiny-pair degree-8 eliminant verified")
