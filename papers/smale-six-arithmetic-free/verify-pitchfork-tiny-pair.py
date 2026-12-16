from sympy import Poly, Rational as Q, expand, symbols
def need(ok):
    if not ok:
        raise RuntimeError('pitchfork tiny-pair algebra failed')
A,K,kappa,d,u,l,t=symbols('A K kappa d u l t')
f=lambda x: A*x-K*x**3
plus=f(u+d/2);minus=f(u-d/2)
diff_eq=A-3*K*u**2-K*d**2/4
need(expand((plus-minus)-d*diff_eq)==0)
mean=(1+l)*plus/2+(1-l)*minus/2
U2=(A-K*d**2/4-kappa/d**3)/(3*K)
reduced=u*(2*A*d**3-2*K*d**5+kappa)+3*l*kappa*d/2
need(expand(expand(3*d**3*mean-reduced).subs(u**3,u*U2).subs(u**2,U2))==0)
P=(2*A*d**3-2*K*d**5+kappa)**2*(A*d**3-K*d**5/4-kappa)
P-=3*K*d**3*(3*l*kappa*d/2)**2
p=Poly(P,d)
need(p.degree()==15 and p.LC()==-K**3)
print('pitchfork tiny-pair degree-15 eliminant verified')
