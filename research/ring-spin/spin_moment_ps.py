"""Two-spin balanced ring, k=1, see ring_metric.py. Coordinates phi, psi."""
import sympy as s
from spin_moment import q,Q,S,F,solve,topmoment
def ps(a,b,l=Q(13,18),n=Q(1,9)):
    # x=-1+t*u, y=-1-t*v
    t=S(0,1)
    L=4*(1+n-l)/(1-n)
    u=L*q*a; v=L*(1-q)*b
    x=-1+t*u; y=-1-t*v
    d=(1-n)**2
    def H(x,y):return (1+l**2-n**2+2*l*n*(1-x**2)*y+2*l*x*(1-y**2*n**2)
                      +x**2*y**2*n*(1-l**2-n**2)).norm()
    P=H(x,y); Q0=H(y,x);f=(Q0/P).norm()
    W=(1-f).cut(1)
    Gx=(2-t*u)*u*(1+l*x+n*x**2)
    Gy=-(2+t*v)*v*(1+l*y+n*y**2)
    A=(2*P/((u+v)**2*d*Gx)).norm()
    B=(-2*P/((u+v)**2*d*Gy)).norm()
    def Z(x,y,gx,gy):
        j=d-l**2
        return (2/((u+v)**2*d)*(gx*(1-y**2)*(j*(1+n)+y*l*(1-l**2+2*n-3*n**2))+
          gy*(2*l**2+x*l*(d+l**2)+x**2*j*(1+n)+x**3*l*(1-l**2-3*n**2+2*n**3)
          -x**4*(1-n)*n*(-1+l**2+n**2)))).norm()
    c=-2*l*s.sqrt((1+n)**2-l**2)
    o1=(c*(2-t*u)*u*y*s.sqrt(n)/Q0/q).norm()
    o2=(-c*v/(1-l+n)*(1+l-n+x*x*y*n*(1-l-n)+2*n*x*(1-y))/Q0/(1-q)).norm()
    bs=[(-f*o1).norm(),(-f*o2).norm()]
    R=(Z(y,x,Gy,Gx)/Q0/q-f*t**3*o1**2*q).norm()
    T=(-Z(x,y,Gx,Gy)/Q0/(1-q)-f*t**3*o2**2*(1-q)).norm()
    C=(2*(2-t*u)*u*(2+t*v)*v*l*s.sqrt(n)*(1+l**2-n**2+2*(x+y)*l*n
       -x*y*n*(1-l**2-n**2))/((u+v)*d*Q0*q*(1-q))).norm()
    return u,v,A,B,R,T,(t**2*C-t**3*f*o1*o2).norm(),W,bs
if __name__=='__main__':
    out=topmoment(solve(ps))
    assert all(out.values())
