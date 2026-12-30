"""Dyadic Fisher and cubic entropy, exact arithmetic, no package dependencies."""
from bernscore import *
n=8
alpha,beta,k,h,p,q,B,c,l=map(Q,'.9226 .2035 .3441 .1709 -1.0533 6 .5 .1 .134'.split())
rho=1/(2*l)
def edge():
    t,G=variables(2)
    S=1+t*t
    u=1-2*t-t*t;v=1+2*t-t*t
    N=v**3+u**3
    s=4*t*(1-t*t)
    need(not (v*v-u*u-2*s) and not (v*v+u*u-2*S**2))
    K=16
    # E times N S^(K-3): paired even Taylor series through order 8
    M=Q(3*n,64)
    A=Q(n-1,2)*N*S**(K-3)+(n-3)*S**K
    w=Q(1)
    for i in range(9):
        if i%2==0:A-=2*(n-2)*w*(s/2)**i*S**(K-2*i)
        w=w*(Q(3,2)-i)/(i+1)
    A/=2*M
    # complete the square in the free variable G*tau
    P1=(v**3-u**3)*S**(K-3)*(alpha*G+beta*G**3)
    P1+=N*S**(K-3)*(-k*G**2+h*G**4)
    P1+=rho*N*S**(K-7)*(s-G*S**2)**2
    P1-=A
    P1*=(rho+q)
    P1-=N*S**(K-7)*(rho*(s-G*S**2)+p*G*S**2/2)**2
    bound=Q('.414214')
    need((1+bound)**2>2)
    for sign in [-1,1]:
        R=P1.subst([sign*bound*t,2*G])
        for i in range(2):positive(projective(R,i),('edge',sign,i))
def local():
    d,y,x,z,w=variables(5)
    a=d+2*y;b=d-2*y
    f=(y+w)/2+z+c*a*a
    g=(y+w)/2-z+c*b*b
    E=(n-1)*y*y+(comb(n+1,2)+1)*z*z+comb(n+1,3)*w*w+2*y*w+c*(a**3-b**3)
    E+=a*a*f+b*b*g-(a*a*f*f+b*b*g*g)/2
    E+=x*(alpha*(a-b)+beta*(a**3-b**3)+k*(a*a+b*b)-h*(a**4+b**4)
           -p*(a*a*f+b*b*g)-q*(a*a*f*f+b*b*g*g)+B*x)
    need(all(i[3]+i[4]<=2 for i in E))
    P.n=3
    def coef(i,j):return P({idx[:3]:v for idx,v in E.items()if idx[3:]==(i,j)})
    A=coef(2,0);D=coef(0,2);C=coef(1,1)/2
    r=coef(1,0);s=coef(0,1);F=coef(0,0)
    R=4*(A*D-C*C)*F-D*r*r-A*s*s+2*C*r*s
    need(all(i%2==0 for i,j,k in R))
    R=P({(i//2,j,k):v for (i,j,k),v in R.items()})
    need(comb(n+1,2)+1>8*(Q(1,2)+l*q)*Q(5,4))
    u,v,w=variables(3)
    for sign in [-1,1]:
        S=R.subst([4*(1-v)**2*u,sign*v,l*w])
        for i in range(3):positive(projective(S,i),('site',sign,i))
if __name__=='__main__':
    edge()
    local()
