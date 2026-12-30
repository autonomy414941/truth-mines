"""Dyadic transfer with a variable coefficient on the fourth moment."""
from bernscore import *
n=8
def chart(F,axis):
    C={}
    for i,x in F.items():
        t=sum(i[:2])-2
        need(t>=0)
        idx=list(i);idx[axis]=t
        add(C,tuple(idx),x)
    return P(C)
def edge(l,obs,c,p,q,B,L0,L1):
    t,G,u=variables(3)
    S=1+t*t
    X=1-2*t-t*t;Y=1+2*t-t*t
    N=X**3+Y**3
    s=4*t*(1-t*t)
    need(not (Y*Y-X*X-2*s) and not (Y*Y+X*X-2*S**2))
    K=16
    M=Q(3*n,64)
    A=Q(n-1,2)*N*S**(K-3)+(n-3)*S**K
    w=Q(1)
    for i in range(9):
        if i%2==0:A-=2*(n-2)*w*(s/2)**i*S**(K-2*i)
        w=w*(Q(3,2)-i)/(i+1)
    A=Y*A/(2*M)+Q(4,3)*obs*u*(Y*Y-X*X)**2*S**(K-3)
    P1=-A
    for k,(alpha,beta,a,h) in enumerate((L0,L1)):
        T=(Y**(3+k)-X**(3+k))*(alpha*G+beta*G**3)
        T+=(Y**(3+k)+X**(3+k))*(-a*G**2+h*G**4)
        P1+=T*u**k*Y**(1-k)*S**(K-3)
    n1=S*S*Y
    n2=u*l*N
    gap=s-G*S*S
    P1*=(n1+q*n2)
    P1+=Y*N*(n1*(q*gap**2-p*G*gap*S**2)-n2*p*p*G*G*S**4/4)*S**(K-7)
    bound=Q('.414214')
    need((1+bound)**2>2)
    for sign in [1,-1]:
        R=P1.subst([bound*t,2*sign*G,u])
        for i in range(2):positive(chart(R,i),('edge',sign,i),87)
def local(l,obs,c,p,q,B,L0,L1):
    d,y,x,z,w=variables(5)
    a=d+2*y;b=d-2*y
    aa,beta,k,h=[a+x*b for a,b in zip(L0,L1)]
    x=l*x
    f=(y+w)/2+z+c*a*a
    g=(y+w)/2-z+c*b*b
    E=(n-1)*y*y+(comb(n+1,2)+1)*z*z+comb(n+1,3)*w*w+2*y*w+c*(a**3-b**3)
    E+=a*a*f+b*b*g-(a*a*f*f+b*b*g*g)/2
    E+=x*(aa*(a-b)+beta*(a**3-b**3)+k*(a*a+b*b)-h*(a**4+b**4)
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
        S=R.subst([4*(1-v)**2*u,sign*v,w])
        for i in range(3):positive(projective(S,i),('site',sign,i))
def row(s):
    l,obs,c,p,q,B,*L=map(Q,s.split())
    return l,obs,c,p,q,B,L[:4],L[4:]
table="""
0.1648 0.034 0.06 -1.0 8 .55 0.763729 0.160178 0.135332 0.041375 0.236006 0.609721 0.348015 -0.354796
0.1648 0.074 0.06 -1.0 8 .6408 0.751831 -0.295862 0.121432 0.56909 0.330255 1.128777 0.418549 -0.902738
0.1648 0.122 0.06 -1.0 9 .766 0.737607 -0.251559 0.105117 0.541689 0.450788 1.138014 0.515743 -0.863153
0.1648 0.18 0.06 -1.0 9 .9555 0.811665 -0.317912 0.212618 0.647422 0.51988 1.201922 0.478877 -0.937275
0.0412 0.25 0.06 -1.0 9 .837 0.733447 0.270485 0.099383 -0.075955 0.467607 -0.137763 0.219552 0.303135
"""
def front():
    from math import isqrt
    # All constants in the scalar comparison and in the angular price
    # at the larger cap.
    m=Q('.071'); m0=Q('.069'); a=Q(3,8)/Q('.1648')
    g2=6*(m*a)**2
    need(g2<Q('.39574')**2)
    need(g2>Q('.0852')**2*24*Q('3.141593')**2/11)
    w=Q(2,3)*(1+Q('.1085')+(m-m0)/2+7*m*m/8)
    N=10**11
    t=Q(isqrt(w.numerator*N*N//w.denominator)+1,N)
    K=(t+m*m/(2-m*m))**2
    need(K<Q('.74697'))
    need((Q('.39585')*8*(1+m/2)*K)**2<6)
    print('scalar < .39574, necessary > .39585')
def run():
    front()
    w=Q(0);mu=Q(3,8)
    rows=[row(s)for s in table.strip().splitlines()]
    need(len(rows)==5)
    for i,r in enumerate(rows):
        l,o,c,p,q,B,L0,L1=r
        print("row",i+1,flush=True)
        need(l==Q('.1648')/(4 if i==4 else 1) and q>0)
        w+=mu*l*B*(Q(16,3) if i==4 else 1)
        need(w<=o)
        print("price after this row",w,flush=True)
        edge(*r)
        local(*r)
        if i==4:local(l,o,c,p,q,B,[a+b for a,b in zip(L0,L1)],[0]*4)
    need(w==Q('.24894894') and w<Q(1,4))
    print("passed all levels")
if __name__=='__main__':run()
