"""Test the split multiplication identity by sphere sums and by integrating
the paired linear forms on the positive real pencil."""
from math import sqrt,pi,sin,cos,log,exp
from loc15 import run_gp
def solve(q,a,t):
    Y=q**t; R=q/Y; S=Y+R; C=(1+q)**2-a*S; D=S-a
    u=2*D/(C+sqrt(C*C-4*q*D*D))
    return Y,R,u
def check(p,ap,t,l,m,h,k):
    q=1/p; a=ap*q
    Y,R,u=solve(q,a,t)
    z=1-u*R; zz=1-u*Y
    n=l+m
    def series(y,h):
        j=y*y/q
        return sum(j**i for i in range(h))+j**h/(1-y)
    def f(y,h):
        return 1+(1-u*q/y)*(series(y,h)-1)
    def rho(h,j):
        if j<=2*h:return p**(j//2)
        return 2*p**h
    def mean(i,h):
        if i==0:return 1+z*((1-a*Y/(1+q))/(1-Y**2)-1)
        v=(sum(Y**j*rho(h,j) for j in range(i))+Y**i*rho(h,i)/(1-Y))/(1+Y)
        return 1+z*(v-1)
    def tail(h):
        d=max(2*h,n)
        return (sum(R**j*mean(j,h) for j in range(n+1,d+1))+R**(d+1)/(1-R)*f(Y,h))
    lhs=(1+q)*mean(0,h)+(1-Y*Y)*sum((R/Y)**j*mean(j,h) for j in range(1,n+1))
    lhs+=Y**(-n)*(1-Y)*(tail(h)+tail(k))
    rhs=(1-R**2)/zz*f(R,l)*f(R,m)
    return abs(lhs/rhs-1)
def finite():
    err=cnt=0
    for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,97,101,997]:
        s=int(2*sqrt(p))
        for ap in sorted({-s,0,s,1,-1}):
            for t in [0.001,0.02,0.1,0.37,0.5,0.78,0.96]:
                for l in range(7):
                    for m in range(l+1):
                        for i,j in [(0,0),(1,0),(0,2),(3,1)] if l==m else [(0,0)]:
                            h=m+i;k=m+j
                            e=check(p,ap,t,l,m,h,k)
                            assert e<1e-9,(p,ap,t,l,m,h,k,e)
                            err=max(err,e);cnt+=1
    print(cnt,err)
if __name__=='__main__':finite()

def arch(R,t,N=192):
    import numpy as np
    from scipy.special import ellipj,ellipk,roots_jacobi
    from scipy.linalg import eigh
    k=4*R/(1+2*R)
    period=2*ellipk(k)/sqrt(1+2*R)
    def s(z):return pi/4+ellipj(2*sqrt(1+2*R)*z,k)[3]/2
    def F(z):return 1-2*R*np.cos(4*s(z))
    def V(z):return (1-4*R**2)*(1-1/F(z))/4
    freq=np.fft.fftfreq(N,1/N)*(2*pi/period); x=np.arange(N)*period/N
    D2=np.fft.ifft(np.fft.fft(np.eye(N))*(-freq**2)).real
    H=D2+16*t*(1-t)*np.diag(V(x))
    val,vec=eigh(H,subset_by_index=[N-1,N-1])
    coeff=np.fft.fft(vec[:,0])/(N*vec[0,0]); mask=np.abs(coeff)>5e-13
    def phi(u):return np.real(np.exp(1j*np.asarray(u)[...,None]*freq[mask])@coeff[mask])
    nodes,wt=roots_jacobi(80,-t,-t)
    def arc(v,w,a,b):
        h=(b-a)/2
        u=a+h*(nodes+1)
        kernels=np.abs(np.sin(s(v+w)-s(v-w))*np.sqrt(F(u))/
                       (np.sin(s(u)-s(v+w))*np.sin(s(u)-s(v-w))))
        return h*np.sum(wt*((1-nodes**2)*kernels)**t*phi(u))
    err=cnt=0
    for j in [0.05,0.13,0.25,0.38]:
        w=j*period
        ratios=[]
        for i in [0,0.08,0.177,0.239,0.367,0.531]:
            v=i*period
            ratios.append((arc(v,w,v-w,v+w)+arc(v,w,v+w,v-w+period))/phi(v))
        err=max(err,np.ptp(ratios)/ratios[0])
        cnt+=len(ratios)
    print('R,t,evaluations,relative spread',R,t,cnt,err)
    assert err<2e-8
if __name__=='__main__':
    for R in [0.05,1/6,0.33,0.45]:
        for t in [.07,.31,.5,.66,.83]:arch(R,t)
