"""Checks of the masks, orientations, entropy dual and SU(2) constants."""
from coarseflux import *
from math import isqrt
def mask(N,j,r=0):
    return sum(Q((-1)**(r-k)*comb(r,k)*comb(N-r,j-k),2**N)for k in range(r+1)if 0<=j-k<=N-r)
def score(a,b):return (b-a)/(a+b)if a+b else Q(0)
def I(H):
    return sum((H[i]-H[i-1])*score(H[i-1],H[i])/2 for i in range(len(H)))
def labels(T):
    x,y,z,w=[sum(mask(n+1,j,r)*v for j,v in enumerate(T))for r in range(4)]
    u=x+z
    a=u+2*y;b=u-2*y
    f=(y+w)/2+z+c*a*a;g=(y+w)/2-z+c*b*b
    F=a*f;G=b*g
    D=(n-1)*y*y+(comb(n+1,2)+1)*z*z+comb(n+1,3)*w*w+2*y*w
    D+=c*(a**3-b**3)+a*F+b*G-(F*F+G*G)/2
    L=sum(mask(n+1,j)*v*v for j,v in enumerate(T))
    need(D<=L+F-G-((a-F)**2+(b-G)**2)/2)
    return a,b,F,G,L
def tests():
    N=n+1
    for i in range(N+1):
        for j in range(N+1):
            need(sum(mask(N,r,i)*mask(N,r,j)/mask(N,r)for r in range(N+1))==Q(i==j,comb(N,i)))
    for j in range(n+2):
        need(sum(mask(N,j,r)*v for r,v in enumerate([1,2,1]))==mask(n-1,j-2))
        need(sum(mask(N,j,r)*v for r,v in enumerate([1,-2,1]))==mask(n-1,j))
    for m in [1,2,3,7,16,21]:
        H=[Q((i**3+7*i+3*m)%19)**2 for i in range(m)]
        H[0]=0
        Y=[sum(2*mask(n,j)*H[((i-j)//2)%m]for j in range(i%2,n+1,2))for i in range(2*m)]
        need(sum(Y)==2*sum(H))
        V=[2*score(v,Y[(i+1)%(2*m)])for i,v in enumerate(Y)]
        L=[labels([V[(2*i+j-1)%(2*m)]for j in range(n+2)])for i in range(m)]
        need(sum(z*(b-a-r)for z,(a,b,f,g,r)in zip(H,L))==2*I(Y))
        for i,(a,b,f,g,r)in enumerate(L):
            need((b,g)==(L[i-1][0],L[i-1][2]))
            need(abs(a)<=2)
        E=sum(z*(r+f-g-((a-f)**2+(b-g)**2)/2)for z,(a,b,f,g,r)in zip(H,L))
        E+=sum((H[i]+H[i-1])*(score(H[i-1],H[i])-b+g)**2/2 for i,(a,b,f,g,r)in enumerate(L))
        need(E==I(H)-2*I(Y) and E>=0)
    print('orthogonal masks, signed flux and orientation OK')
def root(x):
    return Q(isqrt((x.numerator*10**30)//x.denominator)+1,10**15)
def bounds():
    m=Q('.05')
    g=Q('.344247')
    need(g**2>Q('.074184')**2*24*Q('3.141593')**2/11)
    M=m*root(Q(6))
    t=Q(3*n,64)
    need(M*t/g<=l)
    C=Q(16,3)*B*t*t/g
    U=g/(1-C*M)
    K=(root(Q(2,3)*(1+Q('.09843924')+m/2+m*m/8))+m*m/(2-m*m))**2
    lower=6/root(Q(6))/8/(1+m/2)/K
    need(C*M<1 and U<Q('.39726')<Q('.39758')<lower)
    print('millionths up/down',(10**6*U).__ceil__(),(10**6*lower).__floor__())
if __name__=='__main__':tests();bounds()
