"""Critical-width real pressure test. Exact driving constants and schedules.
No pressure hypothesis at the unproved couplings is counted as data."""
from fractions import Fraction as Q
from math import factorial
def need(x):
    if not x: raise ArithmeticError()
def logbounds(x,n=96):
    x=Q(x);need(x>=1)
    y=(x-1)/(x+1)
    t=sum(2*y**i/i for i in range(1,2*n,2))
    return t,t+2*y**(2*n+1)/((2*n+1)*(1-y*y))
def ebounds(x,n=70):
    x=Q(x);need(0<=x<n)
    t=sum(x**j/factorial(j) for j in range(n))
    return t,t+x**n/factorial(n)/(1-x/(n+1))
p,P=Q('3.1415926'),Q('3.1415927')
a,A=11/(3*P*P),11/(3*p*p)
h,H=logbounds(2)
kappa=Q(51,121)
C=8192
from math import isqrt
E0,E=ebounds(1)
def width(k):return (k-1).bit_length()
def floorq(x,den=10**18):
    return Q(x.numerator*den//x.denominator,den)
def ceilq(x,den=10**18):return -floorq(-x,den)
def lbd(x):
    x=Q(x);need(x>0)
    d=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**max(0,d) * Q(1,2**max(0,-d)):d-=1
    u=x/(Q(2)**d)
    need(1<=u<2)
    c,b=logbounds(floorq(u),28)
    b+=Q(1,10**18)
    return floorq(c+min(d*h,d*H)),ceilq(b+max(d*h,d*H))
def ceilpow(d,b):
    a=isqrt(d*d//2**b)
    return a+int(a*a*2**b<d*d)
def size(k):
    h=width(k);P0=24*h
    T=k*h*h
    J=((24*T)**2-1).bit_length()
    B0=67584*k*T*T
    B=sum((P0*2**j-1)*ceilpow(B0,3*j)for j in range(1,J+1))
    need(B<3*P0*B0)
    return P0,J,B
def Lbounds(t,k):
    # L=-log(1-exp(-512 exp(-X))). Used on endpoints with u<4.
    r=Q(k*width(k),t*width(t))**2
    c,d=lbd(Q(1,r))
    y=1+(k-t-9)*h+min(c,d)
    Y=1+(k-t-9)*H+max(c,d)
    if k>t+9 and y>20:
        need(ebounds(20)[0]>10**8)
        return floorq(y),ceilq(Y+Q(1,10**8))
    need(k>=t+9)
    u=512*Q(2)**(t-k)*r
    v=floorq(u/E);V=ceilq(u/E0)
    need(0<v<=V<4)
    # each expression decreases as its positive argument increases
    ev=ebounds(v,26)[0];eV=ebounds(V,26)[1]
    return lbd(eV/(eV-1))[0],lbd(ev/(ev-1))[1]
def bare(t,k):
    l,u=Lbounds(t,k)
    x=a*(l+kappa*lbd(1+l)[0]);y=A*(u+kappa*lbd(1+u)[1])
    return floorq(x,10**7),ceilq(y,10**7)
def ring(t,endpoint):
    lo=t+9;hi=t+10
    x=Q(endpoint)
    while bare(t,hi)[0]<x:hi=t+2*(hi-t)
    while hi>lo+1:
        k=(lo+hi)//2
        if bare(t,k)[0]<x:lo=k
        else:hi=k
    need(bare(t,lo)[1]<x<=bare(t,hi)[0])
    return hi
def controls():
    # Free oscillators. In the five-dimensional comparison keep only
    # the 24*25/2 independent global color singlet pairs.
    for deg,power,level in [(12,1,'.208'),(300,2,'.222')]:
        lower=deg/ebounds(power*P)[1]
        need(1+lower>ebounds(2*Q(level))[1])
    # Control in the interacting Wilson circle, using the separate
    # Ward lower bound D>.105 when b>=8 at these periods.
    for t in [12,64]:
        k=ring(t,'8')
        need(2**(t-1)>=14 and 1<C*Q('.105'))
        print('U(1) first failure at or before',k,'start',t)
def start():
    # Uniform elementary disk on d<=5 at both parities
    r=Q(1,10**5)
    theta=Q(1,1000)
    s=2*r/(1-theta)**29
    need(s*784<1 and s/(1-784*s)<theta)
    need(20*theta/(1-theta)<1 and ebounds(12)[0]*r>1)
    # u>=512/e, b<=exp(-u)
    need(A*(1+kappa)<Q(9,10) and 512/E>12)
    need((512-12*E)/2>230 and 64*E*(12*width(12))**2/2**12<98)
    need(Q(230-196)*2**12/E>(13+5*12)*H)
    need(2*36*E0/512>Q('.382'))
    # Optional 4D SU(2) large-disk input: through X_25 for t=12.
    u25=512*Q(2)**(12-25)*Q(25*width(25),48)**2/E
    need(u25>Q('.155'))
    for v,V in [('.155','.2'),('.2','.35'),('.35','1')]:
        e=ebounds(Q(v),30)[0]
        g=lbd(e/(e-1))[1]
        b=A*(g+kappa*lbd(1+g)[1])
        need(2*lbd(Q('.936')/b)[0]>Q('.45')*Q(V))
    need(lbd(Q('.936'))[0]>-Q('.07'))
    need((Q('.45')-Q(196,512))*Q('.155')*8192>(13+4*13)*H)
def analytic():
    # Scalar comparisons for every k>=13. The bases below start
    # monotone inductions or are the k-independent estimates.
    k=13
    need(Q(13,12)**2*Q(5,4)**2<2)
    need(1+4+(k-12)*H<k and 4*E<11)
    need(Q(2,3)**2*2<1 and Q(2,3)**2*Q(4,3)**3<4)
    # 2 log 2 times 4 / (2 sqrt(2)) > 1, and / sqrt(8)> 1+eps.
    need((8*h)**2>8*Q(3,2)**2)
    need(Q(3,2)**2>2)
    need(4*24**2<Q(1,2)*67584*k)
    need(Q(2*704,576*16)<1)
    need(100*k+3<2**k)
    # P0/2=12 h with h>=4. w<=log(25 k h^2)<=log25+3h log2.
    need(lbd(25)[1]+3*4*H+3<12*4)
    need(2**(4*k)>Q(18*67584,200)*k**7 and Q(k+1,k)**7<16)
    need(2*P<7 and H+Q(1,200)<1 and 2*H>1)
    need(ebounds(4/Q(200))[1]<2 and ebounds(4)[1]<64)
    need(ebounds(1)[1]+1<4)
    need(25600*2*24*k*C*2**(11*k)<ebounds(16)[0]**k)
    need(2**12<ebounds(16)[0])
def schedules():
    for t in [12,64]:
        for s in ['1.19652','2.48','4','8','18.5','1950','8500']:
            k=ring(t,s);P0,J,B=size(k)
            b,B1=bare(t,k)
            print(t,s,k,k-t,P0,J,B,'upper in 1e-7 units',int(10**7*B1))
if __name__=='__main__':
    controls()
    start();analytic();schedules()
    print("constant checks only. The pressure-band estimates are separate inputs.")
