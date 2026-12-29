"""Variational lower for the Wilson eigenvalue. Requires qbbridge.py (IV) and python-flint."""
from qbbridge import *
from math import comb
n=192
nu=1152
v=R('.88')
def incidence():
    # One Wilson face removed, media parameter H in [1.196,1.2].
    l=R('1.196')
    def c(h,j):return (j+1)*I(h,j+1)/I(h,1)
    d=1+c(l,2)-c(hi,1)**2
    assert d>0 and c(hi,1)+c(hi,3)-c(l,2)*c(l,1)<R('.65')*d
    def r(j):return c(3*hi,j)/(j+1)
    top=sum((c(hi,j-2)+c(hi,j)+c(hi,j+2))*(j+1)*r(j)**4 for j in range(2,6))
    assert R("1.8")/8<R('.30')
    tail=3*7**2*r(6)**4/(1-R('.3')**4*(R(8)/7)**2)
    assert c(l,1)>R('.564') and c(hi,2)<R('.166') and top+tail<R('.032')
    assert 1+R('.166')+R('.032')-R('.564')**2<v
    print('one face',d,top+tail)
    m=R('.5714')
    assert n*(20*m)**2/(192+24*G+24*v+120*m*m-160*m)>127
def tiltplane(h):
    t=R('.007')
    x=q(h);z=q(h+t);u=hi+2*t
    assert (1+3*I(u,3)/I(u,1))/4-q(lo)**2<R('.22')
    e=8*q(u)**14/(1-q(u)**14)
    assert 2*z*z>e
    A=1+64*x**4*z*z+32*x**6*(2*z*z-e)**2+88*x**8*(4*z*z-e)**2
    return A*(-16*R('.22')*t*t).exp()*(1-q(u)**16)**2
def trial(a,H,t):
    assert t>=0 and H+2*t<R('1.2')
    h=a+t
    x=q(h)
    D=(1+3*I(h,3)/I(h,1))/(16*q(H+t))-q(H+t)/4
    L=tiltplane(h)
    f=1-1/L
    m=2*x+D*f
    Cstar=nu*2*x*x*(1-f)
    assert m>R(".5714")
    M=n*m
    y=q(a)
    r=I(a,3)/I(a,1)
    r3=I(a,4)/I(a,1)
    r4=I(a,5)/I(a,1)
    J=17184/y**8+864/(r*y**6)
    N=n*m*m
    Var=R(127)
    k=(191*N-n*v+Var-Cstar)/2
    assert k>0 and D>0
    A=2*n*m*(y**4+191*k/J)
    B=2*y**6*Cstar/nu-k/J
    assert B>0 and A*D>B*nu*2*x*x
    two=1+y**4*N+y**6*Cstar**2/nu+k*k/J
    # Three marked plaquettes
    p=2*I(h,1)/h
    err=(4*n)**3/p**n
    assert err<R('.0001')
    T=n*v+M*M/n
    assert (3-9/R(n))*M*M>3*n*v
    y3=(M**3+2*M*Var-err-3*M*T-6*n*(n*G).sqrt()+4*M)/6
    d=y*y/r
    assert d>1 and y**3/r3<d**3 and y**4/r4<d**6
    b3=953792+197376*d+9600*d*d+1792*d**3
    assert y3>0
    three=y3**2*y**12/b3
    # Fourth degree, omitting quadruples complementary to a pair on a cube
    # E Phi^2 S2 <= M^2 T + 4 M n sqrt(nG) + 4n^2 G
    # E Phi S3 >= 2 M^2 - 8n sqrt(nG)
    assert (4-24/R(n))*M**3>12*n*v*M+24*n*(n*G).sqrt()
    y4=(M**4-6*(M*M*T+4*M*n*(n*G).sqrt()+4*n*n*G)+8*(2*M*M-8*n*(n*G).sqrt())-6*16*n)/24-16*960
    b4=comb(n,4)+(d**6-1)*nu*comb(n-2,2)/6+2*64*10*186*d**6
    assert y4>0
    four=y4**2*y**16/b4
    cost=(-48*G*t**2).exp()
    V=cost*(two+three+four)
    return m,Cstar/nu,two,three,four,cost,V
def price(H):
    C0=R('.358237641533')
    C1=R('.446412653522')
    u=(q(H)/q(lo)).log()/(q(hi)/q(lo)).log()
    assert (C1/C0).log()>48*G*(hi-lo)**2
    assert 0<u<1
    return C0*(u*(C1/C0).log()+48*G*u*(1-u)*(hi-lo)**2).exp()
def row(a,H,t,verbose=True):
    r=trial(R(a),R(H),R(t))
    phi=(price(R(H))/r[-1])**3
    if verbose:print(a,H,t,*[round(float(x),10)for x in r],phi)
    z=phi/wbar
    upper=phi*(1+R('.013')*(1-z))
    print('ratio upper',upper)
    assert R('.0204')<phi<wbar
    return upper
def checks():
    incidence()
    b=R('1.195')
    u=(q(b)/q(lo)).log()/(q(hi)/q(lo)).log()
    assert lo+(b-lo)/u>R('1.19997')
    assert tiltplane(lo)**4>R('1.13723') and tiltplane(R('1.19997'))**4>R('1.14398')
    print(lo+(b-lo)/u,tiltplane(lo)**4,tiltplane(R('1.19997'))**4)

def gate(cap,eps):
    w,e=R(cap),R(eps)
    assert (1+w)/(1-e)<1+wbar
    t=(1+w)**2
    l=(1-2*e)/(2*t)
    charge=(((t-1).sqrt()+R('1.415')*e*t)/((1-e)**2*(1-2*e)))**2
    print('seam',l,charge)
    assert l>R('.47965') and charge<R('.04240')
if __name__=='__main__':
    checks()
    x=wbar/(1-R('.51')/8)
    assert R('.51')*x**2<R('.013')*wbar
    assert 1+R('.0204')>R('.51')*(1+(1+x**2).sqrt())
    tests=[
        ('1.195','1.196','.020446','.00050'),
        ('1.196','1.19635','.0207997','.00017'),
        ('1.19635','1.19648','.0209348','.000039'),
        ('1.19648','1.19650','.0209469','.000027'),
        ('1.19650','1.19652','.0209716','.000003')]
    for a,b,w,e in tests:
        assert row(a,b,'.00173')<R(w)<wbar
        gate(w,e)
