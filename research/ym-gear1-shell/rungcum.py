"""One real cumulant per moving interval. Rational comparisons, no sampling."""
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
# s, ellipse parameter, left length, multiplier on k, r in d=4 and d=5
families={
  10: (Q('.72'),[
     (4,8,'.505',6,'3.00','3.36'),
     (8,10,'.382',11,'2.23','2.37'),
     (16,12,'.307',20,'1.94','2.01'),
     (32,14,'.2561',37,'1.81','1.85')]),
  22: (Q('1.06999'),[
     (4,8,'.505',8,'2.15','2.35'),
     (8,10,'.382',14,'1.80','1.89'),
     (12,12,'.307',20,'1.65','1.71'),
     (32,14,'.2561',48,'1.53','1.55')])
}
def foils():
    # Massless periodic nonzero modes. Minimum transverse frequencies.
    z=1/ebounds(P)[1]
    for d,g,count,lower in ((4,1,12,'.208'),(5,2,300,'.222')):
        r=2*(d-1)*(d-2)
        need(count==(r if g==1 else r*(r+1)//2))
        value=1+count*z**g
        need(ebounds(2*Q(lower))[1]<value)
        print(d,'spin wave D >',lower)
    # The Wilson circle bound at b=8 for half-time >=14 is a prior result.
    need(Q('.105')>Q(1,C))
def B(k,t):
    b0=families[t][0]
    x,X=logbounds(Q(k,t))
    return (b0+a*((k-t)*h-(1-kappa)*X),
            b0+A*((k-t)*H-(1-kappa)*x))
def crossing(v,t):
    k=t
    while B(k,t)[1]<v:k+=3
    need(k>t and B(k,t)[0]>v and B(k-3,t)[1]<v)
    return k
def base(t,b):
    # D_{2n} <= 96 theta n^4 min((b/.827)^(4n), exp(-4 delta n))
    need(0<b<a*t*h)
    n=2**(t-1);theta=Q('.016345')
    c=96*theta*C*n**4*2**(32*t)
    if t==10:
        need(n==512 and c*(b/Q('.827'))**(4*n)<1)
    else:
        need(n==2**21 and b==Q('1.06999'))
        need(c<2**(32*t+120) and (32*t+120)*H<4*Q('.0006')*n)
    amin=Q('.0315')if t==10 else Q('.0000311')
    # lower bound for exp(b/alpha)*2^-t*(t log2)^(1-kappa)*alpha^(-kappa)
    lo=ebounds(b/A)[0]/2**t
    need((lo/amin)**121*(t*h)**70>A**51)
    print('start',t,'A0 >',float(amin))
def prefix(t,q,r):
    # q is the actual cumulant order.
    if t==10:
        m=4096
        u,h={77:('.903','.0043'),142:('.883','.0077'),259:('.851','.0137'),480:('.800','.0242')}[q]
        u,h=Q(u),Q(h)
        need(u+h<Q('.936'))
        need(4*Q(12)*Q('.016345')*((u+h)/Q('.936'))**(4*m)*(r/h)**q<1)
    else:
        m=2**24
        u,h=Q('1.06999'),Q('.00001')
        need(u+h==Q('1.07') and 1-h*h/2>1/(1+h))
        need(h+h<Q('.0001'))
        need((r/h)<2**18 and (18*q+2)*H<4*Q('.0005')*m)
    return u
def run():
    foils()
    need(3*A*H<Q('.7728'))
    # y=2 density losses in up to five dimensions.
    need(sum(16*2**i for i in range(5))==496)
    need(Q(496,2)<C and Q(32,C)<Q(1,10) and 16*496<=C)
    for t,(b0,table) in families.items():
        base(t,b0)
        print('first k crossing 2.48, 8, 18.5:',*[crossing(Q(v),t) for v in ('2.48','8','18.5')])
        k=t+3
        for s,E,w,c,r4,r5 in table:
            w=Q(w)
            need(0<w<=b0 and w*(E-1)**2/(4*E)>=3*A*H)
            need(Q(1)+2*3*a*h/w>2)
            # Nodal term normalized by C N^s, largest remainder at first k.
            v=Q(E**c,2**(7*s))
            need(v<1 and 2**(24*s)*v**k<=Q(1,8))
            for d,r in [(4,Q(r4)),(5,Q(r5))]:
                u=2**(s+d)*(E*w/(4*r))**c
                need(u<1 and (C*r/w)*u**k<=Q(1,4))
            print('s',s,'prefix',float(prefix(t,c*k-1,Q(r4))),'orders',c*k-1,'to',c*crossing(Q('18.5'),t)-1,'through 18.5')
if __name__=='__main__':run()
