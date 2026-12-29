"""Rational endpoint certificate for the short Wilson ratio.
The low/high Gram ceilings here are inputs, listed in the accompanying text.
"""
from fractions import Fraction as Q
from math import comb,isqrt
import sys
wstar=Q('.020975')
def ceil_num(x):return -((-x.numerator)//x.denominator)
def up(x,d=10**12):return Q(ceil_num(x*d),d)
def root(x,d=10**12):return Q(isqrt(int(x*d*d))+1,d)
def cb(x,d=10**12):
    a,b=0,2*d
    while b-a>1:
        k=(a+b)//2
        if Q(k,d)**3>=x:b=k
        else:a=k
    assert Q(b,d)**3>=x
    return Q(b,d)
def budget(j,floor=None):
    if j==119:
        data=['.06156285 .14399343 .05949168','.02768365 .0541205 .02424942','.00295835 .00584048 .00570813']
        raw='.057262176692 .00559939293434 .00420772684282 .046957538886 .00365501446964 .000004518 .00763339 .000122023'
        floor=floor or '1.13723'
        U=Q('.21')
    else:
        assert j==120
        data=['.07030706 .16032936 .06812767','.03050126 .05921441 .02732780','.00336525 .00658706 .00629805']
        raw='.089532760853 .01450880864223 .01671022193680 .074109277802 .01291808730694 .000005438 .00881131 .000398372'
        floor=floor or '1.14398'
        U=Q('.11')
    z=Q('.96')
    f=Q(floor)
    x,y,g,k,v,u,d,t=map(Q,raw.split())
    a=[[Q(jj) for jj in rr.split()] for rr in data]
    b=((x+y+g)/f**2+u)/z**2
    c=root(((k+y+v)/f**2+u)/z**2)
    return a,b,c,d+t/f,U
def positive(bs,budget=28):
    if min(bs)>=0:return
    if bs[0]<0 or bs[-1]<0 or budget==0:raise ArithmeticError(min(map(float,bs)))
    l,r=[],[]
    while bs:
        l.append(bs[0]);r.append(bs[-1])
        bs=[(a+b)/2 for a,b in zip(bs,bs[1:])]
    positive(l,budget-1);positive(r[::-1],budget-1)
def nonnegative(poly,l,h):
    # Power -> Bernstein on [l,h], then subdivide exactly if necessary.
    n=len(poly)-1
    c=[sum(comb(i,k)*poly[i]*l**(i-k) for i in range(k,n+1))*(h-l)**k for k in range(n+1)]
    positive([sum(Q(comb(j,k),comb(n,k))*c[k] for k in range(j+1)) for j in range(n+1)])
def check_sector(row,p,m,q,h,w,U):
    l,s,r=row
    assert p>1 and min(m,q,h)>0 and w>=0
    end=l+h+r
    u,v,a=l*p,root(2*m*h/3),root(2*q*r/3)
    knots=sorted({Q(0),end,*[e for e in (u,v,a) if e<end]})
    for t,b in zip(knots,knots[1:]):
        poly=[w,Q(0),Q(0),Q(2),Q(0),Q(0),U]
        if b<=u:poly[3]-=2/p
        else:poly[2]-=3*l;poly[0]+=p*p*l**3
        for cap,price,th in [(h,m,v),(r,q,a)]:
            if b<=th:poly[4]-=Q(9,4)/price
            else:poly[2]-=3*cap;poly[0]+=price*cap**2
        nonnegative(poly,t,b)
def objective(j,line,floor=None,check=True):
    a,b,c,d,U=budget(j,floor)
    L,H,m,p1,p2,p3,q1,q2,q3,w=map(Q,line)
    assert 0<=L<H<=1
    high=H*c
    small=min(high,root(b-(L*c)**2))
    val=m*b+w
    for row,p,q,mu in zip(a,[p1,p2,p3],[q1,q2,q3],[1,3,3]):
        if check:
            check_sector(row,p,m,q,high,w,U)
            check_sector(row,p,m,q,small,Q(0),U)
        val+=mu*((p*p)*row[1]**3+q*row[2]**2)
    return val
def final(j,table):
    a,b,c,d,U=budget(j)
    x=Q(0);obj=Q(0)
    for line in table:
        assert Q(line[0])==x
        x=Q(line[1]);obj=max(obj,objective(j,line))
    assert x==1
    B=cb(obj)
    assert U*B**3<=Q('.51')*wstar
    assert max(row[0]+row[2]+c for row in a)**3*wstar < B**3/8
    v=up(Q('.96')*(B+d))
    print(j,float(B),float(v),flush=True)
    return v

def endpoints():
    table={}
    table[119]=[['0', '.8', '0.5385201334', '1.2583259050', '1.2956273694', '1.3541541351', '2.6165455853', '0.2884902150', '0.0192807438', '0.0000000000'], ['.8', '.92', '0.5129157734', '1.2751608205', '1.3005236551', '1.3538581152', '2.7527538174', '0.2928962126', '0.0193214032', '0.0022807960'], ['.92', '.97', '0.4692067839', '1.3216227720', '1.3103737701', '1.3532742367', '2.8190463063', '0.3020285248', '0.0194016831', '0.0050337539'], ['.97', '.99', '0.4743508542', '1.3127266065', '1.3091143613', '1.3533488261', '2.8735170047', '0.3008178136', '0.0193914211', '0.0051669479'], ['.99', '.999', '0.4815072478', '1.3029364992', '1.3073873064', '1.3534498125', '2.9007534631', '0.2992156493', '0.0193775309', '0.0049936397'], ['.999', '1', '0.4823866823', '1.3017980734', '1.3071861940', '1.3534620050', '2.9037785126', '0.2990186344', '0.0193758540', '0.0049699304']]
    table[120]=[['0', '.8', '0.6289081420', '1.2353485300', '1.2962086187', '1.3590924379', '3.6604286683', '0.3080870185', '0.0217991492', '0.0000000000'], ['.8', '.92', '0.5966863840', '1.2520482931', '1.3011344380', '1.3587924065', '3.8598382854', '0.3128048333', '0.0218467870', '0.0053081476'], ['.92', '.97', '0.5393709303', '1.2987883812', '1.3115831567', '1.3581654571', '3.9544677752', '0.3232184525', '0.0219464101', '0.0118033438'], ['.97', '.99', '0.5130157021', '1.3294506108', '1.3173027486', '1.3578275420', '4.0116000610', '0.3291717084', '0.0220001506', '0.0149493506'], ['.99', '.999', '0.5066568028', '1.3378641483', '1.3187785374', '1.3577404510', '4.0447000775', '0.3307538362', '0.0220140064', '0.0159500674'], ['.999', '1', '0.5073659112', '1.3366991622', '1.3185945872', '1.3577502756', '4.0492577160', '0.3305870881', '0.0220124431', '0.0159419765']]
    return [final(j,table[j]) for j in (119,120)]
if __name__=='__main__':
    v0,v1=endpoints()
    assert v0<=Q('.358237641533') and v1<=Q('.446412653522')
