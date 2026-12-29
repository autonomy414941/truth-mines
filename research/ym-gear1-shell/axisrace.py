"""Endpoint pressure profile by integer polynomials. Optional 'integral' uses mpmath."""
from itertools import combinations
from fractions import Fraction as Q
from math import factorial
from collections import defaultdict
def need(x):
    if not x: raise ArithmeticError
def ex(*c):
    return tuple(c.count(i) for i in range(4))
def sharp():
    I=range(4)
    # Four times the profile
    p=defaultdict(int)
    for i in I:p[ex(i)]+=16
    for i,j in combinations(I,2):
        p[ex(i,j)]-=8
        p[ex(i,i,j)]+=1;p[ex(i,j,j)]+=1
    for t in combinations(I,3):p[ex(*t)]+=2
    for i in I:
        q=defaultdict(int)
        q[ex(i)]=16
        for j in I:
            if j==i:continue
            q[ex(i,j)]-=8
            q[ex(i,i,j)]+=1
            for k in I:
                if k!=i:q[ex(i,j,k)]+=1
        need(q=={m:v for m,v in p.items() if m[i]})
    d=[]
    for i in I:
        v=[0]*i+[1]*(3-i)
        f=[Q(sum(c for m,c in p.items() if m[3]==j and all(x or not y for x,y in zip(v,m))),4)
            for j in (1,2)]
        d.append(f)
    need(d==[[Q(1+i,2)**2,Q(3-i,4)]for i in I])
    for i in I:
        # At each doubling a=i+1, h=1 for exponent 1 and 0 for exponent 2.
        need(d[i][0]/(i+1)+d[i][1]==1)
    print("sharp sections",d,"ratio",8*sum(d[-1])/sum(d[0]))
def race():
    # M_a(1,r) and the first three steps. Integer r.
    for r in (2,3,4,5,6,8):
        a=Q(1)
        for j in range(3):
            m=(1+1/a)/(a+1)**r
            b=a/(1-(a+1)**(1-r))
            need(1/a-m==1/b)
            a=b
        if r==2:need(a==4)
        print("theta",r,"spatial price",float(8*a))
    # Base for the log derivative comparison
    need(Q(69,100)>Q(2,3))
    need(sum(2*Q(1,3)**k/k for k in [1,3])>Q(69,100))
def integral():
    import mpmath as mp
    mp.mp.dps=50
    worst=mp.mpf(0)
    # Integrate the branch-cut density by the log coordinate. Finite cutoffs
    # are used in this numerical spot check only.
    def M(a,h,k):
        def f(s):
            r=mp.exp(s)
            return r**(1-h)*(1/(a+r)+1/(1+r))*(a+1+r)**(-k)
        return mp.quad(f,[-512,-128,-32,-8,0,8,32,128,512])*mp.sin(mp.pi*h)/mp.pi
    for a in (1,2,3):
        for h in (mp.mpf('.25'),mp.mpf('.4'),mp.mpf('.8')):
            k=mp.mpf('.6')
            p=a**(-h)
            pair=abs(M(a,h,k)+M(a,k,h)-p-a**(-k))
            step=abs(p-M(a,h,2)-(a+1)**(-h)*(1+h/a+mp.mpf(1)/a**2)+mp.mpf(1)/a**2)
            worst=max(worst,pair,step)
    print("cut quadrature worst",mp.nstr(worst,6))
    need(worst<mp.mpf("1e-36"))
if __name__=="__main__":
    import sys
    sharp();race()
    if 'integral' in sys.argv:integral()
