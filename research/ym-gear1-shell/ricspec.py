"""Spectral comparison on Z^4. Integer tensor Bernstein certificates."""
from fractions import Fraction as F
from itertools import product
from math import comb,lcm
def need(b):
    if not b:raise ArithmeticError
class P(dict):
    def __init__(self,c):
        super().__init__(c if isinstance(c,dict)else {(0,0,0):F(c)})
    def __add__(self,b):
        t=P(self)
        for i,v in P(b).items():t[i]=t.get(i,0)+v
        return P({i:v for i,v in t.items() if v})
    def __neg__(self):return P({i:-v for i,v in self.items()})
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        t={}
        for (i,j,k),r in self.items():
            for (a,c,d),v in P(b).items():
                e=(i+a,j+c,k+d)
                t[e]=t.get(e,0)+r*v
        return P({i:v for i,v in t.items() if v})
    __radd__=__add__;__rmul__=__mul__
    def __pow__(self,n):
        t=P(1)
        for _ in range(n):t=t*self
        return t
def fibers(s,i):
    a=1
    for x in s[i+1:]:a*=x
    b=1
    for x in s[:i]:b*=x
    return [range(k*s[i]*a+r,(k+1)*s[i]*a,a)for k in range(b)for r in range(a)]
def bern(t):
    e=[min(row)for row in zip(*t)]
    s=[max(row)-y+1 for row,y in zip(zip(*t),e)]
    den=lcm(*(r.denominator for r in t.values()))
    z=[int(t.get(tuple(a),0)*den)for a in product(*(range(k,k+r)for k,r in zip(e,s)))]
    for i,n in enumerate(s):
        m=lcm(*(comb(n-1,j)for j in range(n)))
        A=[[comb(j,h)*m//comb(n-1,h)for h in range(j+1)]for j in range(n)]
        for ix in fibers(s,i):
            row=[z[h]for h in ix]
            for h,a in zip(ix,A):z[h]=sum(b*c for b,c in zip(a,row))
    return z,s
def halves(z,lines):
    a=[0]*len(z);b=a.copy()
    for ix in lines:
        row=[z[k]for k in ix]
        for i,j in zip(ix,reversed(ix)):
            a[i]=row[0]<<(len(row)-1)
            b[j]=row[-1]<<(len(row)-1)
            row=[x+y for x,y in zip(row,row[1:])]
    return a,b
def certify(p):
    z,s=bern(p)
    lines=[fibers(s,i)for i in range(3)]
    stack=[(z,0,0)];ct=0
    corner=[(i*s[1]+j)*s[2]+k for i,j,k in product(*((0,t-1)for t in s))]
    while stack:
        z,i,d=stack.pop();ct+=1
        if min(z)>=0:continue
        if min(z[j]for j in corner)<0 or d>70 or ct>100000:
            print('failure',s,ct,d,i,min(z),min(z[j]for j in corner));raise ArithmeticError
        for h in halves(z,lines[i]):stack.append((h,(i+1)%3,d+1))
    return ct
m=F('.3195');rho=m*m/4
eta=F('.998');fee=F('.01555');d=F('.14');b=F('.01320')
g0=eta-fee;g1=g0*m/2+4*m*d;g2=g0*b;gn=g0-g1-g2
coeff=[
(0,75,614512,-230758,38567,-2414,-212),
(75,135,419773,207032,-84134,13808,-1017),
(135,141,555437,5993,12574,-29708,14006),
(141,150,558286,-6174,-12197,951,-326),
(150,160,540563,-32229,-13766,-163,-41),
(160,168,494019,-48822,10088,-65805,39825),
(168,200)]
def main():
    # nonnegative root and fee
    need(0<b<1 and 2*(1-b)**2-1>0 and (2*(1-b)**2-1)**2<=1-m*m)
    need(F('.010126')**2/36*F(16,6)*F(24,11)*F('3.14160')**2*F("1.209104")**2<fee**2)
    need(gn>0 and g1>0 and g2>0)
    t,s,w=(P({e:1})for e in ((1,0,0),(0,1,0),(0,0,1)))
    cost=0;prev=0
    for l,r,*c in coeff:
        need(l==prev and r>l);prev=r
        q=F(l,100)+F(r-l,100)*t
        g=q*(2-q)
        h=4*q-F(2,3)*q**2+F(1,18)*q**3
        dh=4-F(4,3)*q+F(1,6)*q**2
        B=F(9,20)*(1+q)*q**2*(2-q)**3
        db=F(9,20)*((1+q)*q*(2-q)**2*(4-5*q)+q**2*(2-q)**3)
        if c:a=sum(F(v,100000)*t**i for i,v in enumerate(c))*(t if l==0 else 1)
        else:a=db+F('9.6')*g
        cost+=F(r-l,100)*sum(v/(i+1) for (i,j,k),v in a.items())
        mainpart=h*(a-db);corr=h*db+B*dh
        ct=certify(mainpart)+certify(mainpart+corr)
        def chk(v,y,z,u):
            G=mainpart+y*corr
            return certify((h**3*v**2*(1+rho*z**2)+(g*G+2*h*y*B)*u**2)*
                      (g0-g1*z-g2*z**2)-gn*h*G*v*u)
        if c:
            ct+=chk(s,w,s*w,P(1))
            ct+=chk(P(1),w*s,w,s)
        else:
            need(l==168)
            ct+=certify(-corr)+certify(4*h-F('9.6')*q)
            ct+=chk(4*(2-q)*s,w,4*(2-q)*s*w,P(1))
        print(l,r,ct,flush=True)
    need(prev==200)
    low=cost*gn**2*F(3,8)
    print(cost,low,float(low))
    need(low>F('1.09539')>F(12,11))
if __name__=='__main__':main()
