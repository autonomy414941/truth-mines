#!/usr/bin/env python3
"""Exact Taylor/Cauchy certificate for the reciprocal degree-drop collar."""
from fractions import Fraction as Q
import sympy as s
from sympy.polys.rings import ring

N = 16
A = s.QQ.algebraic_field(s.sqrt(3), s.I)
R, I = map(A.from_sympy, [s.sqrt(3), s.I])
Z, O = A.zero, A.one
RL, RH = Q(17320508075688772,10**16), Q(17320508075688773,10**16)
assert RL*RL < 3 < RH*RH
assert A.ext.as_expr() == s.sqrt(3) + s.I


def pieces(t):
    q = list(reversed(t.to_list())) + [0]*4
    c0, c1, c2, c3 = q[:4]
    return (c0+2*c2,c1), (c1+8*c3,2*c2)


def conj(t):
    (a,b),(c,d) = pieces(t)
    return A.convert(a)+A.convert(b)*R-I*(A.convert(c)+A.convert(d)*R)


def encl(q):
    a, b = (Q(int(v.numerator),int(v.denominator)) for v in q)
    u, v = a+b*RL, a+b*RH
    return min(u,v), max(u,v)


def bounds(t):
    xy = [encl(q) for q in pieces(t)]
    ax = [max(-a,b) for a,b in xy]
    al = [max(0,a,-b) for a,b in xy]
    return max(al), sum(ax)


def F(d,k):
    return (-2*k*d**4+(1+14*k-23*k*k)*d**3+
            (-7-13*k+71*k*k-63*k**3)*d*d+
            (12-35*k+42*k*k-27*k**3)*d-2*k)


def P(d,k,t):
    return t**3-t*t+d*k*t-d*k*k


d0=A.convert(s.Rational(-3,7))
C,h,v,u=ring("h,v,u",A)
tc=C.ground_new

def Rev(d,e):
    return ((d**3-7*d*d+12*d)*e**3+
            (-2*d**4+14*d**3-13*d*d-35*d-2)*e*e+
            (-23*d**3+71*d*d+42*d)*e-9*d*(7*d+3))

def rouche(q, axis, radii):
    key = tuple(int(j==axis) for j in range(3))
    lo,_ = bounds(q[key])
    error = sum(bounds(c)[1]*radii[0]**i*radii[1]**j*radii[2]**k
                for (i,j,k),c in q.items() if (i,j,k)!=key)
    return lo*radii[axis]>error



big=Q(4,25)
d_rad=Q(3,1000)
zr=Q(3,20)
e_rad=big**3/Q(3,7)
H=Rev(tc(d0)+h,v)
assert H.get((0,0,0),Z)==Z
assert rouche(H,0,[d_rad,e_rad,Q(0)])
zeta=(-O+I*R)/2
d_err=d_rad/Q(3,7)
assert (big**2/Q(3,7)*(1+zr)**2+(1+d_err)*big*(1+zr)+d_err
        < zr*(RL-zr)**2)
assert RL>2*zr
assert zr<1
den=RL-2*zr*(2+zr)
assert den>0
Mmax=3*(1+zr)**2/((1-zr)**8*den)

r=Q(1,20)
small_e=r**3/Q(3,7)
small_d=Q(1,40000)
assert rouche(H,1,[small_d,small_e,Q(0)])
assert d_rad>small_d
# Binary64 coordinates used by --outer-seams. The earlier rectangles
# already overlap the outer boundaries; this checks its sole inset.
L,Rend,Y=map(Q,[-.42858843,-.42855443,.000017])
dc=Q(-3,7)
assert max((L-dc)**2,(Rend-dc)**2)+Y*Y < small_d**2
# Two finite k roots and positivity of their reconstruction.
rows=[
    (10731538,[(7852220,0),(-6926758,0),(9074539,0)]),
    (19257880,[(10456006,6027450),(-10912010,0),(10456006,-6027450)])
]
ks=[]
for ka,row in rows:
    k=A.convert(s.Rational(ka,10**7))
    q=F(tc(d0)+h,tc(k)+v)
    kr=next(v0 for v0 in [Q(1,10000),Q(1,1000),Q(1,100),Q(1,20)]
            if rouche(q,1,[small_d,v0,Q(0)]))
    assert (bounds(k)[1]+kr)*small_e<1
    for kk,kkr in ks:
        assert bounds(k-kk)[0]>kr+kkr
    ks.append((k,kr))
    ts=[]
    for a,b in row:
        t=A.convert(s.Rational(a,10**7))+I*A.convert(s.Rational(b,10**7))
        q=P(tc(d0)+h,tc(k)+v,tc(t)+u)
        tr=next(v0 for v0 in [Q(1,1000),Q(1,200),Q(1,100),Q(1,50),
                               Q(1,20),Q(1,10)]
                if rouche(q,2,[small_d,kr,v0]))
        x,y=map(encl,pieces(t))
        assert max(0,x[0],-x[1])-max(-y[0],y[1])>2*tr
        for tprev,rprev in ts:
            assert bounds(t-tprev)[0]>tr+rprev
        ts.append((t,tr))
class J:
    def __init__(self,a=0):
        self.a = a if isinstance(a,dict) else {(0,0): A.convert(a)}
        self.a = {k:v for k,v in self.a.items() if v!=Z}

    def __add__(self,b):
        b=b if isinstance(b,J) else J(b)
        return J({p:self.a.get(p,Z)+b.a.get(p,Z) for p in self.a.keys()|b.a.keys()})
    __radd__=__add__

    def __neg__(self):
        return J({p:-a for p,a in self.a.items()})

    def __sub__(self,b):
        return self+(-b if isinstance(b,J) else -J(b))

    def __rsub__(self,b):
        return -self+b

    def __mul__(self,b):
        b=b if isinstance(b,J) else J(b)
        r={}
        for (i,j),a in self.a.items():
            for (k,l),c in b.a.items():
                if i+j+k+l<=N:
                    r[i+k,j+l]=r.get((i+k,j+l),Z)+a*c
        return J(r)
    __rmul__=__mul__

    def __pow__(self,n):
        if n<0:
            return self.inv()**(-n)
        a=J(1)
        for _ in range(n):
            a=a*self
        return a

    def inv(self):
        t=O/self.a[0,0]
        if len(self.a)==1:
            return J(t)
        b={(0,0):t}
        terms=[(i,j,v*t) for (i,j),v in self.a.items() if i+j]
        for n in range(1,N+1):
            for p in range(n+1):
                q=n-p
                rr=Z
                for i,j,v in terms:
                    if i<=p and j<=q and (p-i,q-j) in b:
                        rr=rr-v*b[p-i,q-j]
                if rr!=Z:
                    b[p,q]=rr
        return J(b)

    def __truediv__(self,b):
        return self*(b if isinstance(b,J) else J(b)).inv()

    def cc(self):
        return J({(j,i):conj(a) for (i,j),a in self.a.items()})

    def re(self):
        return (self+self.cc())/2

    def im(self):
        return (self-self.cc())/J(2*I)

    def coef(self,i,j):
        return self.a.get((i,j),Z)

    def n2(self):
        return self*self.cc()


def lift(f,x,derivative):
    coeff={(0,0):x}
    for n in range(1,N+1):
        coeff[n,0]=-f(J(coeff)).coef(n,0)/derivative
    return J(coeff)



Upar=J({(1,0):O})
e=Upar**3*J(O/d0)
D=lift(lambda d:Rev(d,e),d0,H[1,0,0])
assert not Rev(D,e).a
def tq(z):
    q=D*J(O/d0)
    return z**3-Upar**2*z*z*J(O/d0)+q*Upar*z-q
T=[lift(tq,z,3*z*z) for z in [O,zeta,zeta*zeta]]
assert all(not tq(t).a for t in T)
w=[t**-2 for t in T]
B=[(w[(i+1)%3]*w[(i+2)%3].cc()).im() for i in range(3)]
S=[b*t for b,t in zip(B,T)]
E=sum(sg*S[a]*S[b]/(T[b]**2-T[a]**2)
      for a,b,sg in [(0,1,1),(0,2,-1),(1,2,1)]).re()

assert all(i!=j and (i-j)%3==0 and c==-E.coef(j,i)
           for (i,j),c in E.a.items())
lead=E.coef(3,0)
assert lead!=Z
lead_min=bounds(lead)[0]
variation=sum(bounds(c)[1]*((i-j)//3)*r**(i+j-3)
              for (i,j),c in E.a.items() if i>j and i+j>3)
n=N+1
q=r/big
tail=Mmax*Q((n+1)*n,3)*r**(n-3)/big**n
ratio=q*Q(n+2,n+1)*Q(n+1,n)
assert ratio<1
assert lead_min>variation+tail/(1-ratio)
print("Reciprocal circle count and real-energy factor verified")
print("Certified radius in d:",small_d)
print("Leading lower, variation upper (rounded for display):",
      float(lead_min),float(variation+tail/(1-ratio)))
