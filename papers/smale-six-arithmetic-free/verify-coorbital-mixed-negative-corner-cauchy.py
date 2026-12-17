#!/usr/bin/env python3
"""Exact Taylor/Cauchy certificate for every negative-corner sheet."""
from fractions import Fraction as Q
from math import comb
import sympy as s
from sympy.polys.rings import ring

N = 18
A = s.QQ.algebraic_field(s.sqrt(2), s.I)
R, I = map(A.from_sympy, [s.sqrt(2), s.I])
Z, O = A.zero, A.one
RL, RH = Q(14142135623730950, 10**16), Q(14142135623730951, 10**16)
assert RL*RL < 2 < RH*RH
assert A.ext.as_expr() == s.sqrt(2) + s.I


def pieces(t):
    q = list(reversed(t.to_list())) + [0]*4
    c0, c1, c2, c3 = q[:4]
    return (c0+c2,c1-c3), (c1+5*c3,2*c2)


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


d0,k0 = O-R,3+2*R
t0 = [-O-R,(O+R/2)*(O+I),(O+R/2)*(O-I)]
C,h,v,u = ring("h,v,u",A)
toC = C.ground_new
f = F(toC(d0)+h,toC(k0)+v)
p = [P(toC(d0)+h,toC(k0)+v,toC(t)+u) for t in t0]
assert f.get((0,0,0),Z)==Z and all(q.get((0,0,0),Z)==Z for q in p)


def rouche(q, axis, radii):
    key = tuple(int(j==axis) for j in range(3))
    lo,_ = bounds(q[key])
    error = sum(bounds(c)[1]*radii[0]**i*radii[1]**j*radii[2]**k
                for (i,j,k),c in q.items() if (i,j,k)!=key)
    return lo*radii[axis]>error


rad = Q(1,4000)
k_rad = next(r for r in [Q(1,100),Q(1,50),Q(1,20),Q(1,10),Q(1,5),Q(1,4)]
             if rouche(f,1,[rad,r,Q(0)]))
t_rad = [next(r for r in [Q(1,100),Q(1,50),Q(1,20),Q(1,10),Q(1,5),Q(1,4),Q(1,2)]
              if rouche(q,2,[rad,k_rad,r])) for q in p]
for a in range(3):
    for b in range(a):
        assert bounds(t0[a]-t0[b])[0]>t_rad[a]+t_rad[b]

# Count all other sheets in the claimed parameter square, without a
# floating seed or a dependence on the continuation verifier.
small_h = Q(2,100000)
other_k = [s.Rational(10789,10000),s.Rational(26496,10000)]
other_t = [[(7786,0),(-6840,0),(9054,0)],
           [(11825,8557),(-13649,0),(11825,-8557)]]
assert all(bounds(k0-A.convert(k))[0]>k_rad+Q(1,100) for k in other_k)
assert other_k[1]-other_k[0]>Q(1,50)
for ka, row in zip(other_k,other_t):
    k= A.convert(ka)
    f_regular = F(toC(d0)+h,toC(k)+v)
    kr=next(z for z in [Q(1,10000),Q(1,2000),Q(1,1000),Q(1,200),Q(1,100)]
            if rouche(f_regular,1,[small_h,z,Q(0)]))
    centres=[A.convert(s.Rational(x,10000))+I*A.convert(s.Rational(y,10000))
             for x,y in row]
    disks=[]
    for t in centres:
        q_regular=P(toC(d0)+h,toC(k)+v,toC(t)+u)
        r=next(rr for rr in [Q(1,200),Q(1,100),Q(1,50),Q(1,25),
                               Q(2,25),Q(1,10)]
                   if rouche(q_regular,2,[small_h,kr,rr]))
        x,y=map(encl,pieces(t))
        assert max(0,x[0],-x[1])-max(-y[0],y[1])>2*r
        for c,cr in disks:
            assert bounds(t-c)[0]>r+cr
        disks.append((t,r))
assert abs(Q(11,1000000))**2*2 < small_h**2

# In the holomorphic complexification the conjugate t variables are
# independent roots at the conjugate parameter. Their moduli obey
# identical bounds on the bidisk.
W = [1/(bounds(t)[0]-r)**2 for t,r in zip(t0,t_rad)]
assert all(bounds(t)[0]>r for t,r in zip(t0,t_rad))
Bmax = [W[(i+1)%3]*W[(i+2)%3] for i in range(3)]
Umax = [b*(bounds(t)[1]+r) for b,t,r in zip(Bmax,t0,t_rad)]
edges = [(0,1,1),(0,2,-1),(1,2,1)]
Den = [bounds(t0[b]**2-t0[a]**2)[0]
       - sum(t_rad[i]*(2*bounds(t0[i])[1]+t_rad[i]) for i in (a,b))
       for a,b,_ in edges]
assert min(Den)>0
Emax = sum(Umax[a]*Umax[b]/den for (a,b,_),den in zip(edges,Den))
Gmax = max((Umax[(i+1)%3]+Umax[(i+2)%3])**2+Umax[i]**2 for i in range(3))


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
        return J({p:conj(a) for p,a in self.a.items()})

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


D=J({(0,0):d0,(1,0):O})
K=lift(lambda k:F(D,k),k0,f[0,1,0])
Ts=[lift(lambda t:P(D,K,t),a,q[0,0,1]) for a,q in zip(t0,p)]
assert not F(D,K).a and all(not P(D,K,t).a for t in Ts)
Ts=[J({(n-j,j):t.coef(n,0)*comb(n,j)*I**j
        for n in range(N+1) for j in range(n+1)}) for t in Ts]
w=[t**-2 for t in Ts]
B=[(w[(i+1)%3]*w[(i+2)%3].cc()).im() for i in range(3)]
U=[b*t for b,t in zip(B,Ts)]
E=sum(sg*U[a]*U[b]/(Ts[b]**2-Ts[a]**2) for a,b,sg in edges).re()
Gs=[(U[(i+1)%3]+sg*U[(i+2)%3]).n2()-U[i].n2() for i in range(3) for sg in [1,-1]]

# Cauchy bidisk in x,y: |x+iy| and |x-iy| <= rad.
rho=rad/2
extent=Q(11,1000000)
q=extent/rho
L,U,Y=map(Q,[-.414224,-.414203,.00001])
assert (1-L-extent)**2 < 2 < (1-U+extent)**2
assert Y < extent


def jet_bound(J0,a,b,M):
    # Per total degree n, the tail derivative coefficient is at most
    # (n+1)n^m times the coefficient bound, for m=a+b.
    m=a+b
    c = J0.coef(a,b)
    assert c==conj(c)
    factor=2 if m==2 and (a==2 or b==2) else 1
    lo,hi=encl(pieces(c*factor)[0])
    error=Q(0)
    for (i,j),z in J0.a.items():
        if i>=a and j>=b and i+j>m:
            error+=bounds(z)[1]*extent**(i+j-m)*(
                (i if a else 1)*(i-1 if a==2 else 1)*
                (j if b else 1)*(j-1 if b==2 else 1))
    n=N+1
    ratio=q*Q(n+2,n+1)*Q(n+1,n)**m
    assert ratio<1
    error+=M*(n+1)*n**m*extent**(n-m)/rho**n/(1-ratio)
    return lo-error,hi+error


assert E.coef(0,1)==Z and E.coef(0,2)==Z
assert E.coef(1,1)==-1170+828*R
assert all(c==Z for (i,j),c in E.a.items() if j==0)
assert all(g.coef(0,0)==Z for g in Gs[2:])
assert all(not (a<=0<=b) for a,b in (jet_bound(g,0,0,Gmax) for g in Gs[:2]))
for g in Gs[2:]:
    gx,gy=jet_bound(g,1,0,Gmax),jet_bound(g,0,1,Gmax)
    assert max(map(abs,gx))<Q(3,5)
    assert max(gy[0],-gy[1])>Q(9,10)
xy,yy=jet_bound(E,1,1,Emax),jet_bound(E,0,2,Emax)
assert xy[0]>Q(3,4) and max(map(abs,yy))<Q(1,4)
print("Rouché radii:",k_rad,*t_rad)
print("Cauchy bounds (rounded for display):",float(Emax),float(Gmax))
print("Certified negative-corner distinguished sheet at radius",extent)
