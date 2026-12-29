"""Checks of the characteristic identities and weights in thin.tex.

Uses the small-jet arithmetic of Research/Incoming/check_boost.py.
No field equation assumed in the exact rational checks.
"""
from fractions import Fraction as Q
from random import Random

D = range(4)
I = range(2)
U, V = 0, 1
O = (Q(0),)*4
OO = (O,)*4


class Jet:
    __slots__ = ("v", "d", "dd")

    def __init__(self, v, d=O, dd=OO):
        self.v, self.d, self.dd = Q(v), d, dd

    def __add__(self, f):
        if not isinstance(f, Jet):
            return Jet(self.v+f, self.d, self.dd)
        return Jet(self.v+f.v,
                   tuple(self.d[i]+f.d[i] for i in D),
                   tuple(tuple(self.dd[i][j]+f.dd[i][j] for i in D) for j in D))

    def __neg__(self):
        return self*(-1)

    __radd__ = __add__

    def __sub__(self, f):
        return self + (-f)

    def __rsub__(self, f):
        return (-self) + f

    def __mul__(self, f):
        if not isinstance(f, Jet):
            return Jet(self.v*f, tuple(x*f for x in self.d),
                       tuple(tuple(x*f for x in row) for row in self.dd))
        return Jet(self.v*f.v, tuple(self.d[i]*f.v+self.v*f.d[i] for i in D),
                   tuple(tuple(self.dd[i][j]*f.v+self.v*f.dd[i][j]
                               + self.d[i]*f.d[j]+self.d[j]*f.d[i] for j in D)
                         for i in D))

    __rmul__ = __mul__

    def __truediv__(self, f):
        if isinstance(f, Jet):
            return self*f.inverse()
        return self*(Q(1)/f)

    def __rtruediv__(self, f):
        return self.inverse()*f

    def inverse(self):
        t = 1/self.v
        return Jet(t, tuple(-t*t*x for x in self.d),
                   tuple(tuple(2*t**3*self.d[i]*self.d[j]-t*t*self.dd[i][j]
                               for j in D) for i in D))

    def __getitem__(self, i):
        # Differentiated jets are used only through their first jet.
        return Jet(self.d[i], self.dd[i])


def eq(x, label):
    assert x.v == 0, (label, x.v)


def mat(f, span=I):
    return [[f(i, j) for j in span] for i in span]


def conn_ricci(g, h, span, off=0):
    # Direct coordinate Levi-Civita formula in dimension two or four.
    n = len(span)
    c = [mat(lambda i,j:
             sum(h[k][l]*(g[j][l][off+i]+g[i][l][off+j]-g[i][j][off+l])
                 for l in span)/2, span)
         for k in span]
    def ric(i, j):
        return sum(c[k][i][j][k+off] - c[k][i][k][j+off]
                   + sum(c[k][k][l]*c[l][i][j]-c[k][j][l]*c[l][i][k]
                         for l in span) for k in range(n))
    return c, mat(ric,span)


def check(seed):
    rand = Random(seed)
    def r():
        return Q(rand.randint(-5,5),rand.randint(1,4))
    def jet(v=None):
        a = [[r() for _ in D] for _ in D]
        return Jet(r() if v is None else v, tuple(r() for _ in D),
                   tuple(tuple(a[min(i,j)][max(i,j)] for j in D) for i in D))
    a = jet(abs(r())+1)
    b = [jet(),jet()]
    w0 = jet(r())
    h = [[jet(2+w0.v**2), w0],[w0,jet(1+abs(r()))]]
    det = h[0][0]*h[1][1]-h[0][1]*h[1][0]
    hi = mat(lambda i,j: ((-1)**(i+j))*h[1-i][1-j]/det)
    def grad(f):
        return [f[2+i] for i in I]
    def N(f):
        return f[0]+sum(b[i]*f[i+2] for i in I)
    def dot(x, y):
        return sum(x[i]*y[i] for i in I)
    def mul(B, x):
        return [dot(row,x) for row in B]
    def up(x):
        return mul(hi,x)
    def prod(B,C):
        return mat(lambda i,j: sum(B[i][l]*C[l][j] for l in I))
    def both(B):
        return prod(prod(hi,B),hi)
    def pair(A,B):
        return sum(dot(x,y) for x,y in zip(A,B))
    def trace(A):
        return pair(hi,A)
    def lc(v):
        return [v[U],v[V]]+[v[i+2]-b[i]*v[U] for i in I]
    base = [[Jet(int(i==j)) for j in D] for i in D]
    g = mat(lambda i,j:-a*(base[i][V]*base[j][U]+base[j][V]*base[i][U])
            +dot(lc(base[i])[2:],mul(h,lc(base[j])[2:])), D)
    # Block inverse obtained by a separate triangular coframe computation.
    null = [Jet(1),Jet(0),*b]
    gi = mat(lambda i,j:-(null[i]*base[V][j]+base[V][i]*null[j])/a+
             (hi[i-2][j-2] if min(i,j)>=2 else Jet(0)),D)
    for i in D:
        for j in D:
            eq(sum(gi[i][l]*g[l][j] for l in D)-int(i==j),'inverse')
    A,Ric = conn_ricci(g,gi,D)
    C,_ = conn_ricci(h,hi,I,2)
    K = mat(lambda i,j:(N(h[i][j])+sum(h[l][j]*b[l][2+i]+h[i][l]*b[l][2+j] for l in I))/2)
    H = mat(lambda i,j:h[i][j][V]/(2*a))
    θ,ct = trace(H),trace(K)
    B = mul(h,[x[V] for x in b])
    ζ = [(B[i]-a[i+2])/(2*a) for i in I]
    χ = mat(lambda i,j:a*H[i][j])
    Θ = trace(χ)
    ξ = [-x for x in ζ]
    η = [a[i+2]/a-ξ[i] for i in I]
    def covector_derivative(w):
        return mat(lambda i,j:w[j][i+2]-sum(C[l][i][j]*w[l] for l in I))
    def dn_tensor(P):
        return mat(lambda i,j:N(P[i][j])+sum(
            P[l][j]*b[l][2+i]+P[i][l]*b[l][2+j] for l in I))
    def div_tensor(f,i):
        return sum(hi[p][q]*(f[q][i][p+2]-sum(
            C[h1][p][q]*f[h1][i]+C[h1][p][i]*f[q][h1] for h1 in I))
            for p in I for q in I)
    ang = mat(lambda i,j:Ric[i+2][j+2])
    _,Rc2 = conn_ricci(h,hi,I,2)
    curvature = trace(Rc2)/2
    dξ = covector_derivative(ξ)
    divξ = trace(dξ)
    χK = prod(prod(χ,hi),K)
    Lχ = dn_tensor(χ)
    eq(N(Θ)+ct*Θ-a*(divξ+dot(ξ,up(ξ))-curvature+trace(ang)/2),'mixed trace')
    for i in I:
        eq(div_tensor(χ,i)-Θ[i+2]-ξ[i][V]+Θ*η[i]-Ric[V][2+i],'Codazzi in du gauge')
        for j in I:
            rhs = a*(dξ[i][j]+dξ[j][i]+2*ξ[i]*ξ[j]-curvature*h[i][j]+ang[i][j])
            eq(2*Lχ[i][j]-rhs-2*(χK[i][j]+χK[j][i])+Θ*K[i][j]+ct*χ[i][j],
               'mixed tensor with shift')

    dη = covector_derivative(η)
    l0, l1 = N(a)/a, a[V]/a
    R00 = sum(Ric[i][j]*null[i]*null[j] for i in D for j in D)
    R01 = sum(Ric[i][V]*null[i] for i in D)
    eq(N(ct)-l0*ct+pair(K,both(K))+R00,'long Raychaudhuri')
    eq(Θ[V]-l1*Θ+pair(χ,both(χ))+Ric[V][V],'short Raychaudhuri')
    for i in I:
        R0i = sum(Ric[j][i+2]*null[j] for j in D)
        Lieη = N(η[i])+sum(η[j]*b[j][i+2] for j in I)
        eq(div_tensor(K,i)-ct[i+2]-Lieη+ct*ξ[i]-R0i,'long torsion')
        for j in I:
            rhs = a*(dη[i][j]+dη[j][i]+2*η[i]*η[j]-curvature*h[i][j]+ang[i][j])
            eq(2*K[i][j][V]-rhs-2*(χK[i][j]+χK[j][i])+Θ*K[i][j]+ct*χ[i][j],
               'second mixed shape equation')
    for left,one in [(l0[V], ξ), (N(l1), η)]:
        rhs = (a*curvature-pair(K,both(χ))+ct*Θ
               + a*(2*dot(ξ,up(η))-dot(one,up(one))))
        eq(left-rhs+R01+a*trace(ang)/2,'mixed lapse')
    return abs(R01.v)

if __name__ == '__main__':
    assert all(check(i)>0 for i in range(30))
    print("30 rational ADM jets, two shapes, two torsions, both lapse equations")


def hierarchy():
    # Source -> tested equation after removing terms with a small width.
    # "Universal" may only cost |shape_0| or a fixed numerical constant.
    exponents = dict(Y0=0,Z0=0,Y1=2,Z1=2,T0=-3,T1=3,P0=-1,P1=0,D=1)
    # R1 recovered by Codazzi and T1. V0,V1 recovered from Z0,Z1.
    sources = dict(Y0="Y1 T1",Y1="Y1 T1",Z0="Z0 Z1",Z1="",
                   T0="Y0 T0 P0 P1 D",T1="",P0="Y0 P1",P1="Y1",D="Y1")
    allowed = {"Y1", "Z0", "T0"}
    count = 0
    for target, seq in sources.items():
        for src in seq.split():
            count += 1
            loss = exponents[target]-exponents[src]
            if src==target and src in allowed:
                assert loss == 0
            else:
                assert loss <= -1, (target,src,loss)
    print(count,"unsuppressed source placements before the hierarchy, all weighted signs passed")


def propagator():
    import sympy as s
    g = s.Matrix([[3, 1], [1, 2]])
    inv = g.inv()
    a,b,c,x,y,z = s.symbols('a b c x y z')
    K, X = s.Matrix([[a,b],[b,c]]), s.Matrix([[x,y],[y,z]])
    t = (inv*X).trace()
    theta = (inv*K).trace()
    dX = K*inv*X + X*inv*K - (theta*X+t*K)/2
    dM = inv*dX-2*inv*K*inv*X
    assert s.expand(dM.trace()+theta*t)==0
    norm = (inv*X*inv*X).trace()
    dnorm = 2*(inv*X*dM).trace()
    assert s.expand(dnorm+theta*norm+t*(inv*K*inv*X).trace())==0
    print("general trace and norm variation, including noncommuting shapes")


def pulses():
    # Polarized exact two-wave system with homogeneous screen in vacuum.
    # Area = F(u)+G(z). P_uz = -(F' P_z + G' P_u)/(2(F+G)).
    # On the two fronts choose affine lapse up to exp(-Lu),
    # P(u,0)=a*u and P(0,z)=b*z. r=sqrt(area) satisfies
    # r'' + L r' + a^2 r=0 on the long side, r'' + b^2 r=0 on the short.
    # Solve the two Volterra equations for the derivatives by iteration.
    import numpy as np
    from scipy.integrate import cumulative_simpson
    n=200
    u=np.linspace(0,1,n+1)[:,None]
    z=u.T
    def integrate(Y,i):
        return cumulative_simpson(Y,dx=1/n,axis=i,initial=0)
    for L in (5.,20.,80.):
        a=1.
        d=(L*L-4*a*a)**.5
        l,r=(-L-d)/2, (-L+d)/2
        radius=(r*np.exp(l*u)-l*np.exp(r*u))/(r-l)
        dr=l*r*(np.exp(l*u)-np.exp(r*u))/(r-l)
        F=radius**2
        Fu=2*radius*dr
        def solution(b):
            G=np.cos(b*z)**2-1.
            Gz=-b*np.sin(2*b*z)
            C=0*F+0*G
            for _ in range(17):
                Pz=b+integrate(C,0)
                Pu=a+integrate(C,1)
                new=-(Fu*Pz+Gz*Pu)/(2*(F+G))
                err=np.max(np.abs(C-new))
                C=new
            assert err<2.e-14,err
            return Pz
        errors=[]
        for w in (0.05,0.025,0.0125,0.00625):
            delta=w**3
            value=(solution(w+delta)-solution(w))/delta
            error=np.max(np.abs(value-1/radius))
            assert error<5*w
            errors.append(error)
        assert all(1.83<errors[i]/errors[i+1]<2.22 for i in range(3))
        print("polarized pulse, L=",L,"max relative response errors",
              " ".join("%.5g"%v for v in errors))


if __name__=="__main__":
    hierarchy()
    propagator()
    pulses()
