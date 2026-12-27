"""Exact checks of the angular, transport, and time-level identities.

Uses arbitrary rational metric jets in the Opus (shift in du) convention
and a timelike time jet. No field equation or extension is imposed.
The small jet arithmetic is adapted from Research/Radiation/jet_check.py.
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


def check(seed, scale=1):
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
    τ = jet()
    # Force -g^{-1}(dt,dt)=1 with an arbitrary angular tilt and boost.
    tx = [r()*rand.choice([Q(1),Q(1,scale),Q(scale)]) for _ in I]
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
    k0 = (1+dot(tx,mul([[x.v for x in row] for row in hi],tx)))/(2*scale)
    τ.d = (k0-dot([x.v for x in b],tx),a.v*scale,*tx)
    k = N(τ)
    ell = τ[V]/a
    R = 1/ell
    Z = [x*R for x in grad(τ)]
    z = up(Z)
    z2 = dot(Z,z)
    m = -sum(gi[i][j]*τ[i]*τ[j] for i in D for j in D)
    eq(m-1,'timelike')
    eq((m*R*R+z2)/2-k*R,'mass shell')
    K = mat(lambda i,j:(N(h[i][j])+sum(h[l][j]*b[l][2+i]+h[i][l]*b[l][2+j] for l in I))/2)
    H = mat(lambda i,j:h[i][j][V]/(2*a))
    θ,ct = trace(H),trace(K)
    B = mul(h,[x[V] for x in b])
    ζ = [(B[i]-a[i+2])/(2*a) for i in I]
    Hess = mat(lambda i,j:τ[j][i]-sum(τ[p]*A[p][i][j] for p in D),D)
    E = [[base[2+i][j]-Z[i]*base[V][j]/a for j in D] for i in I]
    def bil(u,v):
        return sum(u[i]*v[j]*Hess[i][j] for i in D for j in D)
    def tang(f,i):
        return f[i+2]-Z[i]*f[V]/a
    RL = [R*x/a for x in base[V]]
    Hz = mul(H,z)
    eq(θ[V]/a+pair(H,both(H))+Ric[V][V]/(a*a),'Raychaudhuri')
    eq(R[V]+R*R*Hess[V][V]/a,'reciprocal along ray')
    eq(z2[V]-2*dot(z,[a*ζ[i]+a[i+2]+R*bil(base[V],E[i]) for i in I]),'moving-norm cancellation')
    for i in I:
        eq(Z[i][V]-a*Hz[i]-a*ζ[i]-a[i+2]-R*bil(base[V],E[i]),'projective transport')
        eq(R[2+i]+R*(Hz[i]+ζ[i])+R*R*Hess[2+i][V]/a,'angular reciprocal')
        # w-9a2d's cross-check. The second Hessian term only costs
        # G|Z|, with no extra R. Test the split at extreme boosts too.
        eq(R[2+i]+R*(Hz[i]+ζ[i])+R*bil(E[i],RL)+Z[i]*bil(RL,RL),
           'split angular reciprocal')
        for j in I:
            P = sum(C[l][i][j]*Z[l] for l in I)+K[i][j]+k*R*H[i][j]
            Q1 = P - Z[j]*(Hz[i]+ζ[i])
            eq(Z[j][i+2]-Q1-R*bil(base[2+i],E[j]),'angular derivative')
            eq(tang(Z[j],i)-Q1+Z[i]*(Hz[j]+ζ[j]+a[2+j]/a)-R*bil(E[i],E[j]),'level derivative')
    dl = [det[2+i]/(2*det) for i in I]
    flux = sum(tang(z[i],i) for i in I)
    error = R*trace(mat(lambda i,j:bil(E[i],E[j])))
    eq(flux-ct-k*R*θ+dot(z,[dl[i]+B[i]/a for i in I])-error,'level divergence')
    eq(flux+dot(z,dl)-θ*z2-ct-(m*R*R-z2)*θ/2+dot(z,[B[i]/a for i in I])-error,'density variant')
    # Mixed vacuum calculation. Check identities with their full
    # off-shell Ricci residuals, including the incoming angular shift.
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
    w = grad(τ)
    lam = [x/k for x in w]
    dk = grad(k)
    P = mat(lambda i,j:w[i]*lam[j])
    dw = covector_derivative(w)
    nP = dn_tensor(P)
    Bl = mat(lambda i,j:dw[i][j]-nP[i][j])
    Fi = [[base[i+2][j]-lam[i]*null[j] for j in D] for i in I]
    Kw = mul(K,up(w))
    Bλ = mul(Bl,up(lam))
    for i in I:
        eq(div_tensor(P,i)-trace(P)[2+i]-lam[i]*trace(Bl)+Bλ[i],'angular curl')
        for j in I:
            eq(nP[i][j]-lam[i]*dk[j]-lam[j]*dk[i]+lam[i]*lam[j]*N(k),'rank one Lie')
            eq(Bl[i][j]-k*H[i][j]-bil(Fi[i],Fi[j])-ell*K[i][j]
               +lam[i]*(Kw[j]+ξ[j]*k)+lam[j]*(Kw[i]+ξ[i]*k)
               -lam[i]*lam[j]*k*N(a)/a,'second screen')
    # Fixed-time density divergence after subtracting transported area.
    div_s = flux + dot(z,dl) - θ*z2
    area_s = ct - θ*k*R - dot(z,B)/a
    eq(div_s-area_s-m*R*R*θ-error,"density transport cancellation")
    return tuple(abs(f.v) for f in (flux,error,ct,k*R*θ,dot(z,Hz),Ric[V][V],Z[0]*bil(RL,RL)))


if __name__ == '__main__':
    for scale in [Q(1), Q(10**3), Q(10**12), Q(1,10**12)]:
        rows = [check(i,scale) for i in range(24)]
        assert all(max(vals)>0 for vals in zip(*rows))
        print(f'24 rational jets with L(t)={scale}: all identities passed')
