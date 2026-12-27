"""Exact rational checks of the four-dimensional null identities and flux.

The input is an arbitrary second jet of the double-null variables. The
test uses the Ricci residuals of a general metric, so it does not have to
generate constraint-compatible jets in order to detect a sign error.
"""
from fractions import Fraction as Q
from random import Random

D = range(4)
I = range(2)
V, U = 0, 1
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
    τ.d = (Q(3*scale), Q(1,scale), r(), r())
    det = h[0][0]*h[1][1]-h[0][1]*h[1][0]
    hi = mat(lambda i,j: ((-1)**(i+j))*h[1-i][1-j]/det)
    def grad(f):
        return [f[2+i] for i in I]
    def L(f):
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
        return [v[V],v[U]]+[v[i+2]-b[i]*v[V] for i in I]
    base = [[Jet(int(i==j)) for j in D] for i in D]
    g = mat(lambda i,j:-a*(base[i][V]*base[j][U]+base[j][V]*base[i][U])
            +dot(lc(base[i])[2:],mul(h,lc(base[j])[2:])), D)
    # Block inverse obtained by a separate triangular coframe computation.
    null = [Jet(1),Jet(0),*b]
    gi = mat(lambda i,j:-(null[i]*base[U][j]+base[U][i]*null[j])/a+
             (hi[i-2][j-2] if min(i,j)>=2 else Jet(0)),D)
    for i in D:
        for j in D:
            eq(sum(gi[i][l]*g[l][j] for l in D)-int(i==j),'inverse')
    _,Ric = conn_ricci(g,gi,D)
    C,curv = conn_ricci(h,hi,I,2)
    K = trace(curv)/2
    def cov(z):
        return mat(lambda i,j:z[j][i+2]-sum(C[l][i][j]*z[l] for l in I))
    def div(X):
        return sum(X[i][i+2]+sum(C[i][i][j]*X[j] for j in I) for i in I)

    χ = mat(lambda i,j:(L(h[i][j])+sum(h[l][j]*b[l][2+i]+h[i][l]*b[l][2+j] for l in I))/2)
    cχ = mat(lambda i,j:h[i][j][U]/2)
    θ,ct = trace(χ),trace(cχ)
    P = θ/a
    Bu = [b[i][U] for i in I]
    B = mul(h, Bu)
    η = [(a[i+2]-B[i])/(2*a) for i in I]
    ζ = [(a[i+2]+B[i])/(2*a) for i in I]
    dz = cov(ζ)
    dz0 = trace(dz)
    z2 = dot(ζ,up(ζ))
    rll = sum(null[i]*null[j]*Ric[i][j] for i in D for j in D)
    rl = [sum(null[j]*Ric[j][2+i] for j in D) for i in I]
    rm = mat(lambda i,j:Ric[i+2][j+2])
    rt = trace(rm)
    χ2 = pair(both(χ), χ)
    eq(a*L(P)+χ2+rll,'Raychaudhuri')
    eq(θ[U]+ct*θ-a*(dz0+z2-K+rt/2),'mixed trace')
    cc = prod(prod(χ,hi),cχ)
    for i in I:
        df = sum(hi[j][l]*(χ[l][i][2+j]-
                 sum(C[s][j][i]*χ[l][s]+C[s][j][l]*χ[s][i] for s in I))
                 for j in I for l in I)
        lz = L(ζ[i])+sum(ζ[j]*b[j][i+2] for j in I)
        eq(df-θ[i+2]-lz+θ*η[i]-rl[i], 'Codazzi')
        for j in I:
            eq(2*χ[i][j][U]-a*(dz[i][j]+dz[j][i]+2*ζ[i]*ζ[j]-K*h[i][j]+rm[i][j])
               -2*(cc[i][j]+cc[j][i])+θ*cχ[i][j]+ct*χ[i][j],'mixed tensor')

    w,k,ell = grad(τ),τ[U],L(τ)
    m = 2*k*ell/a-dot(w,up(w))
    R = mat(lambda i,j:w[i]*w[j]/k)
    λ = [w[i]/k for i in I]
    dw = cov(w)
    H = mat(lambda i,j:dw[i][j]-R[i][j][U])
    E = mat(lambda i,j:H[i][j]-k*χ[i][j]/a)
    T = both(mat(lambda i,j:χ[i][j]-θ*h[i][j]))
    trR = trace(R)
    curl = [λ[i]*trace(H)-mul(H,up(λ))[i] for i in I]
    for i in I:
        xyz = sum(hi[j][l]*(R[l][i][2+j]-
                  sum(C[s][j][i]*R[l][s]+C[s][j][l]*R[s][i] for s in I))
                  for j in I for l in I)
        eq(xyz-trR[2+i]-curl[i],'tilt curl')
    N = both(mat(lambda i,j:a*(ζ[i]*ζ[j]-z2*h[i][j]+(rm[i][j]-rt*h[i][j])/2)
                 -cc[i][j]-cc[j][i]+(3*θ*cχ[i][j]+ct*χ[i][j])/2))
    z = up(ζ)
    rZ = [x-trR*y for x,y in zip(mul(both(R),ζ),z)]
    Jv = k*P-dot(z,w)
    Ju = -pair(T,R)-ell*P
    Jx = [x+a*y+ell*j for x,y,j in zip(mul(T,w),rZ,z)]
    lhs = L(Jv)+θ*Jv+Ju[U]+ct*Ju+div(Jx)
    rhs = (pair(T,E)+dot(rl,up(w))-θ*dot([η[i]+ζ[i] for i in I],up(w))
           +2*dot(up(w),mul(χ,z))-pair(N,R)+a*dot(z,curl)+dot(grad(a),rZ)
           +a*m*K/(2*k)-ell*(z2+rt/2)+ell*P*a[U]/a-k*rll/a-P*dot(Bu,w))
    eq(lhs-rhs,'full divergence including the Ricci errors')
    return abs(lhs.v),abs(rll.v),abs(dot(z,w).v)


if __name__ == "__main__":
    for scale in [1,10**3,10**9]:
        out = [check(i,scale) for i in range(16)]
        assert all(max(row)>0 for row in zip(*out))
        print(f"16 exact jet checks, k=1/{scale}: passed")
