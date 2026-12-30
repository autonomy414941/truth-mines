"""Trace the incoming time cut in a noncommuting basis for entropy.tex."""
from check_thin import Jet, D, U, V, I, mat, conn_ricci, Q, Random, eq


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

    raw = jet()
    W = [jet(), jet()]
    k0 = 1+abs(r())
    h0 = (1+dot(W,up(W)).v)/(2*k0)
    t = Jet(0,(h0-dot(W,b).v,a.v*k0,W[0].v,W[1].v),raw.dd)
    k, hn = t[V]/a, N(t)
    W = grad(t)
    μ = 2*hn*k-dot(W,up(W))
    eq(μ-1,"timelike gradient")
    R = 1/k
    Z = [w/k for w in W]
    X = [-sum(gi[i][j]*t[j] for j in D) for i in D]
    F = [[base[i+2][a1]-Z[i]*base[V][a1]/a for a1 in D] for i in I]
    T = mat(lambda i,j:t[i][j]-sum(A[l][i][j]*t[l] for l in D),D)
    def apply(X,f):
        return sum(X[i]*f[i] for i in D)
    def bil(x,y):
        return sum(x[i]*T[i][j]*y[j] for i in D for j in D)
    P, q = [w/hn for w in W], k/hn
    P2 = dot(P, up(P))
    E = [[base[2+i][j]-P[i]*null[j] for j in D] for i in I]

    def ip(x,y):
        return sum(g[i][j]*x[i]*y[j] for i in D for j in D)

    def conn(x,y):
        return [apply(x,y[l])+sum(x[i]*y[j]*A[l][i][j] for i in D for j in D)
                for l in D]

    derivative = mat(lambda i,j:Jet(0))
    for i in I:
        eq(apply(E[i],t),"time tangent")
        for j in I:
            eq(ip(E[i],E[j])-h[i][j],"screen")
            # Project directly in the four-dimensional metric.
            deriv = conn(E[i],E[j])
            cuts = up([ip(deriv,e) for e in E])
            derivative[i][j] = apply(E[i],P[j])-dot(cuts,P)
            rhs = (H[i][j]+(q-P2)*K[i][j]-P[i]*ξ[j]-P[j]*ξ[i]+
                   P[i]*P[j]*N(a)/a + bil(E[i],E[j])/hn)
            eq(derivative[i][j]-rhs,"projected connection")
    div = trace(derivative)+dot(up(P), [apply(e,a)/a for e in E])
    tangential = trace(mat(lambda i,j:bil(E[i],E[j])))
    rhs = (hn*(div-θ + q*N(a)/a-(q-P2)*ct-dot(up(P),mul(K,up(P))))
           -tangential+bil(X,null)/hn)
    eq(apply(X,hn)/hn-rhs,"logarithmic divergence")
    return abs(P2.v*ct.v)


if __name__ == "__main__":
    values = [check(997+i) for i in range(18)]
    # Keep a vanishing projected correction as a degenerate case.
    assert [i for i, value in enumerate(values) if value == 0] == [14]
    assert max(values)>90
    print("18 incoming screen projections and logarithmic identities passed",
          "largest omitted term if unprojected", float(max(values)))
