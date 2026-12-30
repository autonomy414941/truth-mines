"""Graph and speed calculations for affinecontact.tex, independent of vacuum."""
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
    # Check the flux after taking derivatives along the time graph.
    def den(X):
        return apply(X,det)/(2*det)
    left = sum(apply(F[i],up(Z)[i])+den(F[i])*up(Z)[i] for i in I)
    time_u = [base[U][i]-t[U]/t[V]*base[V][i] for i in D]
    right = den(time_u)+sum(den(F[i])*b[i]+apply(F[i],b[i]) for i in I)
    right += μ*R*R*θ+R*trace(mat(lambda i,j:bil(F[i],F[j])))
    eq(left-right,"time-slice flux")
    # Check the inverse multiplier and the torsion sign.
    f = 1/(a*hn)
    right = (-2*k*N(a)/a+dot(up(W),mul(K,up(W)))/hn+
             2*dot(ξ,up(W))-bil(X,null)/hn)
    eq(apply(X,f)-(1/a)[V]/a-f*right,"compensated inverse speed")
    b_ref = [Jet(r()),Jet(r())]
    B = [b[i]-b_ref[i] for i in I]
    Zs = [Z[i]-mul(h,B)[i] for i in I]
    for i in I:
        check = dot(χ[i],up(Zs))+a*ξ[i]-dot(χ[i],B)+R*bil(base[V],F[i])
        eq(Zs[i][V]-check,"compensated optical tilt")
    # Derivative of the full logarithmic speed ratio, with common Hessian.
    for i in I:
        e = base[i+2]
        expect = (dot(H[i],up(Z))-dot(K[i],up(W))/hn-2*ξ[i]
                  +bil(e,base[V])/(a*k)-bil(e,null)/hn)
        eq(k[2+i]/k-hn[2+i]/hn-expect,"speed ratio")


if __name__ == "__main__":
    for seed in range(12):
        check(3927+seed)
    print("12 exact rational time graphs: flux, inverse multiplier, tilt, speed ratio")
