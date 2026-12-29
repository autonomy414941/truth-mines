"""Observer and curvature checks for launch.tex, using check_thin.Jet.

All algebra uses rational numbers. The direct costs and signs are tested
with nonzero shifts and angular derivatives, without any field equation.
"""
from fractions import Fraction as Q
from random import Random

from check_thin import Jet, conn_ricci, mat, D, I, U, V


def trial(seed):
    rand = Random(seed)
    def r():
        return Q(rand.randint(-4,4),rand.randint(1,5))
    def jet(v=None):
        dd = mat(lambda i,j:r(),D)
        return Jet(v if v is not None else r(), tuple(r() for i in D),
                   tuple(tuple(dd[min(i,j)][max(i,j)] for i in D) for j in D))
    a = jet(1+abs(r()))
    h12 = jet()
    H = [[jet(1+h12.v**2),h12],[h12,jet(1+abs(r()))]]
    det = H[0][0]*H[1][1]-H[0][1]*H[1][0]
    hi = mat(lambda i,j: (-1)**(i+j)*H[1-i][1-j]/det)
    b = [jet(),jet()]
    base = [[Jet(int(i==j)) for j in D] for i in D]
    n = [Jet(1),Jet(0),*b]
    g = mat(lambda i,j:-a*(base[i][U]*base[j][V]+base[i][V]*base[j][U])
            +sum((base[i][2+p]-b[p]*base[i][U])*H[p][q]*
                 (base[j][2+q]-b[q]*base[j][U]) for p in I for q in I),D)
    inv = mat(lambda i,j:-(n[i]*base[V][j]+base[V][i]*n[j])/a+
              (hi[i-2][j-2] if min(i,j)>=2 else Jet(0)),D)
    conn,_ = conn_ricci(g,inv,D)
    C,_ = conn_ricci(H,hi,I,2)
    def Nu(f):
        return f[U]+sum(b[i]*f[i+2] for i in I)
    K = mat(lambda i,j:(Nu(H[i][j])+sum(b[p][i+2]*H[p][j]+H[i][p]*b[p][j+2] for p in I))/2)
    W = mat(lambda i,j:H[i][j][V]/2)
    ell0, ell1 = Nu(a)/a, a[V]/a
    tors = [sum(H[i][p]*b[p][V] for p in I)/a for i in I]
    xi0 = [(a[i+2]/a-tors[i])/2 for i in I]
    xi1 = [(a[i+2]/a+tors[i])/2 for i in I]
    P = [Jet(r()),Jet(r())]
    Y = [sum(hi[i][l]*P[l] for l in I) for i in I]
    Z = Jet(1+abs(r()))
    d = (Z*Z+sum(Y[i]*P[i] for i in I))/2
    G = [base[V][k]+a*d*n[k]+(a*Y[k-2] if k>=2 else Jet(0)) for k in D]
    T = [x/(a*Z) for x in G]
    F = [[base[i+2][k]+P[i]*n[k] for k in D] for i in I]
    normal = [Z*n[k]-T[k] for k in D]
    def dot(v,y):
        return sum(g[i][j]*v[i]*y[j] for i in D for j in D)
    def eq(t,s):
        assert t.v==0,(seed,t.v,s)
    eq(dot(T,T)+1,"unit")
    eq(dot(T,n)+1/Z,"null speed")
    eq(dot(normal,normal)-1,"normal")
    def deriv(X):
        return [sum(G[i]*(X[k][i]+sum(conn[k][i][j]*X[j] for j in D))
                    for i in D) for k in D]
    db = a*(sum((xi0[i]-xi1[i])*Y[i] for i in I)
            -sum(K[i][j]*Y[i]*Y[j] for i in I for j in I)+ell0*d)
    eq(db+Z*dot(T,deriv(n)),"log h")
    for i in I:
        eq(dot(F[i],T),"rest")
        dp = a*(sum(C[k][i][l]*Y[l]*P[k] for k in I for l in I)
                -d*(a[i+2]/a+sum(b[l][i+2]*P[l] for l in I)))-db*P[i]
        eq(dp+db*P[i]-Z*dot(T,deriv(base[i+2])),"angular equation")
        df = [x+dp*n[k] for k,x in enumerate(deriv(F[i]))]
        eq(dot(df,T),"rest derivative")
        ky = [sum(K[k][p]*Y[p] for p in I) for k in I]
        eq(dot(df,normal)+a*Z*(xi1[i]+ky[i]),"derivative vs normal")
        for j in I:
            rhs = W[i][j]-a*xi1[i]*P[j]
            rhs += a*d*(K[i][j]-sum(H[k][j]*b[k][i+2] for k in I))
            rhs += a*sum(Y[k]*(sum(H[l][j]*C[l][k][i] for l in I)-K[k][i]*P[j]) for k in I)
            rhs += a*P[i]*(xi1[j]+ky[j])
            eq(dot(df,F[j])-rhs,"derivative vs screen")
            eq(dot(F[i],F[j])-H[i][j],"screen metric")

    # Coordinate Riemann contraction, both pure screen tides.
    def curvature(t,i,j):
        # g(R(t,e_i)e_j,t)
        return sum(g[k][l].v*t[k].v*t[m].v*(
            conn[l][i+2][j+2].d[m]-conn[l][m][j+2].d[i+2]
            +sum(conn[l][m][p].v*conn[p][i+2][j+2].v
                 -conn[l][i+2][p].v*conn[p][m][j+2].v for p in D))
            for k in D for l in D for m in D)
    for i in I:
        for j in I:
            for t,X,ell in [(n,K,ell0),(base[V],W,ell1)]:
                lie = X[i][j][V] if X is W else (Nu(X[i][j])
                    +sum(b[l][i+2]*X[l][j]+b[l][j+2]*X[i][l] for l in I))
                rhs = -lie+ell*X[i][j]+sum(X[i][k]*hi[k][l]*X[l][j] for k in I for l in I)
                assert rhs.v==curvature(t,i,j),("tide",seed,i,j)


def powers():
    # (exponent of w, exponent of J) for 1A,10,AB,0A.
    coeff = [(0,0),(0,1),(1,-1),(1,0)]
    # powers of a apart from the pure signal.
    table = [[None,1,0,0],[1,1,0,1],[0,0,-1,0],[0,1,0,0]]
    for i,(w,j) in enumerate(coeff):
        for k,(v,l) in enumerate(coeff):
            t = table[i][k]
            if t is not None:
                assert w+v+t>=1 and j+l-2*t<=0,(i,k)
    print("15 remainder contractions have at least one width and no tilt loss")


if __name__=='__main__':
    for seed in range(24):
        trial(seed)
    print("24 rational jets, geodesic equations, rest frames and two screen tides")
    powers()
