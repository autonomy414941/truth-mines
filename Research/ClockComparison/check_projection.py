"""Check the two speed and volume identities in projection.tex.

Direct coordinate contractions on independent rational jets. No Einstein
equation or relation between the two optical shape tensors is imposed.
"""
from fractions import Fraction as Q
from random import Random

from check_thin import D, I, U, V, Jet, mat, conn_ricci


def test(seed):
    rnd = Random(811+seed)
    def r():
        return Q(rnd.randint(-5,5),rnd.randint(1,4))
    def jet(v=None,d=None):
        raw = mat(lambda i,j:r(),D)
        return Jet(v if v is not None else r(),
                   tuple(r() for i in D) if d is None else tuple(d),
                   tuple(tuple(raw[min(i,j)][max(i,j)] for i in D) for j in D))
    def eq(x,name):
        assert x.v==0,(seed,name,x.v)
    b = [jet(),jet()]
    a = jet(Q(1, 2**(seed%12))*(1+abs(r())))
    c = jet()
    H = [[jet(1+c.v**2), c],[c,jet(1+abs(r()))]]
    det = H[0][0]*H[1][1]-H[0][1]*H[1][0]
    hi = mat(lambda i,j:(-1)**(i+j)*H[1-i][1-j]/det)
    e = [[Jet(int(i==j)) for j in D] for i in D]
    n = [Jet(1),Jet(0),*b]
    g = mat(lambda i,j:-a*(e[U][i]*e[V][j]+e[U][j]*e[V][i])
            +sum((e[p+2][i]-b[p]*e[U][i])*H[p][q]*
                 (e[q+2][j]-b[q]*e[U][j]) for p in I for q in I),D)
    inv = mat(lambda i,j:-(n[i]*e[V][j]+e[V][i]*n[j])/a+
              (hi[i-2][j-2] if min(i,j)>=2 else Jet(0)),D)
    conn,_ = conn_ricci(g,inv,D)
    def N(f):
        return f[U]+sum(b[i]*f[i+2] for i in I)
    def up(f):
        return [sum(hi[i][j]*f[j] for j in I) for i in I]
    def dot(f,x):
        return sum(f[i]*x[i] for i in I)
    A = (1+abs(r()))*Q(2)**(seed%9-4)
    w = [2**(seed%9)*r() for i in I]
    m = 1+abs(r())
    k0 = a.v*(m+dot(w,up(w)).v)/(2*A)
    t = jet(d=[A-dot(w,b).v,k0,*w])
    h,k = N(t),t[V]
    P = [-t[2+i]/h for i in I]
    Pu = up(P)
    eq(2*h*k-a*(m+h*h*dot(P,Pu)),"time speeds")
    eq(sum(inv[i][j]*t[i]*t[j] for i in D for j in D)+m,"timelike norm")
    Vcov = [sum(H[i][j]*b[j][V] for j in I)/a for i in I]
    K = mat(lambda i,j:(N(H[i][j])+sum(H[l][j]*b[l][i+2]+H[i][l]*b[l][j+2] for l in I))/2)
    kap = sum(hi[i][j]*K[i][j] for i in I for j in I)
    ath = sum(hi[i][j]*H[i][j][V]/2 for i in I for j in I)
    eq(kap-N(det)/(2*det)-sum(b[i][i+2] for i in I),"incoming area divergence")
    eq(ath-det[V]/(2*det),"transverse area divergence")
    hess = mat(lambda i,j:t[i][j]-sum(conn[l][i][j]*t[l] for l in D),D)
    wave = sum(inv[i][j]*hess[i][j] for i in D for j in D)
    def div(x):
        return sum(x[i][2+i]+x[i]*det[2+i]/(2*det) for i in I)
    flux = [a*h*p for p in Pu]
    eq(h[V]-N(k)+dot(flux,Vcov),"commutator")
    eq(2*N(k)+kap*k+a*wave+ath*h-dot(flux,Vcov)+div(flux),"wave equation")
    HessNN = sum(n[i]*n[j]*hess[i][j] for i in D for j in D)
    eq(N(a/h)+a*HessNN/(h*h),"reciprocal")
    eta = jet()
    eF = [eta[2+i]+P[i]*N(eta) for i in I]
    eq(2*k*N(eta)+sum(eta[2+i]*flux[i] for i in I)
       -a*m*N(eta)/h-dot(flux,eF),"target cutoff")
    eq(2*a*h*k - sum(g[i][j]*(h*e[V][i]-k*n[i])*(h*e[V][j]-k*n[j])
                        for i in D for j in D),"area transport pair norm")
    # Compare local derivative with the claimed bulk term plus total divergence.
    f = jet(d=[r(),0,r(),r()])
    term = f*eta*h
    rate = term[V]+ath*term
    bulk = f*(h*eta[V]-k*N(eta)-eta*dot(flux,Vcov)+eta*ath*h)-eta*k*(N(f)+kap*f)
    eq(rate-bulk-N(f*eta*k)-kap*f*eta*k,"projected volume variation")
    rho = eta*eta
    wgt = jet(d=[-1,0,0,0])
    x = wgt*rho
    main = rho*(2-wgt*kap)*k
    rhs = x*(-a*wave-ath*h+dot(flux,Vcov))+wgt*(2*k*N(rho)+dot(flux,[rho[2+i] for i in I]))
    total = 2*N(x*k)+2*x*k*kap+div([p*x for p in flux])
    eq(main-rhs+total,"signed multiplier including divergences")


def scales():
    # width w, shift to z_*, larger comparison scale W
    for r in (Q(2,3), Q(3,4), Q(6,7)):
        assert r-Q(1,2)>0
        assert Q(1)-r>0
        for u in (0,Q(1,3),1,32):
            # Exponents of 2. Equality is exact even for extreme lapse.
            w = -64
            inverse_lapse = 48*u
            j = (inverse_lapse-r*w)/2
            W = (1-r)*w
            assert W-2*j==w-inverse_lapse


if __name__ == "__main__":
    for seed in range(24):
        test(seed)
    print("24 rational metric and time jets with arbitrary shift and tilt")
    print("Wave, reciprocal speed, time cutoff, signed and projected-volume divergences passed")
    scales()
    print("Scaled lapse and two strictly positive width exponents for 3 choices of tilt cutoff")
