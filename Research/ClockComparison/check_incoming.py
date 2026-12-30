"""Independent optical transport and curvature-density checks for incoming.tex."""
from math import sqrt
from check_thin import D, I, Jet, Q, Random, conn_ricci, eq, mat


def reciprocal(seed):
    rng = Random(seed)
    def rand():
        return Q(rng.randint(-5, 5), rng.randint(1, 6))

    def jet(v):
        s = mat(lambda i, j: rand(), D)
        return Jet(v, tuple(rand() for _ in D),
                   tuple(tuple(s[min(i,j)][max(i,j)] for j in D) for i in D))

    b = [jet(rand()), jet(rand())]
    a = jet(abs(rand())+1)
    off = jet(rand())
    g2 = [[jet(1+off.v**2), off], [off, jet(1+abs(rand()))]]
    det = g2[0][0]*g2[1][1]-off*off
    m = mat(lambda i,j: (-1)**(i+j)*g2[1-i][1-j]/det)
    n = [Jet(1), Jet(0), *b]
    def deriv(f):
        return sum(n[i]*f[i] for i in D)
    def coord(i,j):
        return int(i == 2+j)-int(i == 0)*b[j]
    g = mat(lambda i,j: sum(g2[p][r]*coord(i,p)*coord(j,r) for p in I for r in I)
            -a*int({i,j} == {0,1}), D)
    inv = mat(lambda i,j: (m[i-2][j-2] if min(i,j)>=2 else Jet(0))
              -(n[i]*int(j==1)+n[j]*int(i==1))/a, D)
    gamma,_ = conn_ricci(g,inv,D)
    t = jet(0)
    h = deriv(t)
    if not h.v:
        return False
    tensor = mat(lambda i,j:t[i][j]-sum(gamma[k][i][j]*t[k] for k in D),D)
    Hnn = sum(n[i]*n[j]*tensor[i][j] for i in D for j in D)
    eq(deriv(a/h)+a*Hnn/(h*h), "reciprocal time speed")
    xi = [(a[2+i]-sum(g2[i][j]*b[j][1] for j in I))/(2*a) for i in I]
    k = mat(lambda i,j:(deriv(g2[i][j])+
                        sum(g2[l][i]*b[l][j+2]+g2[l][j]*b[l][i+2] for l in I))/2)
    p = [t[2+j]/h for j in I]
    for i in I:
        # Lie derivative is needed in the original, untransported frame.
        lie = deriv(a*p[i])+sum(a*p[j]*b[j][2+i] for j in I)
        Hfn = sum(n[j]*tensor[i+2][j] for j in D)-p[i]*Hnn
        eq(lie-a*xi[i]-a*sum(k[i][j]*m[j][l]*p[l] for j in I for l in I)
           -a*Hfn/h, "angular ratio with moving basis")
    return True


def variation():
    # Direct third jets of a varying triangular two-dimensional coframe.
    # No four-dimensional field equation is imposed. The short Ricci
    # component is retained as part of the momentum equation residual.
    import sympy as s
    x,y,v = s.symbols('x y v')
    z = (x,y)
    A = 1+x+v*y+x*y*v+x**2*v
    B = x+y*v+x*y+v**2
    C = 2+y+v*x+y**2*v+x**2*v
    frame = s.Matrix([[A,B],[0,C]])
    sigma = A*C
    mx = frame.T*frame
    inv = mx.adjugate()/sigma**2
    M = sigma*inv
    # Compute curvature using Cartan's equations for the chosen coframe.
    ox = (B.diff(x)-A.diff(y))/C
    oy = (C.diff(x)+B*ox)/A
    gauss_density = ox.diff(y)-oy.diff(x)
    shape = mx.diff(v)/2
    theta = s.trace(inv*shape)
    # Evaluate angular momentum using the coordinate Christoffel symbols.
    Christ = [[[sum(inv[k,l]*(mx[j,l].diff(z[i])+mx[i,l].diff(z[j])
                              -mx[i,j].diff(z[l]))/2 for l in I)
                for j in I] for i in I] for k in I]
    beta = s.Matrix([sum(inv[j,k]*(shape[k,i].diff(z[j])
                          -sum(Christ[l][j][k]*shape[l,i]+Christ[l][j][i]*shape[k,l]
                               for l in I)) for j in I for k in I)
                     -theta.diff(z[i]) for i in I])
    xi = s.Matrix([x*v**2+y+v, x*y+v*y**2-v])
    # xi_v - beta is a*theta*nu in vacuum.
    dJ = -M.diff(v)*xi-M*(xi.diff(v)-beta)
    def div(V):
        return sum(V[j].diff(z[j]) for j in I)
    diff = gauss_density.diff(v)-div((M*xi).diff(v))-div(dJ)
    samples = [(0,0,0), (1,-2,3), (2,3,1),(-2,1,-2)]
    vals = []
    for a,b,c in samples:
        here = {x:a, y:b, v:c}
        assert sigma.xreplace(here)
        assert diff.xreplace(here) == 0
        vals.append(div(dJ).xreplace(here))
    assert min(abs(k) for k in vals)>0
    print("Coframe versus divergence of curvature current at four rational points")


def aperture():
    # Severe range of longitudinal splits and aspect ratios.
    for power in range(-450,451,25):
        l, d = 2.**(-500+power), 2.**(-500-power)
        for i in range(1001):
            p = i/1000
            val = (sqrt((l*p)*(d/2))+sqrt((l*(1-p))*(d/2)))/sqrt(l*d)
            assert 1-val+2e-14 >= (p-.5)**2/2
    print("Two-band deficit checked through aspect ratio 2^900")


if __name__ == "__main__":
    assert sum(reciprocal(1400+j) for j in range(24)) >= 22
    print("Reciprocal and angular speeds in noncommuting coordinates passed")
    aperture()
    variation()
