"""Check the completed-square current of squareflow.tex over the rationals."""
from check_thin import I, mat, Q, Random


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def mv(B,u):
    return [dot(row,u) for row in B]


def prod(B,C):
    return mat(lambda i,j: sum(B[i][k]*C[k][j] for k in I))


def minus(u,v):
    return [a-b for a,b in zip(u,v)]


def times(t,u):
    return [t*a for a in u]


def jet(seed):
    rng = Random(seed)

    def number():
        return Q(rng.randint(-6,6),rng.randint(1,4))

    def vector():
        return [number(),number()]

    def sym():
        x,y,z = number(),number(),number()
        return [[x,y],[y,z]]

    a = abs(number())+1
    A, B, C = 1+abs(number()), number(), 1+abs(number())
    g = [[A*A,A*B],[A*B,B*B+C*C]]
    area = A*C
    inv = mat(lambda i,j:(-1)**(i+j)*g[1-i][1-j]/area**2)
    M = mat(lambda i,j:area*inv[i][j])
    chi = sym()
    op = prod(chi,inv)   # endomorphism of covectors
    right = prod(inv,chi)
    tau = sum(op[i][i] for i in I)
    theta = tau/a
    dt = -sum(op[i][j]*op[j][i] for i in I for j in I)/a
    dM = mat(lambda i,j:tau*M[i][j]-2*prod(M,op)[i][j])
    P, xi, bd = vector(), vector(), vector()
    nu = minus(xi,times(-1/a,mv(g,bd)))
    da = times(a,minus(xi,times(-1,nu)))
    X = minus(xi,times(1/a,mv(op,P)))
    # Differentiate raw curvature current once, then add the new correction.
    curl_flux = minus(times(-1,mv(dM,xi)),times(tau,mv(M,nu)))
    correction = [dt*mv(M,P)[i]+theta*(mv(dM,P)[i]+mv(M,da)[i]) for i in I]
    current = minus(curl_flux,times(-1,correction))
    assert current == times(2,mv(M,mv(op,X)))
    # Incoming trace equation after integrating the curvature flux by parts.
    # Compare the derivative terms (parts with vector density) and bulk separately.
    shift = minus(times(area,bd),[mv(dM,P)[i]+mv(M,da)[i] for i in I])
    shift = minus(shift,times(-a*theta,mv(M,P)))
    assert shift == times(-2*a,mv(M,X))
    sqd = (dt*dot(P,mv(M,P))+theta*dot(P,mv(dM,P))
           +2*theta*dot(da,mv(M,P)))/2
    div_cost = theta*dot(da,mv(M,P))+dot(P,current)
    bulk = a*dot(xi,mv(M,xi))+sqd-div_cost
    assert bulk == a*dot(X,mv(M,X))
    # The raised gradient correction differs exactly by the compensated torsion.
    derivative = minus(mv(inv,da),times(2,mv(right,mv(inv,P))))
    assert minus(bd,derivative) == times(-2*a,mv(inv,X))
    return abs(div_cost), abs(bulk)


def chains():
    # Dyadic shifted grids for simultaneous observation of all depths.
    # A moving, increasingly narrow peak must be seen by the refined links.
    from math import sqrt, sin
    rng = Random(19519)
    for n in range(4,13):
        size = 2**n
        # Triangular pulse on the circle. Use actual endpoints of the closed interval too.
        seq = [rng.uniform(-3,3) + (40 if i==size//3 else sin(19*i/size))
               for i in range(size+1)]
        shift = rng.randint(0,size-1)
        value = 0.
        base = seq[shift]
        for j in range(1,n+1):
            step = 2**(n-j)
            old = sorted(((shift+k*2*step)%size) for k in range(2**(j-1)))
            new = sorted(((shift+(2*k+1)*step)%size) for k in range(2**(j-1)))
            obs = [abs(seq[x]-seq[min(old,key=lambda y:abs(x-y))]) for x in new]
            value += max(obs)
        assert max(abs(x-base) for x in seq[:-1])<=value+1e-10
        assert max(seq[:-1])-min(seq[:-1])<=2*value+1e-10
    # Check dyadic Hardy bound for concentration on many successive bands.
    for n in [2,16,120,1024]:
        E = [rng.expovariate(.2) for i in range(n)]
        prev = out = 0.
        for val in E[::-1]:
            prev = val+prev/sqrt(2)
            out += prev**2
        assert out <= (1-1/sqrt(2))**(-2)*sum(t*t for t in E)


if __name__ == "__main__":
    pairs = [jet(90402+i) for i in range(64)]
    assert max(t[0] for t in pairs)>100 and max(t[1] for t in pairs)>100
    print("64 rational currents, bulk square and corrected shift identities passed")
    chains()
    print("Shifted chains and geometric convolution through 1024 bands passed")
