"""Exact algebra and counterexample checks for the arrival-time argument."""
from sympy import Matrix, cancel, diag, diff, exp, log, symbols, zeros


def check(x, message):
    if isinstance(x, Matrix):
        for item in x:
            check(item, message)
    elif cancel(x) != 0:
        raise AssertionError((message, x))


def gradient(f, coordinates):
    return Matrix([diff(f, x) for x in coordinates])


def box(f, coordinates, inverse, density=1):
    flux = density * inverse * gradient(f, coordinates)
    return sum(diff(x, y) for x, y in zip(flux, coordinates)) / density


def screen():
    # Null basis (l, l*, e_1, e_2, e_3) with pairing g(l,l*)=-1.
    # The dual component of T equals -g(T,l), and g(T,l)=1 here.
    a, b, c, d, q, r, s = symbols("a b c d q r s")
    j = Matrix(3, 3, symbols("j:9"))
    ambient = zeros(5)
    ambient[:, 0] = Matrix([a, -1, b, c, d])
    ambient[0, 1:4] = Matrix([[q, r, s]])
    ambient[2:, 1:4] = j
    ambient[0, 4] = 1
    check(ambient.det()+j.det(), "projection determinant")
    h, hp, t, C = symbols("h hp t C")
    w = 1+C*t
    check((2*C*w*h + w**2*hp - 3*C**2)
          + (w*h-3*C)**2/3 - w**2*(hp+h**2/3),
          "optical barrier derivative")
    # Flat-space orthogonal fronts rho=R+t, with expansion 3/rho.
    R = symbols("R", positive=True)
    check(diff(3/(R+t), t)+3/(R+t)**2, "saturation of trace inequality")
    check(diff((1+t/R)**3, t)-3/(R+t)*(1+t/R)**3, "volume saturation")


def graph():
    # An auxiliary graph, with nonzero off-graph derivative of |df|^2.
    r, x, y, z, w = coordinates = symbols("r x y z w")
    a, b, c = 1+r-x, 2+r, 3+x
    g = diag(-1, a**2, b**2, b**2, c**2)
    d = a*b**2*c
    f = x-r
    inv = g.inv()
    df = gradient(f, coordinates)
    n = inv*df
    q = df.dot(n)
    check(q.subs(r, x), "null level")
    check(diff(q, r).subs(r, x)+2, "nonzero derivative")
    # The screen principal curvatures along y,z,w use n(log warp).
    theta = n.dot(gradient(2*log(b)+log(c), coordinates))
    check((box(f, coordinates, inv, d)+diff(q, r)-theta).subs(r, x),
          "null-frame trace")
    check(diff((d/a**2).subs(r, x), x)-(d*theta).subs(r, x),
          "graph divergence")


def collars():
    # Check inverse metric, square completion and stationary log barrier for
    # arbitrary constant angular data with a radially varying spatial metric.
    u, r, x, y, z = coords = symbols("u r x y z")
    G, c, p, q, s = symbols("G c p q s")
    K = Matrix([p, q, s])
    f = K.dot(K)-c*G
    h = diag((1+r)**2, 1, 1)
    g = zeros(5)
    g[0, 0], g[0, 1], g[1, 0] = r**2*f, G, G
    g[2:, 0], g[0, 2:], g[2:, 2:] = r*K, r*K.T, h
    inv = g.inv()
    tau = K.dot(h.inv()*K)-f
    check(inv[1, 1]-r**2*tau/G**2, "squared radial gradient")
    check(g.det()+G**2*(1+r)**2, "density")
    H = cancel(box(-log(r), coords, inv, G*(1+r)))
    check(H.subs(r, 0)+c/G, "stationary log barrier")
    check(cancel(box(r, coords, inv, G*(1+r))).subs(r, 0), "radial wave")
    du, dr = symbols("du dr")
    v = Matrix(symbols("v:3"))
    velocity = Matrix([du, dr, *v])
    w = v+r*du*h.inv()*K
    check(velocity.dot(g*velocity)-w.dot(h*w)-2*G*du*dr+r**2*tau*du**2,
          "radial speed")
    # Normal rescaling z=p*r, n p + alpha*p = kappa.
    alpha, kappa = symbols("alpha kappa")
    check(2*alpha*r*p**2 + 2*r*p*(kappa-alpha*p)-2*kappa*r*p,
          "horizon gradient")


def incomplete():
    # Flat spacetime with U=0 excised. The stationary null cone contracts
    # to that missing endpoint in finite affine time.
    U, V, x, y, z = coords = symbols("U V x y z")
    eta = diag(0, 0, 1, 1, 1)
    eta[0, 1] = eta[1, 0] = -1
    a = symbols("a")
    T = Matrix([-U, V, 0, 0, a])
    f = V-(x**2+y**2)/(2*U)
    df = gradient(f, coords)
    check(df.dot(eta*df), "null cone")
    check(df.dot(T)-f, "invariance of the cone")
    check(box(f, coords, eta)+2/U, "negative expansion")
    check(eta*T.jacobian(coords)+T.jacobian(coords).T*eta, "stationary symmetry")
    t, r, w, eps = symbols("t r w eps")
    jac = Matrix([exp(-t), r*exp(t), x, y, w+a*t]).jacobian([t, r, x, y, w])
    g = jac.T*eta*jac
    check(g[0, 0]-2*r-a**2, "stationary norm")
    check(g[1:, 0]-Matrix([1, 0, 0, a]), "shift")
    check(g[1:, 1:]-diag(0, 1, 1, 1), "spatial block")
    dt = Matrix([1, -eps, 0, 0, 0])
    check(dt.dot(g.inv()*dt)+2*eps+2*r*eps**2, "local temporal covector")
    dr, dx, dy, dw = symbols("dr dx dy dw")
    v = Matrix([1, dr, dx, dy, dw])
    check(v.dot(g*v)-2*(dr+r)-dx**2-dy**2-(dw+a)**2,
          "one-way stationary barrier")


if __name__ == "__main__":
    screen()
    graph()
    collars()
    incomplete()
    print("Passed screen, graph trace, horizon, and incomplete flat-model checks.")
