"""A finite-frequency test of the quadratic coefficient using the full equations.

Requires NumPy and SciPy. This is a numerical diagnostic, not a proof.
Use the spacelike-line product subfamily in coordinates t+2 theta, theta, x, y.
The angular modes are independent of the first coordinate and all perturbations
in its slots vanish. Work on the 3 by 3 Lorentzian block. The initial
constraint correction can use any bounded right inverse on these three modes.
"""
import numpy as np
from scipy.integrate import solve_ivp

K1 = np.array([2., 2., 1.])
K2 = np.array([-1., -1., 1.])
K3 = K1+K2
LEFT, RIGHT = -.035, .055
TEST = np.array([-1., 1., 0.])  # L sharp at the interaction


def base(s):
    w = 1.+s
    h = np.diag([-w**-2, w**4, w**4])
    G = np.diag([-w**2, w**-4, w**-4])
    D = np.diag([2*w**-5, 4*w, 4*w])  # d h/d rho
    return h, G, D


def a_symbol(G, k, H):
    v = G@k
    z = np.outer(H@v, k)
    return (k@v)*H+(G@H).trace()*np.outer(k, k)-z-z.T


def delta_gamma(G, k, H):
    # Suppressing i times lambda throughout the connection.
    lower = (np.einsum("b,ac->abc", k, H)+np.einsum("c,ab->abc", k, H)
             - np.einsum("a,bc->abc", k, H))*.5
    return np.einsum("ad,dbc->abc", G, lower)


def momentum(gam, J):
    return np.einsum("iik,kj->j", gam, J)-np.einsum("kij,ik->j", gam, J)


def linear(G, D, k, H, V, constraints=False):
    Gi = -G@H@G
    J = G@D
    Ji = Gi@D+G@V
    A = a_symbol(G, k, H)
    if constraints:
        scalar = .5*((G@A).trace() + (J@Ji).trace()-J.trace()*Ji.trace())
        mom = k@Ji-Ji.trace()*k+momentum(delta_gamma(G, k, H), J)
        return np.r_[scalar, mom]
    return A-.5*(Ji.trace()*D+J.trace()*V)+V@J+D@Ji


def mixed(G, D, H, V, B, W, constraints=False):
    # Coefficient of z1*z2. Both ordered quadratic terms are included.
    X, Y = -G@H@G, -G@B@G
    U = -X@B@G-Y@H@G
    c1, c2 = delta_gamma(G, K1, H), delta_gamma(G, K2, B)
    c12 = (-np.einsum("ab,bij->aij", G@H, c2)
           - np.einsum("ab,bij->aij", G@B, c1))

    def product(c, d):
        return np.einsum("aab,bij->ij", c, d)-np.einsum("aib,bja->ij", c, d)
    ric = -(np.einsum("a,aij->ij", K3, c12)
            - np.outer(np.einsum("aai->i", c12), K3)
            + product(c1, c2)+product(c2, c1))
    J = G@D
    J1, J2 = X@D+G@V, Y@D+G@W
    J12 = U@D+X@W+Y@V
    if constraints:
        scalar = ((G@ric+.5*(X@a_symbol(G, K2, B)+Y@a_symbol(G, K1, H))).trace()
                  + .5*((J@J12+J1@J2).trace()-J.trace()*J12.trace()
                         - J1.trace()*J2.trace()))
        mom = (K3@J12-K3*J12.trace()+momentum(c12, J)
               + momentum(c1, J2)+momentum(c2, J1))
        return np.r_[scalar, mom]
    return (2*ric-.5*(J12.trace()*D+J1.trace()*W+J2.trace()*V)
            + D@J12+V@J2+W@J1)


def correct(G, D, k, pair, source=0.):
    basis = []
    for j in range(2):
        for a, b in zip(*np.triu_indices(3)):
            term = np.zeros((2, 3, 3))
            term[j, a, b] = term[j, b, a] = 1.
            basis.append(term)
    mat = np.stack([linear(G, D, k, *e, True) for e in basis], axis=1)
    val = linear(G, D, k, *pair, True)+source
    coeff = np.linalg.lstsq(mat, -val, rcond=None)[0]
    fixed = pair+np.einsum("i,ijkl->jkl", coeff, np.stack(basis))
    if np.linalg.norm(linear(G, D, k, *fixed, True)+source) > 1e-10:
        raise AssertionError("initial constraint solve failed")
    return fixed


def dual(s1, k, y0):
    # Orthogonally projected metric connection in Propagation (5).
    def fun(s, z):
        _, G, D = base(s)
        A = .5*G@D
        v = G@k
        return (1+s)**2*(-A@z+v*(k@A@z)/(k@v))
    return solve_ivp(fun, (0., s1), y0, method="DOP853",
                     rtol=1e-12, atol=1e-14).y[:, -1]


def run(freq):
    h0, G0, D0 = base(LEFT)
    D0 = D0/freq
    def seed(k):
        m = k[0]
        w = np.array([.5*(1+m*m), .5*(m*m-1), m])
        w = h0@dual(LEFT, k, base(0.)[1]@w)
        H = np.outer(w, w)
        return correct(G0, D0, k, np.stack([H, np.sqrt(k@G0@k)*H]))
    p, q = seed(K1), seed(K2)
    m = correct(G0, D0, K3, np.zeros_like(p), mixed(G0, D0, *p, *q, True))

    # Normalize each mode by its own rate to the left of the saddle. Use
    # the common additive weights of Transfer (5) on the right. The mixed
    # state also includes the inverse square root of the frequency.
    def rhs(s, state):
        _, G, D = base(s)
        D = D/freq
        p, q, m = state.reshape(3, 2, 3, 3)
        Q = np.sqrt(K3@G@K3)
        if s <= 0:
            a, b = np.sqrt(K1@G@K1), np.sqrt(K2@G@K2)
            gap = factor(s, freq)
        else:
            a = b = Q/2
            gap = 1.
        deriv = np.empty((3, 2, 3, 3))
        for j, (pair, k, r) in enumerate([(p, K1, a), (q, K2, b), (m, K3, Q)]):
            H, V = pair
            deriv[j, 0] = V-r*H
            deriv[j, 1] = linear(G, D, k, H, V)-r*V
        deriv[2, 1] += gap*mixed(G, D, *p, *q)/np.sqrt(freq)
        return (freq*(1+s)**2*deriv).ravel()

    # Precompute the scalar phase difference by quadrature in a dense
    # one-dimensional auxiliary solve, independent of the field equations.
    def gap_rhs(s, _):
        _, G, _ = base(s)
        return [(1+s)**2*(np.sqrt(K3@G@K3)-np.sqrt(K1@G@K1)-np.sqrt(K2@G@K2))]
    phase = solve_ivp(gap_rhs, (0., LEFT), [0.], method="DOP853", dense_output=True,
                      rtol=1e-12, atol=1e-16)
    def factor(s, f):
        return np.exp(-f*phase.sol(s)[0])
    start = np.stack([p, q, factor(LEFT, freq)*m/np.sqrt(freq)]).ravel()
    args = dict(method="DOP853", rtol=2e-10, atol=1e-13)
    left = solve_ivp(rhs, (LEFT, 0.), start, **args)
    right = solve_ivp(rhs, (0., RIGHT), left.y[:, -1], **args)
    if not left.success or not right.success:
        raise ArithmeticError("normal evolution failed")
    ps, qs, ms = left.y[:, -1].reshape(3, 2, 3, 3)
    amp = (TEST@ps[0]@TEST)*(TEST@qs[0]@TEST)
    target = right.y[:, -1].reshape(3, 2, 3, 3)[2, 0]
    hv, Gv, _ = base(RIGHT)
    z = dual(RIGHT, K3, TEST/2)
    gain = np.sqrt(2/np.sqrt(K3@Gv@K3))*(-np.linalg.det(hv))**(-.25)
    value = (z@target@z)/(gain*amp)
    _, G, D = base(0.)
    D = D/freq
    residual = np.linalg.norm(linear(G, D, K3, *ms, True)
                              + mixed(G, D, *ps, *qs, True)/np.sqrt(freq))
    return value, residual


if __name__ == "__main__":
    predicted = -np.sqrt(3*np.pi)/2
    print(f"Predicted {predicted:.10f}")
    for freq in (128, 512, 2048, 8192):
        value, residual = run(freq)
        error = abs(value-predicted)
        print(f"{freq:6d}    {value: .10f}   error {error:.3g}   constraint {residual:.3g}",
              flush=True)
        if not np.isfinite(value) or not residual < 1e-6:
            raise ArithmeticError("large normalized constraint residual")
    if error > 0.02:
        raise ArithmeticError("asymptotic value not reproduced")
