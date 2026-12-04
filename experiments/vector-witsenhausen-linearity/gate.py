"""Rational controls for the finite-dimensional Witsenhausen argument."""

from fractions import Fraction as Q


def require(value, label):
    if not value:
        raise ArithmeticError(label)


def diag(x, y):
    return ((x, Q(0)), (Q(0), y))


def transpose(a):
    return tuple(zip(*a))


def combine(a, b, sign=1):
    return tuple(tuple(x + sign*y for x, y in zip(u, v)) for u, v in zip(a, b))


def product(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in transpose(b))
                 for row in a)


def cov(a, source):
    return product(product(a, source), transpose(a))


def inverse(a):
    (w, x), (y, z) = a
    det = w*z - x*y
    return ((z/det, -x/det), (-y/det, w/det))


def trace(a):
    return a[0][0] + a[1][1]


def bridge_weight(v, t):
    return (1-t)*(1+v)/(v+t)


def boundary_control():
    rho, q = Q(3, 5), Q(2, 5)
    k2, sigma = Q(1344, 625), Q(25, 28)
    v, t, alpha = Q(9, 16), Q(3, 8), Q(21, 25)
    rate = (1+rho)**2
    require(sigma**2*q*(2-q)*(1+q)**2 == 1, "critical quartic")
    require((2-q)**2*(1-q*q) == k2, "critical cost")
    require((alpha*sigma)**2 == v and rho**2 == v/(1+v), "source conversion")
    require(k2 + 1/(1+v)**2 == rate, "active eigenvalue at equality")
    require(1/(t*bridge_weight(v, t)) == rate, "optimal split")
    require(bridge_weight(Q(1, 4), t) > bridge_weight(v, t), "worst coordinate")
    require(k2 - Q(1, 625) + 1/(1+v)**2 < rate, "coefficient change at fixed v")


def affine_controls():
    k2 = Q(1344, 625)
    source = diag(Q(25, 28)**2, Q(109, 168)**2)
    base = diag(Q(21, 25), Q(84, 109))
    eye = diag(Q(1), Q(1))
    variances = cov(base, source)
    require(variances == diag(Q(9, 16), Q(1, 4)), "anisotropic reference")
    reference = combine(eye, variances)
    weights = [k2 + 1/reference[i][i]**2 for i in range(2)]
    require(all(weights[i]*base[i][i] == k2 for i in range(2)), "stationarity")

    def cost(encoder):
        signal = cov(encoder, source)
        power = trace(cov(combine(encoder, eye, -1), source))
        return k2*power + trace(product(signal, inverse(combine(eye, signal))))

    encoders = [base, eye, diag(Q(0), Q(0)), ((Q(0), Q(1)), (Q(1), Q(0))),
                ((Q(1), Q(1, 2)), (Q(-1, 3), Q(2, 3))),
                ((Q(1), Q(1)), (Q(1), Q(1)))]
    for encoder in encoders:
        noisy = combine(eye, cov(encoder, source))
        score = combine(inverse(reference), inverse(noisy), -1)
        fisher = trace(cov(score, noisy))
        deviation = cov(combine(encoder, base, -1), source)
        exact_gap = sum(weights[i]*deviation[i][i] for i in range(2)) - fisher
        require(cost(encoder) - cost(base) == exact_gap, "joint Gaussian gap")
        require(exact_gap > 0 if encoder != base else exact_gap == 0, "boundary uniqueness")
    return len(encoders)


def negative_controls():
    # One scalar copied into two channels can be estimated from both noises.
    signal = ((Q(1), Q(1)), (Q(1), Q(1)))
    posterior = product(signal, inverse(combine(diag(Q(1), Q(1)), signal)))
    require(posterior[0][0] == Q(1, 3) < Q(1, 2), "marginal MMSE fails")
    # A rare-tail codeword and two alternative decoder cutoffs.
    sigma, alpha, amplitude = Q(2), Q(1, 2), Q(1)
    v = (sigma*alpha)**2
    require((amplitude-1)**2 < 1-alpha, "rare-tail cost gain")
    require(Q(9, 10) < amplitude and Q(9, 10)**2*sigma**2 > 1+v, "rare-tail detector")
    require(Q(2, 3)**2*sigma**2 < 1+v, "false alarm exponent reverses")


def equal_law_control():
    # Reflecting the reference encoder preserves its observation law.
    sigma, alpha, k2 = Q(25, 28), Q(21, 25), Q(1344, 625)
    v = (sigma*alpha)**2
    # The estimation costs agree. The first-stage costs separate the encoders.
    gap = k2*sigma**2*((alpha+1)**2 - (alpha-1)**2)
    require(gap == 4*v*(k2 + 1/(1+v)**2) > 0, "equal law and distinct coupling")


def finite_tail_control():
    # Five distinct inputs identify the numerator polynomial of degree at most four.
    for s in map(Q, range(5)):
        affine_cost = (s-2)**2/4 + s*s/(1+s*s)
        require(4*(1+s*s)*(affine_cost-Q(3, 4)) == (s-1)**4,
                "unique affine minimum 3/4")
    radius = Q(64)
    cutoff = 7*radius/8
    old = radius**2/8 + Q(1, 4)
    miss_probability = 1/(radius-cutoff)**2
    new = 1/(4*radius**2) + radius**2*miss_probability/2 + Q(1, 2)
    require(old - new > radius**2/10, "saving on overwritten inputs")
    require(Q(0) < ((radius + 1/radius)**2-radius**2)/8 < 1, "input mass exponent")

    def false_alarm_test(u):
        d = u**2/4 - radius**2/8 - 1
        false_alarm = Q(3, 2) + u**2/2 + 2*radius**2
        return d > 0 and radius*(1+d+d*d/2)/60 > false_alarm

    require(false_alarm_test(cutoff), "strict improvement over every affine policy")
    require(not false_alarm_test(radius/2), "too many false alarms at lower cutoff")


if __name__ == "__main__":
    boundary_control()
    count = affine_controls()
    negative_controls()
    equal_law_control()
    finite_tail_control()
    print(f"PASS: exact phase boundary, {count} joint affine cost identities, "
          "boundary equality and marginal-MMSE controls, finite strict tail competitor")
