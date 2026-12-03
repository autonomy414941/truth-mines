"""Independent checks of the statements in README.md. Python standard library only."""

from fractions import Fraction as Q
from functools import cache
from math import copysign, prod, sqrt
from pathlib import Path
from random import Random
import re


class CheckFailure(Exception):
    pass


def check(condition, label):
    if not condition:
        raise CheckFailure(label)


class Polynomial:
    """Sparse multivariate polynomials with rational coefficients."""

    def __init__(self, terms):
        self.terms = {key: value for key, value in terms.items() if value}

    @classmethod
    def variable(cls, name):
        return cls({(name,): Q(1)})

    @classmethod
    def coerce(cls, value):
        return value if isinstance(value, cls) else cls({(): Q(value)})

    def __add__(self, other):
        terms = self.terms.copy()
        for key, value in self.coerce(other).terms.items():
            terms[key] = terms.get(key, 0) + value
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -value for key, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) + (-self)

    def __mul__(self, other):
        terms = {}
        for left, a in self.terms.items():
            for right, b in self.coerce(other).terms.items():
                key = tuple(sorted(left + right))
                terms[key] = terms.get(key, 0) + a * b
        return Polynomial(terms)

    __rmul__ = __mul__

    def __truediv__(self, divisor):
        return self * Q(1, divisor)

    def __pow__(self, exponent):
        result = self.coerce(1)
        for _ in range(exponent):
            result *= self
        return result

    def substitute(self, **replacements):
        result = self.coerce(0)
        for monomial, coefficient in self.terms.items():
            term = self.coerce(coefficient)
            for name in monomial:
                term *= replacements.get(name, self.variable(name))
            result += term
        return result

    def reduce_squares(self, **relations):
        """Reduce each named variable's square using its defining relation."""
        result = self.coerce(0)
        for monomial, coefficient in self.terms.items():
            remaining = tuple(name for name in monomial if name not in relations)
            term = Polynomial({remaining: coefficient})
            for name, relation in relations.items():
                power, odd = divmod(monomial.count(name), 2)
                term *= self.coerce(relation)**power * self.variable(name)**odd
            result += term
        return result


def variables(names):
    return map(Polynomial.variable, names.split())


def plate_parameters(n, y):
    h = n*n/4
    k = n/2
    c0 = (6-n)*(n+2)/4
    return 1+k, (y-h)*(y+c0), (h-k*(y-h))*(y+c0)


def test_difference(p, q, r):
    return (27*r+9*p*q+2*p**3)**2 - 4*(p*p+3*q)**3


def algebra():
    count = 0

    def eq(left, right, label):
        nonlocal count
        difference = Polynomial.coerce(left) - right
        check(not difference.terms, label)
        count += 1

    n, m, L, R, D, L2, s, mu, U, V = variables("n m L R D L2 s mu U V")
    form2 = lambda a, b, c: m*a*a + L*b*b + R*c*c - 2*a*b - n*m*a*c + (n-2)*b*c
    eq(form2(L, 1, 0), L*(L*m-1), "1.5(a), first evaluation")
    eq(form2(L*s, s, 1), L*(L*m-1)*s*s - (n*(L*m-1)+2)*s + R,
       "1.5(a), equality case before Lm=1")
    eq((R-2*s).substitute(s=R+1), -R-2, "1.5(a), equality contradiction")
    eq(form2((L*n*m-(n-2))/2, m, L*m-1),
       (L*m-1)*((L*m-1)*(R-n*n*m/4)-m), "1.5(b)")
    minor = m*L-1
    determinant = minor*R-(n*n*m*m*L-2*n*m*(n-2)+m*(n-2)**2)/4
    eq(determinant, minor*(R-n*n*m/4)-m, "buckling feasible determinant")
    eq((4*mu*L*m*(n*n/4)+4*L*m).substitute(mu=L*m-1),
       ((1+mu)*(4+n*n*mu)).substitute(mu=L*m-1), "1.5(c), cleared")
    eq(L*D-n*L*m+2*n+4-L2*D, n+4-n*(L*m-1)-(L2-L)*D, "1.5(d)")
    radical_squares = {"U": n*(n+2), "V": 2}
    radicand_expansion = n*n+2*n+8+4*U*V
    eq(((U+2*V)**2).reduce_squares(**radical_squares), radicand_expansion, "buckling s squared")
    square_coefficient = 2*n+(n+2)*U*V
    numerator = (n+4)**2*(1+mu)*(4+n*n*mu)
    square_difference = numerator-(n+2)*radicand_expansion*mu*(n+4-n*mu)
    eq((square_difference-(square_coefficient*mu-2*(n+4))**2)
       .reduce_squares(**radical_squares), 0, "1.5(e), square identity")
    eq((4*(n+4)**2*8-9*(n+2)*radicand_expansion)
       .substitute(n=2, U=2*V).reduce_squares(V=2), 0, "buckling n=2")

    g, G, S, T, beta, gamma, theta, y, Y, z, G2 = variables(
        "g G S T beta gamma theta y Y z G2")
    h, k, c0 = n*n/4, n/2, (6-n)*(n+2)/4
    w = n*(n+2)/4
    delta = G-g*g
    eq(h+c0, n+3, "plate c0")
    eq(w, h+k, "plate w")
    form4 = lambda a, b, c: a*a + G*b*b + R*c*c - 2*g*a*b - n*a*c + (n-2)*g*b*c
    eq(form4(g, 1, 0), delta, "2.5(a), first evaluation")
    eq(form4(g*(R+1), R+1, g).substitute(G=g*g), -g*g*(R+2),
       "2.5(a), equality contradiction")
    eq(form4((G*n-(n-2)*g*g)/2, g, delta),
       delta*((R-h)*delta-g*g), "2.5(a), second evaluation")
    eq(G*theta-g*g*(1+theta), delta*theta-g*g, "2.5(c), theta")
    form5 = lambda a, b, c: (g*a*a+S*b*b+(G*S+4*g)*c*c
                              -n*a*b+(n-2)*g*a*c+2*(n-T)*b*c)
    a2, ab, b2 = g*(4*g*S-n*n), 8*g*g*(w-T), 4*g*g*(G*S+c0*g)
    eq(form5(n*beta-(n-2)*g*gamma, 2*g*beta, 2*g*gamma),
       a2*beta*beta+ab*beta*gamma+b2*gamma*gamma, "2.5(b), evaluation")
    eq(a2*b2-(ab/2)**2, 16*g**3*((g*S-h)*(G*S+c0*g)-g*(T-w)**2),
       "2.5(b), determinant")
    eq(g*S*(1+theta)*g-theta*G*S, -S*(delta*theta-g*g), "2.5(c), gS")
    relation = z*(1+theta)-theta*y
    eq((4*z-n*n)*(1+theta)-(4*theta*y-n*n*(1+theta)), 4*relation,
       "2.5(c), first inequality")
    eq((z-h)*(y+c0)*(1+theta)-(T-w)**2*(1+theta)
       -((theta*y-h*(1+theta))*(y+c0)-(T-w)**2*(1+theta)),
       relation*(y+c0), "2.5(c), determinant rescaling")
    eq(G*S+c0*g-g*(y+c0), G*S-g*y, "2.5(c), second inequality")
    eq(theta*y-h*(1+theta), theta*(y-h)-h, "2.5(d), first case")
    eq(k*(y-w), k*(y-h)-h, "2.5(d), first case endpoint")
    eq(h+theta-w, theta-k, "2.5(d), second case")
    p, q, r = plate_parameters(n, Y)
    eq(r, k*(w-Y)*(Y+c0), "2.5(d), sign of r")
    increment = Y-y
    eq((theta*(Y-h)-h)*(Y+c0)-(theta*(y-h)-h)*(y+c0),
       increment*(theta*(Y+c0)+theta*(y-h)-h), "2.5(d), monotonicity")
    eq(s*s*(1+k+s)-((k+s)*Y-h*(1+k+s))*(Y+c0),
       s**3+p*s*s-q*s+r, "2.5(d), cubic")
    eq((G2-G)*S-(2*n+4)*g, G2*S-G*S-(2*n+4)*g, "2.5(e), subtract")
    eq((2*n+4)*(G*S-g*y), (2*n+4)*G*S-(2*n+4)*g*y,
       "2.5(e), ratio rescaling")
    E = 8*n*n+12*n-1
    eq((2*n+4)*E, 64*(n+2)*(E/32), "2.5(f), rational bound")

    p, q, r, t, d = variables("p q r t d")
    eq(((p+3*t)**2-p*p)/3, 3*t*t+2*p*t, "lemma 5, stationary point")
    eq((s**3+p*s*s-q*s+r - ((s-t)**2*(s+p+2*t)
       +(27*r+9*p*q+2*p**3-2*d**3)/27))
       .substitute(q=3*t*t+2*p*t, d=p+3*t), 0, "lemma 5, cubic decomposition")
    eq((2*d**3)**2, 4*(d*d)**3, "lemma 5, square comparison")
    return count


def all_dimensions():
    n, a, U, V = variables("n a U V")
    E = 8*n*n+12*n-1
    Y = E/32
    h, w = n*n/4, n*(n+2)/4
    exact_facts = (
        (Y-h, (12*n-1)/32, "lemma 6, lower endpoint"),
        (w-Y, (4*n+1)/32, "lemma 6, upper endpoint"),
        (2**28*test_difference(*plate_parameters(n, Y)),
         190992384*a**6+1941829632*a**5+6676445952*a**4+13643368704*a**3
         +45936412848*a*a+116354806776*a+101163580533, "lemma 6, discriminant"),
        (2*n*(n+2)-n*n, a*a+8*a+12, "theorem 3, buckling sign"),
        (E**2*(E+64*(n+2))-512*n*n*(n+2)**4,
         2304*a**5+34496*a**4+201344*a**3+570728*a*a+783364*a+416487,
         "theorem 3, plate sign"),
    )
    for left, right, label in exact_facts:
        left = left.substitute(n=a+2)
        right = right.substitute(n=a+2)
        check(not (left-right).terms, label)
        check(right.terms.get((), 0) > 0 and all(c >= 0 for c in right.terms.values()),
              label + ", positivity on a >= 0")

    s2 = ((U+2*V)**2).reduce_squares(U=n*(n+2), V=2)
    check(not (s2-(n+4)*(n+2)-4*(U*V-n)).terms, "theorem 3, buckling comparison")
    check(not (n*n+8*n+20-(n+2)**2-4*(n+4)).terms, "theorem 3, Hile-Yeh buckling")
    numerator = 64*(n+2)
    cleared = numerator**3*n*n*(n+2)-512*(E+numerator)*E**2
    check(not (cleared+512*(E**2*(E+numerator)-512*n*n*(n+2)**4)).terms,
          "theorem 3, Hile-Yeh plate comparison")
    check((E.substitute(n=a+2)).terms.get((), 0) > 0
          and all(c >= 0 for c in E.substitute(n=a+2).terms.values()), "plate denominator")
    return len(exact_facts)


@cache
def factor_inner(left, right):
    return sum((Q(a*b, i+j+1) for i, a in enumerate(left)
                for j, b in enumerate(right) if a and b), Q(0))


class Box:
    """Expressions are sums of products of univariate polynomials on [0,1]."""

    def __init__(self, n):
        self.lengths = tuple(range(2, n+2))
        self.n = n
        self.volume = prod(self.lengths)

    def function(self):
        # In local t_i=x_i/L_i, each factor is t_i²(1-t_i)²(1+(i+1)t_i).
        return ((Q(1), tuple((0, 0, 1, i-2, 1-2*i, i)
                              for i in range(1, self.n+1))),)

    def partial(self, expression, i):
        result = []
        for coefficient, factors in expression:
            derivative = tuple(power*value for power, value in enumerate(factors[i]) if power)
            if any(derivative):
                result.append((coefficient/self.lengths[i], factors[:i]+(derivative,)+factors[i+1:]))
        return tuple(result)

    def coordinate(self, expression, i, offset):
        result = []
        for coefficient, factors in expression:
            factor = factors[i]
            product = tuple(a*offset+b*self.lengths[i]
                            for a, b in zip(factor+(0,), (0,)+factor))
            result.append((coefficient, factors[:i]+(product,)+factors[i+1:]))
        return tuple(result)

    def inner(self, left, right):
        return self.volume * sum(
            (a*b*prod(factor_inner(f, g) for f, g in zip(lf, rf))
             for a, lf in left for b, rf in right), Q(0)
        )


def combination(*terms):
    return tuple((scale*coefficient, factors) for scale, expression in terms
                 if scale for coefficient, factors in expression)


def integrals(n):
    box = Box(n)
    u = box.function()
    partial, inner = box.partial, box.inner

    def grad(v):
        return [partial(v, i) for i in range(n)]

    def lap(v):
        return sum((partial(partial(v, i), i) for i in range(n)), ())

    du, lu = grad(u), lap(u)
    mass = inner(u, u)
    gradient = sum(inner(d, d) for d in du)
    energy = inner(lu, lu)
    gamma = energy/mass
    offsets = [Q(i+1) for i in range(n)]

    def x(v, i):
        return box.coordinate(v, i, offsets[i])

    def norm_coordinates(v):
        return sum(inner(x(v, i), x(v, i)) for i in range(n))

    # Moving one coordinate origin makes A-4g=Gamma*S exactly; the quadratic
    # terms in that translation cancel since Gamma is the Rayleigh quotient.
    residual = norm_coordinates(lu)-gamma*norm_coordinates(u)-4*gradient
    slopes = [2*(inner(lu, x(lu, i))-gamma*inner(u, x(u, i))) for i in range(n)]
    axis = next(i for i, slope in enumerate(slopes) if slope)
    offsets[axis] -= residual/slopes[axis]
    check(any(offset != -Q(length, 2) for offset, length in zip(offsets, box.lengths)),
          "the origin is off center")

    xu = [x(u, i) for i in range(n)]
    r2u = sum((x(xu[i], i) for i in range(n)), ())
    radial = sum((x(d, i) for i, d in enumerate(du)), ())
    R = inner(radial, radial)
    A = norm_coordinates(lu)
    S = norm_coordinates(u)
    D = sum(norm_coordinates(d) for d in du)
    label = f"n={n}"
    check(A == gamma*S+4*gradient, label+" weighted plate relation")
    count = 0

    def eq(left, right, name):
        nonlocal count
        check(left == right, f"{label}, {name}: {left} != {right}" if left != right else name)
        count += 1

    eq(inner(u, lu), -gradient, "I1")
    eq(inner(u, radial), -n*mass/2, "I2 radial")
    for i, d in enumerate(du):
        eq(inner(u, d), 0, f"I2 component {i}")
    eq(inner(lu, radial), (n-2)*gradient/2, "I3")
    eq(inner(r2u, lu), n*mass-D, "I4")
    eq(sum(inner(d, d) for v in xu for d in grad(v)), D, "T1")
    eq(sum(inner(lap(v), lap(v)) for v in xu), A+2*n*gradient, "T2")
    eq(inner(lu, lap(r2u)), A-4*gradient, "T3")
    eq(sum(inner(d, e) for d, e in zip(du, grad(r2u))), D-n*mass, "T4")
    for i, v in enumerate(xu):
        eq(sum(inner(d, e) for d, e in zip(du, grad(v))),
           sum(inner(d, x(d, i)) for d in du), f"T5 component {i}")

    # These six points determine every coefficient of a homogeneous quadratic.
    for a, b, c in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -2, 0), (1, 0, 3), (0, 1, -4)):
        scalar = combination((a, u), (b, lu), (c, radial))
        scalar_square = inner(scalar, scalar)
        form2 = (mass*a*a+energy*b*b+R*c*c-2*gradient*a*b
                 -n*mass*a*c+(n-2)*gradient*b*c)/gradient
        eq(scalar_square/gradient, form2, "(2)")
        g = gradient/mass
        form4 = a*a+gamma*b*b+(R/mass)*c*c-2*g*a*b-n*a*c+(n-2)*g*b*c
        eq(scalar_square/mass, form4, "(4)")
        vector = [combination((a, d), (b, v), (c, x(lu, i)))
                  for i, (d, v) in enumerate(zip(du, xu))]
        form5 = (g*a*a+(S/mass)*b*b+(gamma*S/mass+4*g)*c*c
                 -n*a*b+(n-2)*g*a*c+2*(n-D/mass)*b*c)
        eq(sum(inner(v, v) for v in vector)/mass, form5, "(5)")
    return count


SCALE = 10**6
DIMENSIONS = (*range(2, 11), 100, 1000)


def first_true(low, high, predicate):
    """The endpoints must be false and true respectively."""
    check(not predicate(low) and predicate(high), "invalid integer bisection bracket")
    while high-low > 1:
        mid = (low+high)//2
        if predicate(mid):
            high = mid
        else:
            low = mid
    return high


def test_passes(n, y):
    n = Q(n)
    if not n*n/4 < y < n*(n+2)/4:
        return False
    return test_difference(*plate_parameters(n, y)) > 0


def best_y(n, scale):
    # Inside the interval, once some s witnesses failure it continues to
    # witness failure at every larger Y, by the two nonnegative factors.
    h, w = Q(n*n, 4), Q(n*(n+2), 4)
    low = int(h*scale)+1
    high = ceil_q(w*scale)
    failure = first_true(low, high, lambda k: not test_passes(n, Q(k, scale)))
    return Q(failure-1, scale)


def ceil_q(value):
    return -(-value.numerator//value.denominator)


def table_row(n):
    def buckling_below_grid(k):
        factor = (k-SCALE)*(n+2)
        remaining = 4*(n+4)**2*SCALE-factor*(n*n+2*n+8)
        return remaining <= 0 or (4*factor)**2*2*n*(n+2) >= remaining**2

    def hile_yeh_plate_below_grid(k):
        return (k-SCALE)**3*n*n*(n+2) >= 512*k*SCALE**2

    y = best_y(n, SCALE)
    return (
        ceil_q(SCALE*(1+Q(4*(n+4), (n+2)**2))),
        first_true(SCALE, 8*SCALE, buckling_below_grid),
        first_true(SCALE, 8*SCALE, hile_yeh_plate_below_grid),
        ceil_q(SCALE*(1+Q(64*(n+2), 8*n*n+12*n-1))),
        ceil_q(SCALE*(1+Q(2*n+4)/y)),
        int(y*SCALE),
    )


def read_expected_table():
    readme = Path(__file__).with_name("README.md").read_text(encoding="utf-8")
    section = readme.split("## Check the bounds", 1)[1].split("## The proof", 1)[0]
    rows = re.findall(r"^\s*(\d+)\s*\| ([\d.]+) \| ([\d.]+) \| ([\d.]+)"
                      r" \| ([\d.]+) \| ([\d.]+) \| ([\d.]+)\s*$", section, flags=re.MULTILINE)
    return {int(n): tuple(int(Q(value)*SCALE) for value in values) for n, *values in rows}


def decimal_grid(value):
    return f"{value//SCALE}.{value%SCALE:06d}"


def max_on_interval(function, low, high):
    """Golden-section search bracketed by a coarse grid."""
    grid = [low+(high-low)*i/256 for i in range(257)]
    peak = max(range(257), key=lambda i: function(grid[i]))
    check(0 < peak < 256, "numerical maximum outside search bracket")
    low, high = grid[peak-1], grid[peak+1]
    phi = (sqrt(5)-1)/2
    x, y = high-phi*(high-low), low+phi*(high-low)
    fx, fy = function(x), function(y)
    for _ in range(70):
        if fx < fy:
            low, x, fx = x, y, fy
            y = low+phi*(high-low)
            fy = function(y)
        else:
            high, y, fy = y, x, fx
            x = high-phi*(high-low)
            fx = function(x)
    return max(((x, fx), (y, fy)), key=lambda item: item[1])


def gram_positive(diagonal, mixed):
    # Test all principal minors after scaling the diagonals to one. Each
    # mixed coefficient in the quadratic is twice its matrix entry.
    if min(diagonal) <= 0:
        return False
    a, b, c = [entry/(2*sqrt(diagonal[i]*diagonal[j]))
               for (i, j), entry in zip(((0, 1), (0, 2), (1, 2)), mixed)]
    return (min(1-a*a, 1-b*b, 1-c*c) >= -2e-12
            and 1+2*a*b*c-a*a-b*b-c*c >= -2e-12)


def buckling_moments(n, mu, L, slack_r, slack_d):
    m = (1+mu)/L
    R = m*(n*n/4+1/mu)*(1+slack_r)
    D = R*(1+slack_d)
    L2 = L+(n+4-n*mu)/D
    return L, m, R, D, L2


def minimum_plate_y(n, theta):
    h, k = n*n/4, n/2
    c0 = (6-n)*(n+2)/4
    y0 = h*(1+1/theta)
    rhs = max(0, theta-k)**2*(1+1/theta)
    # The positive root of excess*(excess+y0+c0)=rhs, without cancellation.
    return y0+2*rhs/(y0+c0+sqrt((y0+c0)**2+4*rhs))


def plate_moments(n, theta, g, y, fraction_t, fraction_r):
    h, w = n*n/4, n*(n+2)/4
    c0 = (6-n)*(n+2)/4
    G = g*g*(1+theta)/theta
    S = y*g/G
    half_width = sqrt(max(0, (g*S-h)*(y+c0)))
    lower = max(h+theta, w-half_width)
    upper = w+half_width
    check(lower <= upper+2e-12*max(1, upper), "empty plate feasibility interval")
    T = lower + fraction_t*max(0, upper-lower)
    R = h+theta+fraction_r*max(0, T-h-theta)
    G2 = G+(2*n+4)*g/S
    return g, G, S, R, T, G2


def sampling(n, rng, samples):
    buck_bound = 1+4*(n+4)**2/((n+2)*(sqrt(n*(n+2))+2*sqrt(2))**2)
    plate_bound = 1+64*(n+2)/(8*n*n+12*n-1)
    last_mu = (n+4)/n

    def buck_objective(mu):
        L, _, _, _, L2 = buckling_moments(n, mu, 1, 0, 0)
        return L2/L

    def plate_objective(log_theta):
        return 1+(2*n+4)/minimum_plate_y(n, 10**log_theta)

    best_mu, buck_opt = max_on_interval(buck_objective, last_mu*1e-8, last_mu)
    best_log, plate_opt = max_on_interval(plate_objective, -4, 4)
    check(abs(buck_opt-buck_bound) <= 2e-12, "numerical buckling optimum")
    # The exact cubic test brackets the unrestricted plate optimum independently
    # of the numerical search. At the threshold for strict positivity,
    # the cubic minimum is zero and yields feasible moments.
    precise_y = best_y(n, 10**12)
    check(1+(2*n+4)/float(precise_y+Q(1, 10**12))-2e-12 <= plate_opt
          <= 1+(2*n+4)/float(precise_y)+2e-12, "numerical plate optimum")
    max_buck = max_plate = 1.0
    grid_plate_bound = 1+(2*n+4)/float(best_y(n, SCALE))

    for i in range(samples):
        if i % 2:
            # Concentrate half the draws around both numerical maximizers.
            perturbation = 10**rng.uniform(-5, -1)
            mu = best_mu*(1+copysign(perturbation, rng.uniform(-1, 1)))
            log_theta = best_log+rng.uniform(-perturbation, perturbation)
            slack = [10**rng.uniform(-12, -2) for _ in range(3)]
        else:
            mu = last_mu*max(rng.random(), 1e-7)
            log_theta = rng.uniform(-3, 3)
            slack = [10**rng.uniform(-6, 2) for _ in range(3)]

        L, m, R, D, L2 = buckling_moments(n, mu, 10**rng.uniform(-2, 2), *slack[:2])
        check(0 < L <= L2 and 0 < R <= D and D > 0
              and abs((L2-L)*D-(2*n+4-n*L*m)) <= 2e-11
              and gram_positive((m, L, R), (-2, -n*m, n-2)), "sample buckling hypotheses")
        ratio = L2/L
        check(ratio <= buck_bound+2e-12, "sample buckling bound")
        max_buck = max(max_buck, ratio)

        theta = 10**log_theta
        y = minimum_plate_y(n, theta)*(1+slack[2])
        g, G, S, R, T, G2 = plate_moments(n, theta, 10**rng.uniform(-2, 2),
                                          y, rng.random(), rng.random())
        check(g > 0 and S > 0 and 0 < G <= G2
              and R <= T+2e-12*max(1, T)
              and abs((G2-G)*S/g-(2*n+4)) <= 2e-9
              and gram_positive((1, G, R), (-2*g, -n, (n-2)*g))
              and gram_positive((g, S, G*S+4*g), (-n, (n-2)*g, 2*(n-T))),
              "sample plate hypotheses")
        ratio = G2/G
        check(ratio <= min(plate_bound, grid_plate_bound)+2e-12, "sample plate bound")
        max_plate = max(max_plate, ratio)

    return max_buck, buck_opt, max_plate, plate_opt, plate_bound-plate_opt


def main():
    try:
        print(f"Exact algebra: {algebra()} identities")
        print(f"All n >= 2: {all_dimensions()} positive polynomials and comparison reductions")
        print("Exact integrals (n=2,3,4): "+", ".join(str(integrals(n)) for n in (2, 3, 4)))
        expected = read_expected_table()
        check(set(expected) == set(DIMENSIONS), "README dimensions")
        print("n | Hile-Yeh B | Theorem 1 | Hile-Yeh P | Theorem 2 | best Y bound | best Y")
        for n in DIMENSIONS:
            row = table_row(n)
            print(f"{n} | "+" | ".join(map(decimal_grid, row)))
            check(row == expected[n], f"table mismatch for n={n}")
        sample_count = 20_000
        rng = Random(912743)
        print(f"Seeded samples: {sample_count:,} per problem and dimension")
        print("n | B sampled | B optimum | P sampled | P optimum | T2 minus P optimum")
        for n in (2, 3, 5):
            print(f"{n} | "+" | ".join(f"{v:.10f}" for v in sampling(n, rng, sample_count)))
        print("All independent checks passed.")
    except CheckFailure as failure:
        print(f"FAIL: {failure}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
