"""Standard-library rational certificate for the quartic entropy budget."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ln_bounds(x):
    """Enclose ln(x) for 1 <= x <= 2 by the positive atanh series."""
    require(1 <= x <= 2, 'atanh argument outside its certified range')
    u = (x - 1) / (x + 1)
    terms = 17
    lo = 2 * sum(u ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    return lo, lo + 2 * u ** (2 * terms + 1) / ((2 * terms + 1) * (1 - u*u))


@lru_cache(None)
def log_bounds(x):
    require(x > 0, 'log argument must be positive')
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    shift = 0
    while x >= 2:
        x /= 2
        shift += 1
    lo, hi = ln_bounds(x)
    d_lo, d_hi = ln_bounds(F(2))
    return shift + lo/d_hi, shift + hi/d_lo


def up(x):
    return log_bounds(x)[1]


def down(x):
    return log_bounds(x)[0]


def entropy(*p):
    require(sum(p) == 1 and all(x >= 0 for x in p), 'invalid entropy law')
    return sum(x * up(1/x) for x in p if x)


def h(p):
    return entropy(p, 1-p)


def cross(p, q):
    return sum(x * up(1/y) for x, y in zip(p, q) if x)


p = F(1, 8)
lam = F(2399,10000)
one = 1-lam
target = F(468,125)
a_hi = h(p)
a_lo = p*down(1/p)+(1-p)*down(1/(1-p))
b = entropy(F(13,16), *[F(1,16)]*3)


def c(k, u, v, counts):
    return ((1-p)*up(1/u) + k*(F(1,4)-p/2)*up(1/v)
            + p*sum(w*up(1/(1-u*v**j)) for j,w in enumerate(counts))/2**k)


c1 = c(1, F(11,12), F(9,11), (1,1))
c2 = c(2, F(379,400), F(337,400), (1,2,1))
c3 = c(3, F(969,1000), F(108,125), (1,3,3,1))
pts = {
    "ordinary coordinates": h(F(3,16))/F(3,16),
    "singleton t0": one*a_hi/p,
    "singleton t1": (one*c1 + lam*F(1,4))/p,
    "singleton t3 with a lower-influence probe":
        (c3-(F(1,4)-F(99,400))*down(F(125,108)))/p,
    "isolated pair": (one*b+lam*F(1,2))/(2*p),
    "pair t<=2 with medium neighbor": (
        one*(b-a_lo+c1)+lam*entropy(F(5,8), *[F(1,8)]*3)/2)/(2*p),
    "rank two component": entropy(F(25,32), *[F(1,32)]*7)/(3*p),
    "rank three component": entropy(F(49,64), *[F(1,64)]*15)/(4*p),
    "rank one >=4": (h(F(1,4))+1)/(4*p),
}
active0 = (F(13,16),)+(F(1,16),)*3+(F(0),)*4
active1 = (F(3,4),)+(F(0),)*3+(F(1,16),)*4
activehalf = tuple((a+b)/2 for a,b in zip(active0,active1))
pts["rank one three vertices"] = max(entropy(*a) for a in (active0,active1,activehalf))/(3*p)

def verify_affine_flat_incidence():
    # F2^4: all affine codimension-two flats and affine hyperplanes.
    planes = {(1<<x)|(1<<(x^a))|(1<<(x^b))|(1<<(x^a^b))
              for x in range(16) for a in range(1,16) for b in range(a+1,16)}
    hyperplanes = {sum(1<<x for x in range(16) if (x&a).bit_count()%2 == p0)
                   for a in range(1,16) for p0 in (0,1)}
    require(len(planes) == 140 and len(hyperplanes) == 30, 'flat enumeration mismatch')
    count = maximum = 0
    for u in range(1<<16):
        if u.bit_count()>8 or any(u & a == u for a in hyperplanes):
            continue
        count += 1
        maximum = max(maximum, sum((u & a)==a for a in planes))
    require(count == 33896 and maximum == 7, 'unexpected incidence bound')
    print(f'Affine incidence: {count} candidate unions, maximum {maximum} flats.')


verify_affine_flat_incidence()
host_min = F(99,400)
host_rate = h(host_min)/host_min
ratio = 21*p/host_min
pts["three-medium residual plus its host"] = (ratio*c3/p + host_rate)/(1+ratio)
pts["three-medium common hyperplane"] = (F(1,17) + h(F(1,4))/2)/p
# Common codimension-two flat, at least four singleton labels.
pts["three-medium repeated flat"] = max(
    entropy(F(49,64), *[F(1,64)]*15)/(4*p),
    (h(F(1,4))+F(3,4))/(4*p))

def high_reference(t):
    z = (t-p/2)/(1-p)
    lower = p+(1-p)*(z*down(1/z)+(1-z)*down(1/(1-z)))
    upper = p+(1-p)*h(z)
    require(t*up((1-z)/z) <= lower, 'high conditional tangent check failed')
    return upper/t

B0 = high_reference(F(1,4))
tau = F(9,32)
exceptional = F(17,64)
B_exceptional = high_reference(exceptional)
eta = F(823,2500)
def partner(v):
    b, c = v-p/2, 1-v-p/2
    a = F(1,4)-p/2
    return 4*(p+b*h(a/(2*b))+c*h(a/(2*c)))

def h_lower(x):
    return x*down(1/x)+(1-x)*down(1/(1-x))

b0, c0, a0 = F(3,16), F(11,16), F(3,16)
require(up(F(11,3)) <
        4*(p+b0*h_lower(a0/(2*b0))+c0*h_lower(a0/(2*c0))),
        'conditional partner tangent check failed')
B_eta = max((1+lam)*high_reference(eta), h(eta)/eta)
require(B0 > 2, 'invalid crossover')
require((1+lam)*B0 >= B_eta, 'shared budget increasing-side slope failed')
require(2*(1+lam) <= (1+lam)/eta+B_eta, 'shared budget decreasing-side slope failed')
x_cross = 1/(eta*(B0-2))
pts["far high coordinates not in gate budget"] = max((1+lam)*high_reference(tau),h(F(1,4))/F(1,4))
pts["near high external partner"] = (1+lam)*partner(eta)
pts["near high internal partner"] = (1+lam)*(B0+partner(tau))/2
pts["near/far high shared budget"] = ((1+lam)*B0*x_cross+B_eta)/(1+x_cross)
pts["exceptional high nonpivot"] = B_exceptional

# Pay only the possible excess of a nonpaired exceptional pivot from its
# matched activation row. The high-coordinate target share is paid separately.
excess = max(F(0), exceptional*((1+lam)*B_exceptional-target))
for key, count, low_mass in (
    ("singleton t0",3,p), ("singleton t1",2,p),
    ("isolated pair",2,2*p), ("pair t<=2 with medium neighbor",2,2*p),
    ("rank two component",1,3*p), ("rank one >=4",2,4*p)):
    pts[key+" with exceptional pivots"] = pts[key]+count*excess/low_mass
pts["rank one three vertices with exceptional pivots"] = (
    one*pts["rank one three vertices"] + (lam*F(5,4)+2*excess)/(3*p))

# Joint singleton cross-entropy certificate. Alpha and beta are nonnegative
# free dual levels bounded separately; gamma handles the first-moment budget.
q2 = F(853,12500)
q = (F(1,2)+q2, F(3,8)-2*q2, q2)
r = ((F(3,8)-q2)/3, 2*(F(3,8)-q2)/3, q2)
w = (F(1,32), F(1,16), F(1,32))
# To avoid selecting a noncertified slope, use the interval midpoint of c[1]-c[0].
gamma_lo = one*(down(1+w[1]/q[1])-up(1+w[0]/q[0]))
gamma_hi = one*(up(1+w[1]/q[1])-down(1+w[0]/q[0]))
gamma = (gamma_lo+gamma_hi)/2
require(gamma >= 0, 'negative moment multiplier')
c0 = [one*up(1+x/y) for x,y in zip(w,q)]
d0 = [v+lam*up(1+x/y) for v,x,y in zip(c0,w,r)]
alpha = max(x-j*gamma for j,x in enumerate(d0))
beta = max(x-j*gamma for j,x in enumerate(c0))
fix = sum(x*(one*up(1+y/x)+lam*up(1+z/x)) for x,y,z in zip(w,q,r))
pts["coupled singleton t2"] = (fix+F(3,8)*alpha+F(1,2)*beta+F(3,8)*gamma)/p
# Critical rank-two singleton matched to an exceptional high pivot.
# Enumerate the 128 possible three-bit minus sections with the point sign
# normalized at the origin. Integer counts are scaled by 64.
Q = tuple(map(F,(".566701",".241599",".066700")))
R = tuple(map(F,(".241004",".102746",".031250")))
U = tuple(map(F,(".231968",".231969",".234255")))
V = tuple(map(F,(".455312",".543396",".638075")))
g,n = F(".254488"), F("2.136592")
cost_q = [one*up(1+x/y)+(1+lam)*up(1/(1-u))+lam*up(1/(1-v)) for x,y,u,v in zip(w,Q,U,V)]
cost_r = [lam*(up(1+x/y)+up((1-v)/v)) for x,y,v in zip(w,R,V)]
cost_b = [(1+lam)*up((1-u)/u) for u in U]
fix_pair = (1+lam)*p-lam+sum(x*(one*up(1+y/x)+lam*up(1+r/x)+lam*up(1/v)) for x,y,r,v in zip(w,Q,R,V))
fiber_costs = []
for tail in product((1,-1),repeat=7):
    section = (1,)+tail
    rr, qq, bb = [0]*3, [0]*3, [0]*3
    for k in range(4):
        a,b = (sum(section[x+4*j]*(-1)**((x&k).bit_count()) for x in range(4))-(j==0)
               for j in (0,1))
        i = k.bit_count()
        rr[i] += 2*a*a
        qq[i] += 2*(a*a+b*b)
        bb[i] += (a-b)**2
    fiber_costs.append(sum(qq[i]*(cost_q[i]-g*i)+rr[i]*cost_r[i]
                           +bb[i]*(cost_b[i]-n) for i in range(3))/64)
pts["singleton t2 matched exceptional pivot"] = (
    fix_pair+max(fiber_costs)+g*F(3,8)+n*F(13,64))/(p+exceptional)
for label, value in pts.items():
    require(value < target, f'{label} exceeds target: {float(value)}')
    print(f"{label}: {float(value):.9f}")
print("All rational interval upper endpoints are below 3.744.")

c2_u, c2_v = F(379,400), F(337,400)
terms = (1,2,1)
old_a_lo = ((1-p)*down(1/c2_u) + 2*(F(1,4)-p/2)*down(1/c2_v)
            + p*sum(w*down(1/(1-c2_u*c2_v**j))
                    for j,w in enumerate(terms))/4)
old_b_lo = F(1,2)*(F(1,4)*down(F(4))+F(3,4)*down(F(4,3)))
old_lo = (one*old_a_lo+lam*old_b_lo)/p
old_hi = (one*c2+lam*h(F(1,4))/2)/p
require(old_lo > pts['coupled singleton t2'], 'coupling does not strictly improve old row')
print(f'Uncoupled t2 interval: [{float(old_lo):.9f}, {float(old_hi):.9f}].')
