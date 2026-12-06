"""Exact finite checks for the polar kernel, its moments, and SU(2) support."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def signs(mask, n):
    return [1 if mask & (1 << i) else -1 for i in range(n)]


def kernels(a, base):
    # Evaluate at exp(u/denominator)=base.
    p, d = a.numerator, a.denominator
    s = 1 if p > 0 else -1
    raw = s * base**(-p) * (Q(1, 2) + sum(base**(s*d*h) for h in range(1, abs(p)//d + 1)))
    split = base**(d-p%d)/(base**d-1) - (1/(base**d-1)+Q(1, 2))*base**(-p)
    return raw, split


@lru_cache(None)
def moment(a, d, k, truncate=False):
    # Twice the k-th derivative, in units 1/d, of the raw finite sum.
    s = 1 if a > 0 else -1
    hmax = 0 if truncate else abs(a)//d
    return s*((-a)**k + 2*sum((s*h*d-a)**k for h in range(1, hmax+1)))


def bernoulli(x, p):
    values = [Q(1)]
    for j in range(1, p+1):
        values.append(-sum(comb(j+1,i)*b for i,b in enumerate(values))/(j+1))
    return sum(comb(p,j)*b*x**(p-j) for j,b in enumerate(values))/factorial(p)


def interval(points, d):
    # Reachable conjugacy angles in units 2*pi/d.
    lo = hi = 0
    for y in points:
        reflected = d//2-y
        lo, hi = max(0, lo-y, y-hi), d//2-max(0, lo-reflected, reflected-hi)
    return lo, hi


def signed_data(points):
    for mask in range(1 << len(points)):
        sig = signs(mask, len(points))
        yield sig, sum(i*x for i,x in zip(sig,points))


def top(points, d, truncate=False):
    inner = [i for i,x in enumerate(points) if 0 < 2*x < d]
    k = len(inner)-3
    total = sum(prod(sig[i] for i in inner)*moment(a,d,k,truncate)
                for sig,a in signed_data(points))
    return Q(total, (2 << (len(points)-len(inner)))*d**k*factorial(k))


def empty_checks(points, d):
    n = len(points)
    check(interval(points,d)[0] > 0, ("empty fixture", points))
    data = list(signed_data(points))
    check(all(a%d for _,a in data), ("wall", points))
    count = 0
    for mask in range(1 << n):
        indices = [i for i in range(n) if mask & (1 << i)]
        # The other factors contain sin(B*z), so only k <= len(indices)-2
        # can contribute through the constant of the quotient by sin(pi*z)^(n-2).
        for k in range(len(indices)-1):
            value = sum(prod(sig[i] for i in indices)*moment(a,d,k) for sig,a in data)
            check(value == 0, ("signed moment", points, indices, k))
            count += 1
    return count


def main():
    kernel_count = 0
    for p in range(-43,44):
        if p%12:
            for base in (Q(2),Q(2,3),Q(3,2)):
                a = Q(p,12)
                raw, split = kernels(a,base)
                check(raw == split, ("geometric series",a,base))
                altered = raw + (1 if p>0 else -1)*base**(-a.numerator)/2
                check(altered != split, ("incorrect endpoint",a))
                kernel_count += 1

    empty_count = sum(empty_checks(points,16) for points in (
        (7,1,1), (7,1,1,2), (7,1,1,1,1), (7,7,7,1,1),
        (8,8,7,1,1,1), (8,8,7,1,1,1,1), (8,8,8,8,7,1,1)))

    count = top_count = 0
    d = 10
    for n in range(3,7):
        for points in combinations_with_replacement(range(d//2+1),n):
            feasible = interval(points,d)[0] == 0
            odd_dist = min(sum(d//2-x if k & (1<<i) else x for i,x in enumerate(points))
                           for k in range(1,1<<n) if k.bit_count()%2)
            check(feasible == (odd_dist >= d//2), ("product criterion",points))
            count += 1
            data = list(signed_data(points))
            if any(a%d == 0 for _,a in data):
                continue
            inner = [x for x in points if 0 < 2*x < d]
            m, b = len(inner), points.count(d//2)
            if m < 3:
                check(not feasible, ("few noncentral entries",points))
                continue
            val = top(points,d)
            check(((-1)**(m+b)*val > 0) if feasible else val == 0, ("support",points,val))
            if m == 3:
                check(val == (-1)**(3+b)*2*int(feasible), ("triangle",points))
            if m == 4:
                l1,h1 = interval(inner[:2],d)
                l2,h2 = interval(inner[2:],d)
                if b%2:
                    l2,h2 = d//2-h2,d//2-l2
                check(val == (-1)**b*Q(2*max(0,min(h1,h2)-max(l1,l2)),d),
                      ("quadrilateral overlap",points))
            top_count += 1

    points = (4,)*5
    bsum = sum(prod(sig)*bernoulli(1-Q(a%16,16),3) for sig,a in signed_data(points))
    check(bsum == top(points,16) == Q(-1,4), "five equal noncentral fibers")
    check(top(points,16,True) != bsum, "discarding the nonzero integer shifts")
    check(top((7,1,1,1,1),16) == 0, "unrealizable noncentral label")
    check(interval((1,1,1),10)[0] == 0 and interval((5,1,1,1),10)[0] > 0,
          "changing the central holonomy changes feasibility")
    points = (4,4,4,4,4,2)
    bsum = sum(prod(sig)*bernoulli(1-Q(a%16,16),4) for sig,a in signed_data(points))
    check(bsum == top(points,16) == Q(11,192), "Euler-zero six-fiber cubic residue")
    check(top((7,1,1,1,1,1),16) == 0, "Euler-zero unrealizable label")
    normalized = (5,5,3)
    absorbed = (5,5,12)
    lo, hi = interval(normalized,30)
    check(lo == 0 and hi < 15, "normalized label reaches I and misses -I")
    check(interval(absorbed,30)[0] > 0, "absorbing odd base integer changes class target")
    check(top(normalized,30) == -2 and top(absorbed,30) == 0,
          "wrong presentation would retain an unsupported label")
    # Enumerate twice the half-integer labels of the same phase in both presentations.
    orders = (3, 3, 5)
    for base_integer, betas, sigmas, expected in (
        (-1, (1, 1, 1), (0, 0, 0), (1, 1, 1)),
        (0, (1, 1, -4), (0, 0, 1), (1, 1, 4)),
    ):
        matched = []
        for l in (0, 1):
            grids = [range((l*beta) % 2, order+1, 2) for order, beta in zip(orders, betas)]
            for twice in product(*grids):
                phase = -Q(base_integer*l*l, 4)
                translated = Q(l, 2)*(base_integer + sum(Q(b, a) for a,b in zip(orders, betas)))
                unshifted = Q(0)
                for a,b,sigma,h in zip(orders, betas, sigmas, twice):
                    # All three Bezout partners rho equal -1.
                    check(a*sigma+b == 1, "Bezout pair")
                    phase -= Q(h*h, 4*a) + Q(sigma*b*l*l, 4)
                    translated += Q(h-l*b, 2*a)
                    unshifted += Q(h, 2*a)
                check(translated - unshifted == Q(l*base_integer, 2), "translated kernel")
                if phase % 1 == Q(1, 30):
                    matched.append((l, twice))
        check(matched == [(1, expected)], "unique polar label at phase 1/30")
    wall = (1,1,2)
    shifted = (1,1,3)
    check(any(a == 0 for _,a in signed_data(wall)) and interval(wall,10)[1] < 5,
          "signed wall at the wrong central target")
    check(all(a%10 for _,a in signed_data(shifted)) and interval(shifted,10)[0] > 0
          and top(shifted,10) == 0, "absorbed wall control")
    print(f"PASS: {kernel_count} kernel identities with endpoint controls, {empty_count} empty-chamber moments,")
    print(f"{count} exact class products, {top_count} regular leading coefficients, and worked examples.")


if __name__ == "__main__":
    main()
