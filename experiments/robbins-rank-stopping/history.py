"""One-veto upper bound with two observed counts, in Arb ball arithmetic."""
import argparse
from flint import arb, ctx


def mark_integrals(i, j, n, b):
    """Mass and integral of h, from zero to (11/5)*j/n at r=i/n.

    j=None requests the entire interval [0,4]. Integer knots use 1/(5n).
    """
    r = arb(i)/n
    end = 20*n if j is None else 11*j
    left = 11*i
    mass, cost = arb(0), arb(0)
    for right in sorted({min(end, 10*n), min(end, 11*n), end}):
        if right <= left:
            continue
        a, z = arb(left)/(5*n), arb(right)/(5*n)
        slope, coeff = (1/r, b) if right <= 11*n else (1/r-1, arb(0))
        delta = z-a
        count = slope*delta - coeff*(z/a).log()
        mass += count
        if right <= 10*n:
            cost += count - slope*delta*(z+a)/6 + coeff*delta/3
        else:
            cost += arb(4)/3*(slope*delta/(a*z) - coeff*delta*(z+a)/(2*(a*z)**2))
        left = right
    return mass, cost


def poisson_gain(base, plus, minus, mu, nu, cap):
    """A positive-part minorant using truncated Poisson events for both counts."""
    cdf, running, p = [], arb(0), (-nu).exp()
    for ell in range(cap):
        running += p
        cdf.append(running)
        p *= nu/(ell+1)
    total, p = arb(0), (-mu).exp()
    for k in range(cap):
        a = base + plus*k
        if a > 0:
            # Any index works in E[D 1{L<=index}] <= E[D_+].
            j = cap-1 if not minus > 0 else min(cap-1, max(0, int(float(a/minus))))
            saving = a*cdf[j]
            if j:
                saving -= minus*nu*cdf[j-1]
            if saving > 0:
                total += p*saving
        p *= mu/(k+1)
    return total


def bound(n, cap=40):
    if n < 16 or cap < 1:
        raise ValueError("choose at least 16 cells and a positive count cap")
    b = arb(11)/5
    fresh = arb(7)/3
    total = arb(0)
    for i in range((n+15)//16, n):
        r = arb(i)/n
        density = r**(b-1)
        tail = (1/r-1)/3
        mq, hq = mark_integrals(i, None, n, b)
        for j in range(n//2, n):
            y = b*j/n
            h = 1-y/3 if 11*j <= 10*n else 4/(3*y*y)
            base = 1+y-fresh-h-tail
            m, cost = mark_integrals(i, j, n, b)
            nu = mq-m
            # The conditional mean over an empty band is immaterial. At the
            # left endpoint r<1 and y<b<4 the upper band's mass is positive.
            if not nu > 0:
                raise ArithmeticError("upper band has no positive mass")
            minus = (hq-cost)/nu
            mu, plus = arb(0), arb(0)
            if j > i+1:
                mu, _ = mark_integrals(i+1, j, n, b)
                plus = 1-cost/m
            total += b*density*poisson_gain(base, plus, minus, mu, nu, cap)/n**2
    return 1+b/2+1/(b*b-1) - total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=2048)
    args = parser.parse_args()
    ctx.prec = 100
    upper = bound(args.cells)
    print(f"{args.cells} cells per axis: risk at most {upper}", flush=True)
    if args.cells >= 2048 and not upper < arb(2318349)/10**6:
        raise ArithmeticError("fine-grid bound failed")
    if args.cells == 512 and not upper < arb(2319192542)/10**9:
        raise ArithmeticError("512-cell reference bound failed")
    if args.cells >= 512 and not upper < arb(232)/100:
        raise ArithmeticError("risk must be below 2.320")
