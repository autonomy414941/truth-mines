"""Rigorous lower Riemann sum for the saving from one optional veto."""
from flint import arb, ctx

ctx.prec = 100


def mean_count(r, y):
    """Requires y > 2r."""
    return y / r - 2 - 2 * (y / (2*r)).log()


def upper_rank(n=96):
    gain = arb(0)
    for i in range((n+7)//8, n):
        a, b = arb(i)/n, arb(i+1)/n
        for j in range(n//2, n):
            c = arb(2*j)/n
            z = arb(2*max(i, j))/n
            past_tail = ((2-z-(4-z*z)/6)/a - 2*(2/z).log()
                         + 2*(2-z)/3 + 2*(1/a-1)/3)
            base = (4*c-7)/3 - past_tail
            mu, slope = arb(0), arb(0)
            if j > i+1:
                mu = mean_count(b, c)
                slope = (c-2*a)**2/(6*a*mean_count(a, c))
            prob = (-mu).exp()
            for k in range(40):
                decrease = base + k*slope
                if decrease > 0:
                    gain += 2*a/n**2 * prob * decrease
                prob *= mu/(k+1)
    return arb(7)/3 - gain


if __name__ == "__main__":
    upper = upper_rank()
    if not upper < arb(2325)/1000:
        raise ArithmeticError("one-veto upper bound did not clear the gate")
    print("Upper bound on one-veto risk (with outward rounding):", upper)
