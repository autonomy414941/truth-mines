"""Arb translation of the independent past-area and tail-integral derivation."""
import argparse

from flint import arb, ctx


def area(i, j, b):
    # r=i/n, w=b*j/n <= b. The last eligible past time is 1-w/b.
    if j <= i:
        return arb(0)
    return b*(arb(j-i)/i - (arb(j)/i).log())


def primitives(i, j, n, b):
    # q=1/r. Integrate m(z), m(z)G(z) up to w<=b.
    mass = area(i, j, b)
    if j <= i:
        return mass, arb(0)
    q = arb(n)/i
    w, a = b*j/n, b*i/n
    first = arb(0)
    if 11*i < 10*n:
        u = w if 11*j <= 10*n else arb(2)
        first = (u-a)*(q*(1-(u+a)/6)+b/3) - b*(u/a).log()
    second = arb(0)
    if 11*j > 10*n:
        v = a if 11*i >= 10*n else arb(2)
        second = arb(4)/3*(w-v)/(v*w)*(q-b*(v+w)/(2*v*w))
    return mass, first+second


def decrease(A, alpha, beta, mu, nu, cap, adaptive=False):
    # Prefix sums of both the mass and the (unconditional truncated) moment.
    pl = (-nu).exp()
    mass = []
    loss = []
    f, m = arb(0), arb(0)
    def count_limit(rate):
        if not adaptive:
            return cap
        # Every finite cut gives a minorant. This proposal only saves time.
        mean = max(0., float(rate))
        return min(cap, int(mean + 7 * mean**0.5 + 10))
    l_limit = count_limit(nu)
    for l in range(l_limit):
        f += pl
        m += l*pl
        mass.append(f)
        loss.append(m)
        pl = pl*nu/(l+1)
    out = arb(0)
    pk = (-mu).exp()
    for k in range(count_limit(mu)):
        c = A+alpha*k
        if c > 0:
            ell = min(l_limit-1, max(0, int(float(c/beta))))
            term = c*mass[ell]-beta*loss[ell]
            if term > 0:
                out += pk*term
        pk = pk*mu/(k+1)
    return out


def psi_integral(j, n, b):
    y = b*j/n
    if 11*j <= 10*n:
        return 2*y*y/3-y
    return y*y/2+4/(3*y)-2


def verify(n, cap=40, average=False):
    if n < 16 or cap < 1:
        raise ValueError("expected at least 16 grid cells and a positive count cap")
    b = arb(11)/5
    total = arb(0)
    first_i = (n+79)//80 if average else (n+15)//16
    first_j = n//3 if average else n//2
    psi = [psi_integral(j, n, b) for j in range(n+1)] if average else []
    for i in range(first_i, n):
        q = arb(n)/i
        r0, r1 = arb(i)/n, arb(i+1)/n
        measure = (r1**b-r0**b)/n
        if average:
            q_mean = b*(r1**(b-1)-r0**(b-1))/((b-1)*(r1**b-r0**b))
        mb, nb = primitives(i, n, n, b)
        m4 = mb+(4-b)*(q-1)
        n4 = nb+arb(4)/3*(q-1)*(1/b-arb(1)/4)
        for j in range(first_j, n):
            y = b*j/n
            h = 1-y/3 if 11*j <= 10*n else arb(4)/(3*y*y)
            A = 1+y-arb(7)/3-h-(q-1)/3
            if average:
                A = (psi[j+1]-psi[j])*n/b-1-q_mean/3
            may, nay = primitives(i, j, n, b)
            mu, nu = area(i+1, j, b), m4-may
            alpha = 1-nay/may if j > i else arb(0)
            beta = (n4-nay)/nu
            if not beta > 0:
                raise ArithmeticError("upper-band average must be positive")
            total += measure*decrease(A, alpha, beta, mu, nu, cap, adaptive=average)
    return arb(1133)/480-total


if __name__ == "__main__":
    ctx.prec = 110
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=2048)
    parser.add_argument("--average", action="store_true",
                        help="integrate the conditional risk offset over each whole cell")
    args = parser.parse_args()
    n = args.cells
    risk = verify(n, 256 if args.average else 40, args.average)
    print(n, risk)
    if args.average and n == 1024 and not risk < arb(2317845)/10**6:
        raise ArithmeticError("averaged policy bound failed")
    if not args.average and n == 2048 and not risk < arb(2318325)/10**6:
        raise ArithmeticError("policy bound failed")
