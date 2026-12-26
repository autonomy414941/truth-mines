"""Rigorous Archimedean witness for failure of the boundary pole criterion.

All analytic inequalities and the reduction to these five values are in README.md.
No floating-point or database input. The precision is fixed and any interval
overlapping a decision threshold fails closed.
"""
from argparse import ArgumentParser
from math import isqrt
from flint import arb, ctx, fmpz, fmpz_poly


def check(truth, msg):
    if not truth:
        raise ArithmeticError(msg)


def newform(limit):
    """Return f(q)/q for the normalized level-11 newform modulo q^limit."""
    bound = isqrt(limit) + 1
    basic = [0] * limit
    for j in range(-bound, bound + 1):
        k = j * (3 * j - 1) // 2
        if k < limit:
            basic[k] = 1 if j % 2 == 0 else -1
    e = fmpz_poly(basic)
    h = fmpz_poly([basic[j // 11] if j % 11 == 0 else 0 for j in range(limit)])
    a = e.mul_low(h, limit)
    return a.mul_low(a, limit)


def abelian(a, d, order):
    """L(1) or L'(1) according to the sign, for the primitive real twist."""
    check(d % 4 == 1 and d in (1, 5, 41, 205), "invalid discriminant")
    check(fmpz(d).jacobi(11) == (-1)**order, "wrong parity")
    lam = 2 * arb.pi() / (arb(11).sqrt() * d)
    cutoff = 3000
    check(cutoff < len(a) and lam * cutoff > 1, "short twist series")
    val = arb(0)
    for n in range(1, cutoff + 1):
        coeff = int(a[n - 1]) * int(fmpz(n).jacobi(d))
        if coeff:
            x = lam * n
            weight = x.expint(1) if order else (-x).exp()
            val += weight * coeff / n
    err = 4 * (-lam * (cutoff + 1)).exp() / (1 - (-lam).exp())
    lo, hi = 2 * val - err, 2 * val + err
    check(lo > 0, "failed central twist bound")
    print(f"d={d} order={order} lower={lo} upper={hi}")


def half_trace(p):
    """For p away from 5 and 41, the trace of the degree-two character divided by two."""
    if p == 2 or fmpz(5).jacobi(p) < 0 or fmpz(41).jacobi(p) < 0:
        return 0
    a = int(fmpz(5).sqrtmod(p))
    b = int(fmpz(41).sqrtmod(p))
    check((a*a - 5) % p == (b*b - 41) % p == 0, "bad square root")
    v = int(fmpz((5 + a) * (41 + a*b)).jacobi(p))
    check(v in (-1, 1), "singular direction")
    return v


def tensor_series(limit, a):
    """Dirichlet coefficients of the tensor product by local reciprocal expansion."""
    coeff = [0] * (limit + 1)
    coeff[1] = 1
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, limit + 1):
        if not sieve[p]:
            continue
        if p*p <= limit:
            sieve[p*p::p] = bytes(limit // p - p + 1)
        if p in (5, 41):
            continue
        r = half_trace(p)
        if r == 0 and p*p > limit:
            continue
        u = int(a[p - 1])
        b = 0 if p == 11 else p
        if r:
            poly = [-2*r*u, u*u + 2*b, -2*r*u*b, b*b]
        else:
            poly = [0, u*u - 2*b, 0, b*b]
        local = [1]
        q = p
        while q <= limit:
            value = -sum(x*y for x, y in zip(poly, reversed(local)))
            local.append(value)
            if value:
                for m in range(1, limit // q + 1):
                    if coeff[m] and m % p:
                        coeff[m*q] = coeff[m] * value
            q *= p
    return coeff


def faithful(a, limit, claimed_lower):
    coeff = tensor_series(limit, a)
    k = 4 * arb.pi() / (205 * arb(11).sqrt())
    decay = k * (arb(7)/8).sqrt()
    check(decay * arb(limit).sqrt() > 2, "tail monotonicity")
    head = arb(0)
    middle = arb(0)
    for n, y in enumerate(coeff):
        if not y:
            continue
        root = arb(n).sqrt()
        if n <= 250000:
            z = k * root
            head += z * z.bessel_k(1) * y / n
        else:
            middle += (-decay * root).exp() * abs(y) / n
    head *= 2
    middle *= 16
    tail = 16 * 81 * limit * (-decay * arb(limit).sqrt()).exp()
    lo, hi = head - middle - tail, head + middle + tail
    print(f"head={head} middle<={middle} tail<={tail}")
    print(f"faithful lower={lo} upper={hi}")
    check(claimed_lower >= 2 and lo > claimed_lower, "invalid tensor lower bound")


def main():
    parser = ArgumentParser()
    parser.add_argument("--tensor-lower", type=int, default=2)
    parser.add_argument("--order41", type=int, choices=(0, 1), default=1)
    opts = parser.parse_args()
    ctx.prec = 96
    limit = 2000000
    a = newform(limit)
    check(len(a) > limit - 100 and a[0] == a[10] == 1, "newform truncation")
    for d, order in [(1, 0), (5, 0), (41, opts.order41), (205, 1)]:
        abelian(a, d, order)
    faithful(a, limit, opts.tensor_lower)
    print("All four linear factors and the degree-four tensor certified.")


if __name__ == "__main__":
    main()
