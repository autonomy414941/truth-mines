"""Rigorous enclosures of the critical simple random walk Green function on Z^d, d >= 3.

G(x) = sum_n P(simple random walk is at x at time n).  The continuous-time walk with unit jump
rate gives
  G(x) = int_0^inf e^{-t} prod_i I_{x_i}(t/d) dt.
For d = 3 we use
  G(0) = sqrt(6) / (32 pi^3) * Gamma(1/24) Gamma(5/24) Gamma(7/24) Gamma(11/24)
(Watson's integral; Glasser and Zucker, PNAS 74 (1977) 1800, as corrected in Zucker,
J. Stat. Phys. 145 (2011) 591, (3.6)), and for
x != 0 the potential kernel G(0) - G(x), whose integrand e^{-t} [I_0^3 - I_a I_b I_c] is
nonnegative; its tail over [T, inf) lies in [0, |x|^2 pi^{7/2} / (64 sqrt 2) * (3/T)^{3/2}].
For d >= 4 we integrate G(x) directly; the tail lies in
[0, (pi d / 8)^{d/2} T^{1 - d/2} / (d/2 - 1)] (README, "Green function").  Arb integrates
over [0, T] rigorously.

    python3 green.py D RMAX OUT.json
writes enclosures of G(x) for all x with x_1 >= ... >= x_d >= 0 and x_1 + ... + x_d <= RMAX,
each as a pair [lower, upper] of exact dyadic numbers written 'M*2^E'.
"""
import itertools
import json
import sys

from flint import acb, arb, ctx

ctx.prec = 128
CUTOFF = {3: 12, 4: 20, 5: 14, 6: 10}  # T = 10^CUTOFF[d]


def g0_cubic():
    g = arb(1) / 24
    return (arb(6).sqrt() / (32 * arb.pi() ** 3)
            * g.gamma() * (5 * g).gamma() * (7 * g).gamma() * (11 * g).gamma())


def integral(f, top):
    edges = [0, 1] + [10 ** j for j in range(1, top + 1)]
    total = acb(0)
    for lo, hi in zip(edges, edges[1:]):
        total += acb.integral(f, lo, hi, rel_tol=arb(2) ** -80)
    return total.real


def potential_kernel_cubic(x):
    if not any(x):
        return arb(0)
    a, b, c = x

    def f(t, analytic):
        # e^{-t} I_0(t/3)^3 - e^{-t} I_a I_b I_c, with exponentially scaled Bessel functions
        s = t / 3
        e0 = s.bessel_i(0, scaled=True)
        return e0 ** 3 - s.bessel_i(a, scaled=True) * s.bessel_i(b, scaled=True) * s.bessel_i(c, scaled=True)

    T = arb(10) ** CUTOFF[3]
    tail_hi = (a * a + b * b + c * c) * arb.pi() ** arb("3.5") / (64 * arb(2).sqrt()) * (3 / T) ** arb("1.5")
    return integral(f, CUTOFF[3]) + arb(0).union(tail_hi.upper())


def green_direct(x):
    d = len(x)

    def f(t, analytic):
        s = t / d
        out = acb(1)
        for n in x:
            out *= s.bessel_i(n, scaled=True)
        return out

    T = arb(10) ** CUTOFF[d]
    tail_hi = (arb.pi() * d / 8) ** (arb(d) / 2) * T ** (1 - arb(d) / 2) / (arb(d) / 2 - 1)
    return integral(f, CUTOFF[d]) + arb(0).union(tail_hi.upper())


def exact(x):
    """An exact arb (zero radius) as the string 'M*2^E'."""
    m, e = x.man_exp()
    return f"{m}*2^{e}"


def main():
    d, rmax, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    if d not in CUTOFF:
        raise SystemExit(f"d must be one of {sorted(CUTOFF)}")
    G0 = g0_cubic() if d == 3 else None
    table = {}
    for x in itertools.product(range(rmax + 1), repeat=d):
        if list(x) != sorted(x, reverse=True) or sum(x) > rmax:
            continue
        g = G0 - potential_kernel_cubic(x) if d == 3 else green_direct(x)
        table[",".join(map(str, x))] = [exact(g.lower()), exact(g.upper())]
    json.dump(table, open(out, "w"), indent=0)


if __name__ == "__main__":
    main()
