"""Rigorous enclosures of the critical simple-cubic lattice Green function.

G(x) = C_0(0, x; 1/6) = sum_n P(simple random walk is at x at time n).  We use
  G(0) = sqrt(6) / (32 pi^3) * Gamma(1/24) Gamma(5/24) Gamma(7/24) Gamma(11/24)
(Watson's integral in the closed form of Glasser and Zucker, PNAS 74 (1977) 1800), and for
x = (a, b, c) the potential kernel
  a(x) = G(0) - G(x) = int_0^inf e^{-t} [I_0(t/3)^3 - I_a(t/3) I_b(t/3) I_c(t/3)] dt,
whose integrand is nonnegative.  The integral over [0, T] is computed by Arb's rigorous
integration; the tail over [T, inf) lies in [0, |x|^2 pi^{7/2} / (64 sqrt 2) * (3/T)^{3/2}]
(README, "Green function").

    python3 green.py RMAX OUT.json
writes enclosures of G(a, b, c) for all a >= b >= c >= 0 with a + b + c <= RMAX, each as a
pair [lower, upper] of exact dyadic numbers written 'M*2^E'.
"""
import json
import sys

from flint import acb, arb, ctx

ctx.prec = 128
T = arb(10) ** 12


def g0():
    g = arb(1) / 24
    return (arb(6).sqrt() / (32 * arb.pi() ** 3)
            * g.gamma() * (5 * g).gamma() * (7 * g).gamma() * (11 * g).gamma())


def potential_kernel(a, b, c):
    if (a, b, c) == (0, 0, 0):
        return arb(0)

    def f(t, analytic):
        # e^{-t} I_0(t/3)^3 - e^{-t} I_a I_b I_c, with exponentially scaled Bessel functions
        s = t / 3
        e0 = s.bessel_i(0, scaled=True)
        return e0 ** 3 - s.bessel_i(a, scaled=True) * s.bessel_i(b, scaled=True) * s.bessel_i(c, scaled=True)

    edges = [0, 1] + [10 ** j for j in range(1, 13)]
    total = acb(0)
    for lo, hi in zip(edges, edges[1:]):
        total += acb.integral(f, lo, hi, rel_tol=arb(2) ** -80)
    head = total.real
    r2 = a * a + b * b + c * c
    tail_hi = r2 * arb.pi() ** arb("3.5") / (64 * arb(2).sqrt()) * (3 / T) ** arb("1.5")
    tail = arb(0).union(tail_hi.upper())
    return head + tail


def exact(x):
    """An exact arb (zero radius) as the string 'M*2^E'."""
    m, e = x.man_exp()
    return f"{m}*2^{e}"


def main():
    rmax, out = int(sys.argv[1]), sys.argv[2]
    G0 = g0()
    table = {}
    for a in range(rmax + 1):
        for b in range(a + 1):
            for c in range(b + 1):
                if a + b + c > rmax:
                    continue
                g = G0 - potential_kernel(a, b, c)
                table[f"{a},{b},{c}"] = [exact(g.lower()), exact(g.upper())]
    json.dump(table, open(out, "w"), indent=0)


if __name__ == "__main__":
    main()
