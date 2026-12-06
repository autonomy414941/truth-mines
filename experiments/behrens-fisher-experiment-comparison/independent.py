#!/usr/bin/env python3
"""Independent check of the claim: the deficiency of the noncentral Student experiment
with k degrees of freedom relative to l > k equals TV(D_k, D_l), D_m = chi_m / sqrt(m).

Part 1 certifies TV(D_2, D_4) and TV(D_4, D_8) with exact rational enclosures.
D_m^2 = chi_m^2 / m ~ Gamma(shape m/2, rate m/2), and TV does not change under the
monotone map D -> D^2. For Gamma(a, ra) vs Gamma(b, rb) with integer shapes a < b, the
density ratio is C x^(b-a) exp(-(rb-ra) x). Its logarithm is concave, so {f_Y > f_X} is an
interval (x1, x2), with x2 = inf when rb <= ra. Then TV = H(x2) - H(x1), where
H = F_Y - F_X; these are the extreme values of H. Each crossing is bracketed by
evaluating the sign of the ratio with certified bounds. H uses the closed-form Gamma CDF
for integer shapes. Every quantity is a rational number rounded outward.

Part 2 is a finite analogue of the minimax location reduction on the cyclic group Z_6.
The lower bound comes from averaging over the group and a common concentration set. The
upper bound comes from an exhaustive search over all 6^6 deterministic maps, plus an exhaustive check
that relabeling-averaging never makes a kernel worse.
"""
import itertools
import math
from fractions import Fraction as Fr

GRID = 1 << 256            # outward-rounding grid
TERMS = 56                 # Taylor terms for exp on [0, 1/2]
BRACKET = Fr(1, 1 << 120)  # final width of crossing brackets


def dn(q):
    return Fr(math.floor(q * GRID), GRID)


def up(q):
    return Fr(math.ceil(q * GRID), GRID)


def exp_iv(x):
    """Rational (lo, hi) with lo <= exp(x) <= hi."""
    x = Fr(x)
    if x < 0:
        lo, hi = exp_iv(-x)
        return dn(1 / hi), up(1 / lo)
    m = 0
    while x > Fr(2 ** m, 2):
        m += 1
    y = x / 2 ** m                                   # 0 <= y <= 1/2
    tlo = thi = slo = shi = Fr(1)
    for j in range(1, TERMS + 1):
        tlo, thi = dn(tlo * y / j), up(thi * y / j)
        slo, shi = slo + tlo, shi + thi
    shi = up(shi + 2 * thi * y / (TERMS + 1))       # Taylor tail bound for y <= 1/2
    for _ in range(m):
        slo, shi = dn(slo * slo), up(shi * shi)
    return slo, shi


class Gamma:
    """Integer shape n, rational rate r: density r^n x^(n-1) exp(-r x) / (n-1)!."""

    def __init__(self, n, r):
        self.n, self.r = n, Fr(r)

    def sf(self, x):
        """Enclosure of P(X > x) = exp(-r x) sum_{j<n} (r x)^j / j!."""
        y = self.r * x
        poly = sum(y ** j / math.factorial(j) for j in range(self.n))
        lo, hi = exp_iv(-y)
        return dn(lo * poly), up(hi * poly)

    def peak(self):
        """Upper bound of the density: its value at the mode (n-1)/r, using exp(-(n-1)) <= 1."""
        return self.r * Fr((self.n - 1) ** (self.n - 1), math.factorial(self.n - 1))


def law(k, rate=None):
    """D_k^2 = chi_k^2 / k ~ Gamma(k/2, rate k/2) for even k; `rate` overrides it for controls."""
    return Gamma(k // 2, Fr(k, 2) if rate is None else rate)


def ratio_const(X, Y):
    return Y.r ** Y.n * math.factorial(X.n - 1) / (X.r ** X.n * math.factorial(Y.n - 1))


def ratio_sign(X, Y, x):
    """Certified sign of f_Y(x)/f_X(x) - 1, or 0 when undecided."""
    c = ratio_const(X, Y) * x ** (Y.n - X.n)
    lo, hi = exp_iv((X.r - Y.r) * x)
    return 1 if c * lo > 1 else -1 if c * hi < 1 else 0


def bisect(sign, lo, hi):
    """Shrink a bracket whose ends have certified opposite signs around its unique crossing."""
    s_lo = sign(lo)
    if abs(s_lo) != 1 or sign(hi) != -s_lo:
        raise ValueError("crossing needs opposite certified signs")
    while hi - lo > BRACKET:
        mid = (lo + hi) / 2
        s = sign(mid)
        if s == 0:
            break
        lo, hi = (mid, hi) if s == s_lo else (lo, mid)
    return lo, hi


def crossings(X, Y):
    """Brackets of the zeros of the concave function log(f_Y/f_X), assuming X.n < Y.n."""
    sign = lambda x: ratio_sign(X, Y, x)
    if Y.r > X.r:                                   # two crossings, one on each side of the maximiser
        top = Fr(Y.n - X.n) / (Y.r - X.r)
        lo, hi = top / 2, top * 2
        while sign(lo) != -1:
            lo /= 2
        while sign(hi) != -1:
            hi *= 2
        return [bisect(sign, lo, top), bisect(sign, top, hi)]
    lo = hi = Fr(1)                                 # increasing ratio: one crossing
    while sign(lo) != -1:
        lo /= 2
    while sign(hi) != 1:
        hi *= 2
    return [bisect(sign, lo, hi)]


def distances(X, Y):
    """Enclosures of the TV and Kolmogorov distances, and the crossing brackets."""
    br = crossings(X, Y)
    M = Y.peak()                                    # on (x1, x2): 0 < f_Y - f_X < f_Y <= M

    def H(x):                                       # F_Y(x) - F_X(x) = sf_X(x) - sf_Y(x)
        a, b = X.sf(x), Y.sf(x)
        return a[0] - b[1], a[1] - b[0]

    (l1, u1), h = br[0], H(br[0][1])
    low = (-h[1], -h[0] + (u1 - l1) * M)            # encloses -H(x1) = -min H
    high = (Fr(0), Fr(0))                           # H(inf) = 0 when there is no x2
    if len(br) == 2:
        (l2, u2), g = br[1], H(br[1][0])
        high = (g[0], g[1] + (u2 - l2) * M)         # encloses H(x2) = max H
    tv = (low[0] + high[0], low[1] + high[1])
    ks = (max(low[0], high[0]), max(low[1], high[1]))
    return tv, ks, br


def dec(q, d=30, rnd=math.floor):
    """The exact decimal fraction rnd(q * 10^d) / 10^d, as a string."""
    v = rnd(q * 10 ** d)
    sign, v = ("-" if v < 0 else ""), abs(v)
    return f"{sign}{v // 10 ** d}.{v % 10 ** d:0{d}d}"


def iv(p, d=30):
    return f"[{dec(p[0], d)}, {dec(p[1], d, math.ceil)}]"


def certified_digits(p, dmax=30):
    """Longest decimal truncation that both ends of the interval share."""
    d = dmax
    while d > 0 and math.floor(p[0] * 10 ** d) != math.floor(p[1] * 10 ** d):
        d -= 1
    return dec(p[0], d), d


def part_gamma():
    ok = True
    print("Part 1. TV(D_k, D_l), D_m = chi_m/sqrt(m), as TV(Gamma(k/2, rate k/2), Gamma(l/2, rate l/2))")
    for k, l in ((2, 4), (4, 8)):
        X, Y = law(k), law(l)
        tv, ks, br = distances(X, Y)
        digits, d = certified_digits(tv)
        print(f"\n  k = {k}, l = {l}")
        for i, b in enumerate(br, 1):
            print(f"    crossing x{i} of the densities of D^2 in {iv(b)}")
        print(f"    TV(D_{k}, D_{l}) in {iv(tv)}  (exact rational enclosure)")
        print(f"    width {float(tv[1] - tv[0]):.1e}; certified TV = {digits}... ({d} decimals)")

        p, target = Y.n - X.n, 1 / ratio_const(X, Y)
        common = True
        for lo, hi in br:
            a, b = exp_iv(-lo), exp_iv(-hi)
            common &= min(lo * a[0], hi * b[0]) ** p <= target <= max(lo * a[1], hi * b[1]) ** p
        print(f"    (x e^-x)^{p} = {target} at both crossings; the log-scale densities of D_k^2 and D_l^2 "
              f"are proportional to (x e^-x)^{X.n} and (x e^-x)^{Y.n}, so they agree at both ends and "
              f"[log x1, log x2] is a common concentration interval: {'yes' if common else 'NO'}")
        ok &= common

        expected = {2: Fr("0.184112911530337956088218049183"),
                    4: Fr("0.175578555907782990822781235993")}[k]
        ok &= expected < tv[0] <= tv[1] < expected + Fr(1, 10**30)

        controls = (
            ("Kolmogorov distance sup|F_l - F_k| used in place of TV", ks),
            ("unnormalised chi_k^2 vs chi_l^2 (rate 1/2)", distances(law(k, Fr(1, 2)), law(l, Fr(1, 2)))[0]),
            ("scale k/2 used as the rate (rate 2/k)", distances(law(k, Fr(2, k)), law(l, Fr(2, l)))[0]),
        )
        for name, w in controls:
            err = (w[0] - tv[1], w[1] - tv[0])            # encloses (wrong value) - TV
            caught = err[0] > 0 or err[1] < 0
            ok &= caught
            print(f"    wrong control, {name}: value {iv(w, 12)}, error {iv(err, 12)} -> "
                  f"{'rejected' if caught else 'NOT REJECTED'}")
    return ok


def cyclic_deficiency(P, Q):
    """Deficiency of {P(.-g)} relative to {Q(.-g)}, g in Z_n (integer weights with equal sums N).

    Lower bound for every randomized kernel K (average the risk over the group):
      max_g TV(K P_g, Q_g) >= mean_g [Q(A) - (K P_g)(A+g)] >= Q(A) - max_t P(A+t),
    because sum_g (K P_g)(A+g) = sum_{x,y} K(x,y) P(A-(y-x)) <= n max_t P(A+t).
    Upper bound: the exhaustive minimum over all n^n deterministic kernels.
    """
    n, N = len(P), sum(P)
    shift = lambda v, g: [v[(x - g) % n] for x in range(n)]
    l1 = lambda u, v: sum(abs(s - t) for s, t in zip(u, v))
    mass = lambda v, A, t=0: sum(v[(x + t) % n] for x in A)
    conc = lambda v, A: max(mass(v, A, t) for t in range(n))
    lb, A = max((mass(Q, S) - conc(P, S), S)
                for size in range(n + 1) for S in itertools.combinations(range(n), size))
    Ps, Qs, nQ = [shift(P, g) for g in range(n)], [shift(Q, g) for g in range(n)], [n * q for q in Q]
    best, best_f, avg_worse = None, None, 0
    for f in itertools.product(range(n), repeat=n):
        risks = []
        for g in range(n):
            out = [0] * n
            for x, w in enumerate(Ps[g]):
                out[f[x]] += w
            risks.append(l1(out, Qs[g]))           # 2N * TV(f_# P_g, Q_g)
        # Relabel f by every group element and average: an equivariant kernel R(y - x).
        R = [0] * n
        for g in range(n):
            R[(f[g] - g) % n] += 1
        conv = [sum(P[(y - d) % n] * R[d] for d in range(n)) for y in range(n)]
        avg_worse += l1(conv, nQ) > sum(risks)     # both sides equal 2Nn * (mean TV)
        if best is None or max(risks) < best:
            best, best_f = max(risks), f
    return dict(lb=Fr(lb, N), ub=Fr(best, 2 * N), f=best_f, tv=Fr(l1(P, Q), 2 * N), A=list(A),
                detail=(Fr(mass(P, A), N), Fr(conc(P, A), N), Fr(mass(Q, A), N), Fr(conc(Q, A), N)),
                common=mass(P, A) == conc(P, A) and mass(Q, A) == conc(Q, A),
                tv_set=[x for x in range(n) if Q[x] > P[x]], avg_worse=avg_worse)


def part_cyclic():
    n = 6
    P = [1, 2, 4, 3, 1, 1]          # the wider law (the role of D_k)
    Q = [0, 1, 6, 4, 1, 0]          # the more concentrated law (the role of D_l)
    print(f"\nPart 2. Finite analogue on Z_{n}: experiments {{P(.-g)}} vs {{Q(.-g)}}, weights over {sum(P)}")
    print(f"  P = {P}, Q = {Q}")
    r = cyclic_deficiency(P, Q)
    pA, cP, qA, cQ = r["detail"]
    print(f"  lower bound for all randomized kernels: {r['lb']}, attained by A = {r['A']}")
    print(f"  A = {{Q > P}}: {r['A'] == r['tv_set']}; P(A) = {pA}, max over translates {cP}; "
          f"Q(A) = {qA}, max over translates {cQ}; common concentration set: {r['common']}")
    print(f"  upper bound, exhaustive over all {n ** n} deterministic kernels: {r['ub']} (best map {r['f']})")
    print(f"  relabeling-averaged kernels with larger mean risk than the original: {r['avg_worse']} of {n ** n}")
    ok = (r["lb"] == r["ub"] == r["tv"] and r["common"] and r["A"] == r["tv_set"] and r["avg_worse"] == 0)
    print(f"  => lower bound = upper bound = TV(P, Q) = {r['tv']}: {'PASS' if ok else 'FAIL'}")

    Pm = [P[(x - 1) % n] for x in range(n)]
    c = cyclic_deficiency(Pm, Q)
    caught = c["lb"] == c["ub"] != c["tv"]
    print(f"  wrong control, misaligned P' = P(.-1) = {Pm}: deficiency {c['ub']} (bounds {c['lb']} = {c['ub']}), "
          f"but TV(P', Q) = {c['tv']}, error {c['tv'] - c['ub']}; common concentration set: {c['common']} "
          f"-> {'rejected' if caught else 'NOT REJECTED'}")
    return ok and caught


def main():
    ok1 = part_gamma()
    ok2 = part_cyclic()
    print("\nOVERALL:", "PASS" if ok1 and ok2 else "FAIL")
    raise SystemExit(0 if ok1 and ok2 else 1)


if __name__ == "__main__":
    main()
