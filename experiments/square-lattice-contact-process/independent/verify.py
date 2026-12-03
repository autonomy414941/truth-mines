#!/usr/bin/env python3
"""Exact replay of an extinction certificate for the nearest-neighbour contact process on Z^2.

Usage (Python 3.10+, standard library only):
  python3 verify.py CERT.json[.gz]                # rate [N, D] from the certificate
  python3 verify.py CERT.json --rate 97/250       # exact rational override of lambda
  python3 verify.py CERT.json --method direct     # expand every cylinder term by term

Let mu be a translation-invariant stationary law with density rho > 0, averaged over the
dihedral group D4, and H(A) = mu(xi meets A) / rho. Then H(empty) = 0, H(point) = 1,
1 <= H(A) <= |A|, G_lambda H(A) = 0 (stationarity applied to the indicator that xi meets A),
and Atom(I, Z) = mu(I infected, Z vacant) / rho >= 0 (inclusion-exclusion). So the bracket
D * (sum w G_{N/D} H(A) - sum v Atom(I, Z)) is <= 0 at H. A positive exact minimum over the
boxes rules mu out, so the upper invariant law is trivial and the process dies out at N/D.
The unscaled minimum is continuous in lambda and stays positive slightly above N/D, so
monotonicity in lambda gives lambda_c > N/D. Exit status: 0 certified, 1 not, 2 bad input.
"""
import argparse
import gzip
import json
import sys
from collections import defaultdict
from fractions import Fraction

STEPS = ((1, 0), (-1, 0), (0, 1), (0, -1))
CACHE = {}


def shifted(points):
    mx, my = min(x for x, _ in points), min(y for _, y in points)
    return tuple(sorted((x - mx, y - my) for x, y in points))


def canonical(points):
    """Representative of the class of a finite set under translations and D4."""
    if not points:
        return ()
    key = shifted(points)
    if key not in CACHE:
        CACHE[key] = min(shifted([(a * y, b * x) if swap else (a * x, b * y) for x, y in key])
                         for swap in (0, 1) for a in (1, -1) for b in (1, -1))
    return CACHE[key]


def part(base, mask):
    return canonical([p for j, p in enumerate(base) if mask >> j & 1])


def integer(value, what, low=None):
    if type(value) is not int or (low is not None and value < low):
        raise ValueError(f"{what}: bad integer {value!r}")
    return value


def sites(raw, what, empty_ok=False):
    if not isinstance(raw, list) or not (raw or empty_ok):
        raise ValueError(f"{what}: expected a {'' if empty_ok else 'nonempty '}list of sites")
    points = set()
    for p in raw:
        if not isinstance(p, list) or len(p) != 2:
            raise ValueError(f"{what}: bad site {p!r}")
        points.add((integer(p[0], what), integer(p[1], what)))
    if len(points) != len(raw):
        raise ValueError(f"{what}: repeated site")
    return frozenset(points)


def rate_pair(raw):
    if not isinstance(raw, list) or len(raw) != 2:
        raise ValueError("rate: expected [N, D]")
    return integer(raw[0], "rate N", 0), integer(raw[1], "rate D", 1)


def coefficients(cert, rate=None, method="auto"):
    """Integer coefficients of D * bracket on classes of nonempty sets, plus counts."""
    N, D = rate_pair(list(rate) if rate is not None else cert["rate"])
    coef = defaultdict(int)
    for k, (A, w) in enumerate(cert["generator"]):
        A, w = sites(A, f"generator {k}"), integer(w, f"generator {k} weight")
        own = canonical(A)
        for x in A:
            coef[canonical(A - {x})] += D * w
            coef[own] -= D * w
            for dx, dy in STEPS:  # one term per oriented edge, so repeated neighbours count again
                y = (x[0] + dx, x[1] + dy)
                if y not in A:
                    coef[canonical(A | {y})] += N * w
                    coef[own] -= N * w
    groups = defaultdict(lambda: defaultdict(int))  # translated base I | Z -> {mask of I: total v}
    for k, (I, Z, v) in enumerate(cert["cylinders"]):
        I, Z = sites(I, f"cylinder {k} I"), sites(Z, f"cylinder {k} Z", True)
        v = integer(v, f"cylinder {k} v", 0)
        if I & Z:
            raise ValueError(f"cylinder {k}: I and Z overlap")
        mx, my = min(x for x, _ in I | Z), min(y for _, y in I | Z)
        base = tuple(sorted((x - mx, y - my) for x, y in I | Z))
        groups[base][sum(1 << base.index((x - mx, y - my)) for x, y in I)] += v
    used = {"transform": 0, "direct": 0}
    for base, weights in groups.items():
        n, full = len(base), (1 << len(base)) - 1
        kind = method
        if kind == "auto":
            kind = "transform" if n << n <= sum(1 << m.bit_count() for m in weights) else "direct"
        used[kind] += 1
        if kind == "direct":  # -v Atom(I, Z) = v * sum over U in I of (-1)^|U| H(Z | U)
            for m, v in weights.items():
                u = m
                while True:
                    coef[part(base, (full ^ m) | u)] += D * v * (-1) ** u.bit_count()
                    if u == 0:
                        break
                    u = (u - 1) & m
        else:  # H(S) collects D v_I (-1)^(|I| - n + |S|) from every I containing base - S
            F = [0] * (full + 1)  # F[c] = sum over masks I containing c of (-1)^|I| v_I
            for m, v in weights.items():
                F[m] = -v if m.bit_count() & 1 else v
            for j in range(n):
                bit = 1 << j
                for c in range(full + 1):
                    if not c & bit:
                        F[c] += F[c | bit]
            for s in range(full + 1):
                if F[full ^ s]:
                    coef[part(base, s)] += D * F[full ^ s] * (-1) ** (n - s.bit_count())
    info = {"rate": (N, D), "generator": len(cert["generator"]), "cylinders": len(cert["cylinders"]),
            "bases": len(groups), **used}
    return {S: c for S, c in coef.items() if S and c}, info


def minimum(coef):
    """Exact minimum: H(point) = 1, and each larger class S sits at the cheaper end of [1, |S|]."""
    return sum(c if c > 0 or len(S) == 1 else c * len(S) for S, c in coef.items())


def load(path):
    with open(path, "rb") as f:
        data = f.read()
    return json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)


def main(argv=None):
    ap = argparse.ArgumentParser(description="Exact replay of a contact-process extinction certificate.")
    ap.add_argument("certificate", help="certificate JSON, optionally gzip-compressed")
    ap.add_argument("--rate", help="exact rational lambda overriding the certificate, e.g. 97/250")
    ap.add_argument("--method", choices=("auto", "transform", "direct"), default="auto",
                    help="cylinder expansion (default: the cheaper one for each base)")
    args = ap.parse_args(argv)
    try:
        cert, rate = load(args.certificate), None
        if args.rate is not None:
            q = Fraction(args.rate)
            rate = (q.numerator, q.denominator)
        coef, info = coefficients(cert, rate, args.method)
    except (OSError, ValueError, TypeError, KeyError, IndexError, ZeroDivisionError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    (N, D), low = info["rate"], minimum(coef)
    big = [c for S, c in coef.items() if len(S) > 1]
    print(f"rate: lambda = {N}/{D} ({'override' if rate else 'certificate'})")
    print(f"generator entries: {info['generator']}")
    print(f"cylinder entries: {info['cylinders']} on {info['bases']} translated bases "
          f"({info['transform']} by subset transform, {info['direct']} by direct expansion)")
    print(f"classes with nonzero coefficient: {len(coef)} (singleton constant: {coef.get(((0, 0),), 0)}; "
          f"size >= 2: {sum(c > 0 for c in big)} positive, {sum(c < 0 for c in big)} negative)")
    print(f"exact minimum of D * bracket (D = {D}): {low}")
    print(f"exact minimum of bracket: {Fraction(low, D)} ~ {float(Fraction(low, D)):.6g}")
    print(f"sign: {'positive' if low > 0 else 'zero' if low == 0 else 'negative'}")
    if low > 0:
        print(f"verdict: CERTIFIED. No positive-density stationary law exists at lambda = {N}/{D}, "
              f"so the process dies out there and lambda_c > {N}/{D}.")
    else:
        print(f"verdict: NOT CERTIFIED. The minimum is not positive, so nothing is proved at lambda = {N}/{D}.")
    return 0 if low > 0 else 1


if __name__ == "__main__":
    sys.exit(main())
