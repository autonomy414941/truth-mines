"""Best lower bounds of Friedland-Peled type from the eigenvalue table of eigenvalues.py.

kappa_3: Corollary 3.5,
  h >= [log th(p+2q, u+2s) - log th(p+2q, 2s)] / (u p) - log th(2q, 2v) / (2 v p),
  with th(a, 0) the spectral radius of the strip transfer on independent sets of T(a).
kappa_4: Theorem 3.1 in the fourth direction, h >= (L(p+2q) - U(2q)) / p, where L(k) is
  Corollary 3.5 for the 3D model Z^3 x T(k) (eigenvalues th4(k, ., .), with th4(k, a, 0) =
  th3(k, a)) and U(2q) the Theorem 3.4 bound log th4(2q, 2a, 2b) / (4ab) for Z^3 x T(2q),
  U(0) = log 1.43781634614 (FLM's bound for kappa_3).

Usage: python3 lower_bounds.py TABLE.txt
"""

import itertools
import math
import sys

import numpy as np

from torus import independent_sets

FLM_THETA_6_8 = 37133338.84386827  # Friedland, Lundow, Markstrom (2010), Table 4
FLM_UPPER_KAPPA_3 = 1.43781634614


def strip_radius(a: int) -> float:
    p = independent_sets((a,))
    return float(np.linalg.eigvalsh(((p[:, None] & p[None, :]) == 0).astype(float))[-1])


def corollary_3_5(theta):
    """Largest Corollary 3.5 lower bound on the entropy per site, theta(a, b) giving the periodic
    eigenvalue for the layer T(a) x T(b) (b = 0: strip on T(a); a = 0: strip on T(b)) or None."""
    best = None
    for p, q, u, s, v in itertools.product(range(1, 13), range(0, 7), range(1, 13), range(0, 7), range(1, 7)):
        if p + 2 * q < 2 or u + 2 * s < 2:
            continue
        values = theta(p + 2 * q, u + 2 * s), theta(p + 2 * q, 2 * s), theta(2 * q, 2 * v)
        if None in values:
            continue
        A, B, C = values
        bound = (math.log(A) - math.log(B)) / (u * p) - math.log(C) / (2 * v * p)
        if best is None or bound > best[0]:
            best = (bound, (p, q, u, s, v))
    return best


def main() -> None:
    th3, th4 = {}, {}
    for line in open(sys.argv[1]):
        fields = line.split()
        if fields[0] == "3":
            a, b, value = int(fields[1]), int(fields[2]), float(fields[3])
            th3[(a, b)] = th3[(b, a)] = value
        else:
            for perm in itertools.permutations(int(x) for x in fields[1:4]):
                th4[perm] = float(fields[4])
    th3[(6, 8)] = th3[(8, 6)] = FLM_THETA_6_8
    for a in range(2, 13):
        th3[(a, 0)] = th3[(0, a)] = strip_radius(a)

    best3 = corollary_3_5(lambda a, b: th3.get((a, b)))
    print(f"kappa_3 >= {math.exp(best3[0]):.6f}  (p, q, u, s, v) = {best3[1]}")

    def theta4(k, a, b):
        if a == 0 or b == 0:
            return th3.get((k, a + b))
        return th4.get((k, a, b))

    def upper(two_q):
        if two_q == 0:
            return math.log(FLM_UPPER_KAPPA_3)
        values = [math.log(th4[(two_q, 2 * a, 2 * b)]) / (4 * a * b)
                  for a in range(1, 7) for b in range(1, 7) if (two_q, 2 * a, 2 * b) in th4]
        return min(values) if values else None

    best4 = None
    for p, q in itertools.product(range(1, 9), range(0, 4)):
        inner = corollary_3_5(lambda a, b, k=p + 2 * q: theta4(k, a, b)) if p + 2 * q >= 2 else None
        up = upper(2 * q)
        if inner is None or up is None:
            continue
        value = (inner[0] - up) / p
        if best4 is None or value > best4[0]:
            best4 = (value, (p, q), inner[1])
    print(f"kappa_4 >= {math.exp(best4[0]):.6f}  (p, q) = {best4[1]}, inner (p, q, u, s, v) = {best4[2]}")


if __name__ == "__main__":
    main()
