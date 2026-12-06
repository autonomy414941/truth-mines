"""Independent checker for class-colouring certificates of a x + b y = c z (4 colours).

Certificate (one JSON object per line): {"abc": [a, b, c], "systems": [...], "col": [...]}
  system ["p", p, m, k]:        class(n) = (v_p(n) mod m, (n / p^v_p(n)) mod p^k)
  system ["r", num, den, 1, M]: class(n) = floor(log_R n) mod M, R = num/den > 1
  several systems: the class is the tuple; col is indexed in mixed radix, first system most
  significant; within a "p" system the index is (v mod m) * phi(p^k) + rank of the unit residue.

Checks, sharing no code with classcol.py:
 (1) col uses colours 0..3 and has the right length;
 (2) every class triple realised by a solution in positive integers lies in the set T computed
     here from first principles (see comments), and no triple of T is monochromatic;
 (3) brute force: no monochromatic solution with x, y, z <= N (classes computed from the definition).
Usage: check_cert.py CERTFILE [N]
"""
import sys, json
from fractions import Fraction
from itertools import product
from pathlib import Path
from math import isqrt


def val(n, p):
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v


def padic_realised(coef, p, m, k):
    """coef = (a, b, -c). A triple of classes ((ex, ux), (ey, uy), (ez, uz)) is realised by a
    solution with all coordinates nonzero p-adic integers iff there are valuations
    vx = ex, vy = ey, vz = ez (mod m) such that, with t_i = v_i + v_p(coef_i) and tmin = min t_i,
    the minimum is attained at least twice and
        sum_i unit(coef_i) * p^(t_i - tmin) * u_i = 0 (mod p^k).
    (Only if: divide the equation by p^tmin and reduce mod p^k. If: the unit parts may be changed
    by any multiple of p^k, so a term of valuation tmin can absorb the error.)
    The condition depends on t_i - tmin only through min(t_i - tmin, k), so valuations in a box
    of side V + 2m + k + 1 exhaust all cases (shift by multiples of m; reduce large gaps mod m)."""
    P = p ** k
    units = [u for u in range(P) if u % p]
    rank = {u: i for i, u in enumerate(units)}
    nu = len(units)
    vc = [val(abs(x), p) for x in coef]
    uc = [(x // p ** v) % P for x, v in zip(coef, vc)]
    side = max(vc) + 2 * m + k + 1
    shapes = set()
    for vs in product(range(side), repeat=3):
        t = [vs[i] + vc[i] for i in range(3)]
        tm = min(t)
        if sum(1 for x in t if x == tm) < 2:
            continue
        shapes.add((tuple(v % m for v in vs), tuple(min(x - tm, k) for x in t)))
    out = set()
    for es, gaps in shapes:
        f = [uc[i] * pow(p, gaps[i], P) % P for i in range(3)]
        for ux in units:
            sx = f[0] * ux
            for uy in units:
                sxy = sx + f[1] * uy
                for uz in units:
                    if (sxy + f[2] * uz) % P == 0:
                        out.add((es[0] * nu + rank[ux], es[1] * nu + rank[uy], es[2] * nu + rank[uz]))
    return nu * m, out


def flog(x, R):
    """largest integer e with R^e <= x (x, R positive Fractions, R > 1), exact."""
    e = 0
    while R ** e > x:
        e -= 1
    while R ** (e + 1) <= x:
        e += 1
    return e


def real_realised(a, b, c, R, M):
    """Cells: n is in cell e iff R^e <= n < R^(e+1). If x is in cell i and y in cell i + D then
    c z = a x + b y lies in [L R^i, L R^(i+1)) with L = a + b R^D, so z is in cell i + e or
    i + e + 1 where e = flog(L / c). For D >= D0 (resp. D <= D1) e - D (resp. e) is constant:
    e = D + flog(b/c) once b/c + (a/c) R^-D < R^(flog(b/c)+1), and e = flog(a/c) once
    a/c + (b/c) R^D < R^(flog(a/c)+1); both inequalities persist as |D| grows."""
    fb, fa = flog(Fraction(b, c), R), flog(Fraction(a, c), R)
    D0 = 0
    while not (Fraction(b, c) + Fraction(a, c) * R ** (-D0) < R ** (fb + 1)):
        D0 += 1
    D1 = 0
    while not (Fraction(a, c) + Fraction(b, c) * R ** D1 < R ** (fa + 1)):
        D1 -= 1
    out = set()
    for D in range(D1 - M, D0 + M + 1):
        e = flog((a + b * R ** D) / c, R)
        if (D >= D0 and e != D + fb) or (D <= D1 and e != fa):
            raise RuntimeError(f"Logarithmic tail has the wrong index at D={D}")
        for i in range(M):
            out.add((i, (i + D) % M, (i + e) % M))
            out.add((i, (i + D) % M, (i + e + 1) % M))
    return M, out


def cls_p(n, p, m, k):
    v = val(n, p)
    P = p ** k
    u = (n // p ** v) % P
    # rank of u among units mod p^k
    return (v % m) * (P - P // p) + (u - u // p - 1)


def cls_r(n, R, M):
    return flog(Fraction(n), R) % M


def check(cert, N):
    a, b, c = cert["abc"]
    if min(a, b, c) < 1 or c in (a, b, a + b):
        raise ValueError(f"Expected a positive non-Rado equation, got {(a, b, c)}")
    systems, col = cert["systems"], cert["col"]
    parts = []
    for S in systems:
        if S[0] == "p":
            _, p, m, k = S
            if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)) or min(m, k) < 1:
                raise ValueError(f"Invalid p-adic class system {S}")
            parts.append(padic_realised((a, b, -c), p, m, k))
        elif S[0] == "r":
            _, num, den, q, period = S
            if q != 1 or not num > den >= 1 or period < 1:
                raise ValueError(f"Invalid logarithmic class system {S}")
            parts.append(real_realised(a, b, c, Fraction(num, den), period))
        else:
            raise ValueError(f"Unknown class system {S[0]!r}")
    size = 1
    for s, _ in parts:
        size *= s
    if len(col) != size or not set(col) <= {0, 1, 2, 3}:
        raise ValueError(f"Invalid four-colour table for {size} classes")
    # joint triples: product over systems (a superset of what integers realise is enough)
    ntr = 1
    cur = [(0, 0, 0)]
    for s, T in parts:
        ntr *= len(T)
        cur = [(x * s + t[0], y * s + t[1], z * s + t[2]) for (x, y, z) in cur for t in T]
    for x, y, z in cur:
        if col[x] == col[y] == col[z]:
            raise RuntimeError(f"Monochromatic class triple {(x, y, z)} for {(a, b, c)}")

    def cls(n):
        cid = 0
        for S, (s, _) in zip(systems, parts):
            cid = cid * s + (cls_p(n, S[1], S[2], S[3]) if S[0] == "p" else cls_r(n, Fraction(S[1], S[2]), S[4]))
        return cid
    top = N
    cl = [None] + [cls(n) for n in range(1, top + 1)]
    seen = set(cur)
    nsol = 0
    for x in range(1, N + 1):
        ax = a * x
        for y in range(1, N + 1):
            s = ax + b * y
            if s > c * N:
                break
            if s % c == 0:
                z = s // c
                nsol += 1
                tr = (cl[x], cl[y], cl[z])
                if tr not in seen:
                    raise RuntimeError(f"Missing class triple for solution {(x, y, z)} of {(a, b, c)}")
                if col[tr[0]] == col[tr[1]] == col[tr[2]]:
                    raise RuntimeError(f"Monochromatic solution {(x, y, z)} of {(a, b, c)}")
    return size, ntr, nsol


if __name__ == "__main__":
    if len(sys.argv) == 1:
        path = Path(__file__).resolve().parents[1] / "certificates.jsonl"
        N = 32
    elif len(sys.argv) in (2, 3):
        path = Path(sys.argv[1])
        N = int(sys.argv[2]) if len(sys.argv) == 3 else 2000
    else:
        sys.exit("Usage: check_cert.py [CERTFILE [N]]")
    if N < 1:
        sys.exit("Expected N >= 1")
    ok = 0
    for line in open(path):
        cert = json.loads(line)
        if not cert.get("systems"):
            continue
        size, ntr, nsol = check(cert, N)
        ok += 1
        print("OK", cert["abc"], cert["systems"], "classes", size, "class triples", ntr, "solutions<=%d" % N, nsol, flush=True)
    print("certificates accepted:", ok)
