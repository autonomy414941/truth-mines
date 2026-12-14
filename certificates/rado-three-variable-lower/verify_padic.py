"""Independent check of 4-colouring certificates for a x + b y = c z (written from the certificate
format only, not from the search programs).

Certificate: systems = [["p", p, m, k]]: class(n) = (v_p(n) mod m, n / p^v mod p^k), index
(v mod m) * phi(p^k) + position of the unit among the units mod p^k in increasing order;
or [["r", num, den, q, M]]: class(n) = floor(log_R n) mod M with R = (num/den)^(1/q).
col[class] is the colour.

1. p-systems, all positive integers: every solution is a solution in nonzero p-adic integers.
   Enumerate every class triple that a p-adic solution can have and require that none is
   monochromatic. With t_x = v(a) + v(x), t_y = v(b) + v(y), t_z = v(c) + v(z), the least of the three
   is attained at least twice. Classes depend on valuations mod m, so the least value t runs over
   one period; the gap d of the third term above t runs over 1 .. k + m - 1 (from d = k on every
   unit class occurs for the same pairs of units, and the valuation class is periodic in d, so
   d = k .. k + m - 1 stands for every d >= k).
2. all systems: brute force over all solutions with x, y, z <= N.
"""
import sys, json, itertools
from fractions import Fraction
from pathlib import Path

def vp(n, p):
    n = abs(n); v = 0
    while n % p == 0: n //= p; v += 1
    return v

def units(P, p): return [u for u in range(P) if u % p]

def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def padic_ok(abc, p, m, k, col):
    a, b, c = abc
    if not (is_prime(p) and m >= 1 and k >= 1 and min(abc) >= 1):
        raise ValueError(f"not a class system: p={p}, m={m}, k={k}, equation {abc}")
    if len(col) != m * (p ** k - p ** (k - 1)) or not set(col) <= {0, 1, 2, 3}:
        raise ValueError(f"colour table does not fit the class system ({len(col)} entries)")
    co = [a, b, -c]                                    # a x + b y - c z = 0
    val = [vp(t, p) for t in co]
    un = [t // p ** vp(t, p) for t in co]              # unit parts (with sign)
    P = p ** k
    U = units(P, p); pos = {u: i for i, u in enumerate(U)}; nu = len(U)
    def colour(v, u): return col[(v % m) * nu + pos[u % P]]
    T0 = max(val) + m                                   # any large start works
    for t in range(T0, T0 + m):
        v = [t - val[i] for i in range(3)]              # valuations of the variables at term valuation t
        # (A) all three terms at valuation t: un0*u0 + un1*u1 + un2*u2 = 0 with units u_i.
        # u2 mod p^k is determined by u0, u1 mod p^k when un0*u0 + un1*u1 is a unit.
        for u0 in U:
            for u1 in U:
                s = un[0] * u0 + un[1] * u1
                if s % p == 0: continue
                u2 = (-s * pow(un[2], -1, P)) % P
                if colour(v[0], u0) == colour(v[1], u1) == colour(v[2], u2): return False, ("A", t, u0, u1, u2)
        # (B) two terms i, j at valuation t, the third, l, at valuation t + d, d >= 1:
        # un_i u_i + un_j u_j = -p^d un_l u_l.
        for i, j, l in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            for d in range(1, k + m):
                vl = v[l] + d
                e = min(d, k)
                Q = p ** (k + e)                        # digits of u_i, u_j that matter
                UQ = units(Q, p)
                inv_j = pow(un[j], -1, Q); inv_l = pow(un[l], -1, P)
                for ui in UQ:
                    ci = colour(v[i], ui)
                    # u_j = -un_i u_i / un_j mod p^e, with free digits above
                    base = (-un[i] * ui * inv_j) % (p ** e)
                    for hi in range(0, Q, p ** e):
                        uj = base + hi
                        if uj % p == 0: continue
                        if colour(v[j], uj) != ci: continue
                        s = un[i] * ui + un[j] * uj     # divisible by p^e
                        if d <= k:
                            if s % (p ** d): continue
                            w = (s // p ** d) % p ** (k)
                            # digits of s/p^d below p^k are fixed by u_i, u_j mod p^(k+d)
                            if w % p == 0: continue     # then the third term is deeper than d
                            ul = (-w * inv_l) % P
                            if colour(vl, ul) == ci: return False, ("B", t, i, j, d, ui, uj, ul)
                        else:
                            # d > k: u_i, u_j mod p^(2k) compatible mod p^k; every unit class of u_l occurs
                            if s % (p ** k): continue
                            for ul in U:
                                if colour(vl, ul) == ci: return False, ("B>", t, i, j, d, ui, uj, ul)
    return True, None

def p_class_fn(p, m, k):
    P = p ** k; U = units(P, p); pos = {u: i for i, u in enumerate(U)}; nu = len(U)
    def f(n):
        v = vp(n, p)
        return (v % m) * nu + pos[(n // p ** v) % P]
    return f
def r_class_fn(num, den, q, M):
    base = Fraction(num, den)
    def f(n):
        xq = Fraction(n) ** q; e = 0
        while base ** (e + 1) <= xq: e += 1
        while base ** e > xq: e -= 1
        return e % M
    return f

def brute_ok(abc, cls, col, N):
    a, b, c = abc
    colour = [None] + [col[cls(n)] for n in range(1, N + 1)]
    for x in range(1, N + 1):
        cx = colour[x]; ax = a * x
        for y in range(1, N + 1):
            s = ax + b * y
            if s > c * N: break
            if s % c == 0 and colour[y] == cx and colour[s // c] == cx: return False, (x, y, s // c)
    return True, None

if __name__ == "__main__":
    if len(sys.argv) == 1:
        path = Path(__file__).with_name("certificates.jsonl")
        N, part, parts = 32, 0, 1
    elif len(sys.argv) == 5:
        path = Path(sys.argv[1])
        N, part, parts = map(int, sys.argv[2:])
    else:
        sys.exit("Usage: verify_padic.py [CERTFILE N PART PARTS]")
    if N < 1 or not 0 <= part < parts:
        sys.exit("Expected N >= 1 and 0 <= PART < PARTS")
    n = bad = pcount = rcount = 0
    for idx, line in enumerate(open(path)):
        if idx % parts != part: continue
        d = json.loads(line)
        if not d.get("systems"): continue
        if len(d["systems"]) != 1:
            raise ValueError(f"Expected a single class system for {d['abc']}")
        S = d["systems"][0]; abc = tuple(d["abc"]); col = d["col"]
        if not set(col) <= {0, 1, 2, 3}:
            raise ValueError(f"Invalid four-colour table for {abc}")
        if S[0] == "p":
            ok, w = padic_ok(abc, S[1], S[2], S[3], col); pcount += 1
            if not ok: bad += 1; print("PADIC FAIL", abc, S, w, flush=True)
            cls = p_class_fn(*S[1:])
        elif S[0] == "r":
            _, num, den, q, period = S
            if not num > den >= 1 or q < 1 or period < 1 or len(col) != period:
                raise ValueError(f"Invalid logarithmic class system or colour table for {abc}")
            cls = r_class_fn(num, den, q, period); rcount += 1
        else:
            raise ValueError(f"Unknown class system {S[0]!r} for {abc}")
        ok, w = brute_ok(abc, cls, col, N)
        if not ok: bad += 1; print("BRUTE FAIL", abc, S, w, flush=True)
        n += 1
    print(f"part {part}: {n} certificates ({pcount} p-adic, {rcount} logarithmic), failures {bad}", flush=True)
    sys.exit(1 if bad else 0)
