"""Independent rigorous check of logarithmic certificates: col[floor(log_R n) mod M], R = num/den > 1.

For a solution a x + b y = c z put i = cell(x), j = cell(y), D = j - i. Then
(a + b R^D) R^i / c <= z < (a + b R^D) R^(i+1) / c, so cell(z) - i is L or L + 1 with
L = floor(log_R((a + b R^D) / c)). The colouring is valid if for every i mod M and every integer D
neither cell i + L nor i + L + 1 has the common colour of cells i and i + D.
For D >= W the value L - D equals lam = floor(log_R(b / c)), and for D <= -W the value L equals
mu = floor(log_R(a / c)), where W is computed exactly; the tails are checked over one period of D."""
import sys, json
from fractions import Fraction
from pathlib import Path

def flog(t, R):
    e = 0
    while R ** (e + 1) <= t: e += 1
    while R ** e > t: e -= 1
    return e

def log_ok(abc, num, den, q, M, col):
    a, b, c = abc
    if not (q == 1 and M >= 1 and den >= 1 and num > den and min(abc) >= 1):
        raise ValueError(f"not a logarithmic class system: R={num}/{den}, q={q}, M={M}, equation {abc}")
    if len(col) != M or not set(col) <= {0, 1, 2, 3}:
        raise ValueError(f"colour table does not fit the class system ({len(col)} entries)")
    R = Fraction(num, den)
    lam = flog(Fraction(b, c), R); mu = flog(Fraction(a, c), R)
    # beyond Wp the value L is exactly D + lam; below -Wn it is exactly mu (z then lies in cell i + L or i + L + 1)
    # ((a + b R^D) / (c R^D) decreases to b / c as D grows; (a + b R^D) / c decreases to a / c as D falls)
    Wp = 0
    while not (a + b * R ** Wp) / c < R ** (Wp + lam + 1): Wp += 1
    Wn = 0
    while not (a + b * R ** (-Wn)) / c < R ** (mu + 1): Wn += 1
    W = max(Wp, Wn) + 1
    def bad(i, D, Ls):
        ci = col[i % M]
        if col[(i + D) % M] != ci: return False
        return any(col[(i + L + e) % M] == ci for L in Ls for e in (0, 1))
    for i in range(M):
        for D in range(-W, W + 1):
            L = flog((a + b * R ** D) / c, R)
            if bad(i, D, [L]): return False, (i, D, L)
        for D in range(W, W + M):
            if bad(i, D, [D + lam]): return False, ("tail+", i, D)
        for D in range(-W - M, -W + 1):
            if bad(i, D, [mu]): return False, ("tail-", i, D)
    return True, None

if __name__ == "__main__":
    n = bad = 0; small = []
    if len(sys.argv) > 2:
        sys.exit("Usage: verify_log.py [CERTFILE]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("certificates.jsonl")
    for line in open(path):
        d = json.loads(line)
        if not d.get("systems"): continue
        if len(d["systems"]) != 1:
            raise ValueError(f"Expected a single class system for {d['abc']}")
        if d["systems"][0][0] != "r": continue
        S = d["systems"][0]; abc = tuple(d["abc"])
        ok, w = log_ok(abc, S[1], S[2], S[3], S[4], d["col"]); n += 1
        if not ok: bad += 1; print("LOG FAIL", abc, S, w)
        if max(abc) <= 8: small.append((abc, S))
    print(n, "logarithmic certificates, failures", bad); print("with max <= 8:", small)
    sys.exit(1 if bad else 0)
