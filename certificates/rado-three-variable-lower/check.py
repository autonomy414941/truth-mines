"""Check every certificate in certificates.jsonl and report what is covered.

usage: python3 check.py [N]     (N: brute-force bound, default 400)

For each non-regular equation a x + b y = c z with 1 <= a <= b <= 20, 1 <= c <= 20 and gcd 1 the file
holds either a 4-colouring of the positive integers given by a class system, or null (open)."""
import json, math, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from verify_padic import padic_ok, brute_ok, p_class_fn, r_class_fn
from verify_log import log_ok

def triples(B):
    for c in range(1, B + 1):
        for a in range(1, B + 1):
            for b in range(a, B + 1):
                if math.gcd(math.gcd(a, b), c) != 1: continue
                if a == c or b == c or a + b == c: continue     # partition regular
                yield a, b, c

N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
cert_path = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).parent / "certificates.jsonl"
with cert_path.open() as fh:
    rows = [json.loads(line) for line in fh]
expected = set(triples(20))
if len(rows) != len(expected) or {tuple(d["abc"]) for d in rows} != expected:
    raise SystemExit("Expected exactly one row per non-regular primitive triple up to 20")
open_triples = []; failures = 0; kinds = {"p": 0, "r": 0}
for d in rows:
    abc = tuple(d["abc"])
    if d["systems"] is None:
        open_triples.append(abc); continue
    if len(d["systems"]) != 1:
        raise SystemExit(f"{abc}: expected exactly one class system")
    if not set(d["col"]) <= {0, 1, 2, 3}:
        raise SystemExit(f"{abc}: colour outside 0..3")
    S = d["systems"][0]; kinds[S[0]] += 1
    if S[0] == "p":
        ok, why = padic_ok(abc, S[1], S[2], S[3], d["col"]); cls = p_class_fn(*S[1:])
    else:
        ok, why = log_ok(abc, S[1], S[2], S[3], S[4], d["col"]); cls = r_class_fn(*S[1:])
    if ok:
        ok, why = brute_ok(abc, cls, d["col"], N)
    if not ok:
        failures += 1; print("FAIL", abc, S, why)
print(f"{len(rows)} equations, {kinds['p']} p-adic and {kinds['r']} logarithmic certificates, "
      f"{len(open_triples)} open, {failures} failures (brute force up to {N})")
for B in (5, 8, 10, 12, 16, 20):
    left = sorted(t for t in open_triples if max(t) <= B)
    print(f"coefficients up to {B}: {sum(1 for t in triples(B))} equations, {len(left)} open", left if len(left) <= 6 else "")
sys.exit(1 if failures else 0)
