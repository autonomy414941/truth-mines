"""Write TruthMines/RadoBoundedness/FourColours/Certificates.lean from certificates.jsonl.

usage: python3 -B experiments/rado-three-variable-lower/gen_lean.py [B]     (B: coefficient bound, default 8)

For each equation a x + b y = c z with coefficients up to B the output has one Lean theorem
`fourGood_a_b_c : FourGood a b c`. A p-adic certificate becomes a call of `fourGood_of_padicCheck`
whose test Lean's kernel evaluates. An equation with a logarithmic certificate must have a proof by
hand in LogClass.lean (HAND below). Before writing, this program runs the same test as the Lean
function `padicCheck` on every table, so a table that Lean would reject stops the run here.
"""
import json, math, sys
from pathlib import Path

HERE = Path(__file__).parent
OUT = HERE.parents[1] / "TruthMines" / "RadoBoundedness" / "FourColours" / "Certificates.lean"
HAND = {(3, 6, 1), (7, 8, 1), (1, 8, 3), (1, 2, 6)}      # proved in LogClass.lean

def split(n, p):
    v = 0
    while n % p == 0: n //= p; v += 1
    return v, n

def lean_table(p, m, k, col):
    """Table indexed by v * p^k + u; the file indexes by v * phi(p^k) + (position of u among units)."""
    P = p ** k
    units = [u for u in range(P) if u % p]
    assert len(col) == m * len(units) and set(col) <= {0, 1, 2, 3}
    tbl = [0] * (m * P)
    for v in range(m):
        for i, u in enumerate(units):
            tbl[v * P + u] = col[v * len(units) + i]
    return tbl

def padic_check(a, b, c, p, m, k, va, a1, vb, b1, vc, c1, binv, cinv, tbl):
    """The Lean function padicCheck, line by line."""
    P = p ** k
    def colour(v, u):
        i = v * P + u
        return (tbl[i] if i < len(tbl) else 0) % 4
    def tri_ok(vx, ux, vy, uy, vz, uz):
        return ux % p == 0 or uy % p == 0 or uz % p == 0 or not (
            colour(vx, ux) == colour(vy, uy) and colour(vy, uy) == colour(vz, uz))
    if not (a == p ** va * a1 and b == p ** vb * b1 and c == p ** vc * c1 and m > 0
            and a1 % p and b1 % p and c1 % p and b1 * binv % P == 1 and c1 * cinv % P == 1):
        return False
    for r in range(m):
        for d in range(k + m):
            for u in range(P):
                for w in range(P):
                    if not (tri_ok((r + (m - 1) * va) % m, u, (r + (m - 1) * vb) % m,
                                   binv * (p ** d * c1 * w + (P - 1) * a1 * u) % P,
                                   (r + d + (m - 1) * vc) % m, w)
                            and tri_ok((r + (m - 1) * va) % m, u, (r + d + (m - 1) * vb) % m, w,
                                       (r + (m - 1) * vc) % m, cinv * (a1 * u + p ** d * b1 * w) % P)
                            and tri_ok((r + d + (m - 1) * va) % m, u, (r + (m - 1) * vb) % m, w,
                                       (r + (m - 1) * vc) % m, cinv * (p ** d * a1 * u + b1 * w) % P)):
                        return False
    return True

def main():
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    rows = {}
    for line in (HERE / "certificates.jsonl").open():
        d = json.loads(line)
        if max(d["abc"]) <= B: rows[tuple(d["abc"])] = d
    want = [(a, b, c) for a in range(1, B + 1) for b in range(a, B + 1) for c in range(1, B + 1)
            if math.gcd(math.gcd(a, b), c) == 1 and a != c and b != c and a + b != c]
    assert sorted(rows) == sorted(want), "certificates.jsonl does not list exactly the normalised triples"
    # every positive triple up to B that is not regular normalises into the list
    for a in range(1, B + 1):
        for b in range(1, B + 1):
            for c in range(1, B + 1):
                if a == c or b == c or a + b == c: continue
                g = math.gcd(a, math.gcd(b, c))
                assert (min(a, b) // g, max(a, b) // g, c // g) in rows
    out = ["""import Mathlib.Tactic.NormNum.Prime
import TruthMines.RadoBoundedness.FourColours.PadicClass
import TruthMines.RadoBoundedness.FourColours.LogClass

/-!
# Four Colours for Each Equation with Coefficients up to %d

This file is written by `experiments/rado-three-variable-lower/gen_lean.py` from
`experiments/rado-three-variable-lower/certificates.jsonl`; change the generator, not this file.

For each equation `a x + b y = c z` with `1 ≤ a ≤ b ≤ %d`, `1 ≤ c ≤ %d`, `gcd(a, b, c) = 1`,
`a ≠ c`, `b ≠ c` and `a + b ≠ c` there is a theorem `fourGood_a_b_c : FourGood a b c`. The
arguments of `fourGood_of_padicCheck` are `p m k va a' vb b' vc c' binv cinv` and the colour table
(see `PadicClass`); Lean's kernel evaluates the test. `certTriples` lists the equations and
`certTriples_allFourGood` collects the theorems, including the four proved in `LogClass`.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness
""" % (B, B, B)]
    npadic = 0
    for abc in want:
        a, b, c = abc
        d = rows[abc]
        if d["systems"] is None: raise SystemExit(f"no certificate for {abc}")
        S = d["systems"][0]
        if S[0] != "p":
            assert abc in HAND, f"{abc} has no p-adic certificate and no proof by hand"
            continue
        assert abc not in HAND
        _, p, m, k = S
        P = p ** k
        (va, a1), (vb, b1), (vc, c1) = split(a, p), split(b, p), split(c, p)
        binv, cinv = pow(b1, -1, P), pow(c1, -1, P)
        tbl = lean_table(p, m, k, d["col"])
        assert padic_check(a, b, c, p, m, k, va, a1, vb, b1, vc, c1, binv, cinv, tbl), abc
        npadic += 1
        out.append(f"theorem fourGood_{a}_{b}_{c} : FourGood {a} {b} {c} :=\n"
                   f"  fourGood_of_padicCheck {p} {m} {k} {va} {a1} {vb} {b1} {vc} {c1} {binv} {cinv}\n"
                   f"    {json.dumps(tbl)} (by norm_num) (by decide +kernel)\n")
    names = []
    for a in range(1, B + 1):
        group = [t for t in want if t[0] == a]
        if not group: continue
        name = f"certTriplesWithFirst{a}"; names.append(name)
        out.append(f"/-- The equations with first coefficient {a}. -/\n"
                   f"def {name} : List (ℕ × ℕ × ℕ) :=\n  [" +
                   ",\n    ".join(", ".join(f"({x}, {y}, {z})" for x, y, z in group[i:i + 8])
                                  for i in range(0, len(group), 8)) + "]\n")
        out.append(f"theorem {name}_allFourGood : AllFourGood {name} :=\n" +
                   "".join(f"  allFourGood_cons fourGood_{x}_{y}_{z} <|\n" for x, y, z in group) +
                   "  allFourGood_nil\n")
    out.append(f"/-- The {len(want)} equations of this file. -/\n"
               "def certTriples : List (ℕ × ℕ × ℕ) :=\n  " + " ++\n    ".join(names) + "\n")
    out.append("theorem certTriples_allFourGood : AllFourGood certTriples :=\n" +
               "".join("  allFourGood_append (\n" for _ in names[1:]) + f"  {names[0]}_allFourGood" +
               "".join(f")\n  {name}_allFourGood" for name in names[1:]) + "\n")
    out.append("end TruthMines.RadoBoundedness\n")
    OUT.write_text("\n".join(out))
    print(f"{len(want)} equations: {npadic} p-adic tests, {len(want) - npadic} proved by hand; wrote {OUT.name}")

if __name__ == "__main__":
    main()
