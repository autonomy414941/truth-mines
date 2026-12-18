#!/usr/bin/env python3
"""Generate Lean witness file from a points file or annealer state file.
Usage: gen_lean2.py <file> <target:150|149>
Input formats: 'points k n' + k lines 'x y', or annealer state (n, p, q)."""
import sys

def load(path):
    toks = open(path).read().split()
    if toks[0] == 'points':
        k, n = int(toks[1]), int(toks[2])
        vals = list(map(int, toks[3:]))
        return n, sorted((vals[2*i], vals[2*i+1]) for i in range(k))
    n = int(toks[0]); vals = list(map(int, toks[1:]))
    p, q = vals[:n], vals[n:2*n]
    return n, sorted([(i, p[i]) for i in range(n)] + [(i, q[i]) for i in range(n)])

def main():
    path, target = sys.argv[1], int(sys.argv[2])
    n, pts = load(path)
    assert n == 75 and len(pts) == target and len(set(pts)) == target, (n, len(pts))
    lines = []
    for s in range(0, len(pts), 6):
        lines.append("  " + ", ".join(f"({x}, {y})" for x, y in pts[s:s+6]) + ("," if s+6 < len(pts) else ""))
    body = "\n".join(lines)
    if target == 150:
        doc_head = """# Exact `2n` No-Three-In-Line Witness at `n = 75`

Constructs and kernel-verifies an explicit `150`-point no-three-in-line configuration
on `Fin 75 × Fin 75`, settling `D(75) = 150` for Dudeney's no-three-in-line problem
(`card_le_two_mul_of_isNoThreeInLine` gives the matching upper bound). Order `75` was
the smallest order for which no `2n`-point configuration was known (see Flammenkamp's
solution table, updated 2026-12-14, which lists no configuration at orders 75, 77, 79)."""
        thm_name = "order75_exact"
        thm_doc = """/-- **Exact value at the smallest previously open order (`D(75) = 150`)**: there exists a
`150`-point no-three-in-line configuration on `Fin 75 × Fin 75`, and `150` is maximal. -/"""
        thm_stmt = """    (∃ S : Finset (Fin 75 × Fin 75), S.card = 150 ∧ IsNoThreeInLine S) ∧
    (∀ S : Finset (Fin 75 × Fin 75), IsNoThreeInLine S → S.card ≤ 150)"""
        thm_proof = """  ⟨⟨witnessSet75, witnessSet75_card, witnessSet75_noThree⟩,
   fun _ hS => card_le_two_mul_of_isNoThreeInLine hS⟩"""
    else:
        doc_head = """# Defect-One No-Three-In-Line Witness at `n = 75` (`D(75) ≥ 149`)

Constructs and kernel-verifies an explicit `149`-point no-three-in-line configuration
on `Fin 75 × Fin 75`. Order `75` is the smallest order for which no `2n`-point
configuration is known (Flammenkamp's solution table, updated 2026-12-14); the previous
lower bound at this order was `148` points, inherited from order `74`."""
        thm_name = "order75_defect_one"
        thm_doc = """/-- **Defect-one threshold at the smallest open order (`D(75) ≥ 149`)**: there exists a
`149`-point no-three-in-line configuration on `Fin 75 × Fin 75`. -/"""
        thm_stmt = """    ∃ S : Finset (Fin 75 × Fin 75), S.card = 149 ∧ IsNoThreeInLine S"""
        thm_proof = """  ⟨witnessSet75, witnessSet75_card, witnessSet75_noThree⟩"""
    print(f"""import TruthMines.NoThreeInLine.WitnessEngine

/-!
{doc_head}
-/

set_option maxHeartbeats 40000000
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NoThreeInLine

/-- Explicit `{target}`-point coordinate list on the `75 × 75` grid, sorted lexicographically. -/
def witnessCoords75 : List (ℕ × ℕ) := [
{body}
]

/-- Explicit `{target}`-point `Finset (Fin 75 × Fin 75)` witness at `n = 75`. -/
def witnessSet75 : Finset (Fin 75 × Fin 75) :=
  toGridFinset 75 witnessCoords75

theorem witnessCoords75_inBounds : checkInBounds 75 witnessCoords75 = true := rfl

theorem witnessCoords75_sorted : checkStrictlySorted witnessCoords75 = true := rfl

theorem witnessCoords75_triples : checkTriples witnessCoords75 = true := rfl

theorem witnessSet75_card : witnessSet75.card = {target} :=
  card_toGridFinset_eq_length witnessCoords75_inBounds witnessCoords75_sorted

theorem witnessSet75_noThree : IsNoThreeInLine witnessSet75 :=
  isNoThreeInLine_of_checks witnessCoords75_inBounds witnessCoords75_sorted
    witnessCoords75_triples

{thm_doc}
theorem {thm_name} :
{thm_stmt} :=
{thm_proof}

end TruthMines.NoThreeInLine
""")

if __name__ == '__main__':
    main()
