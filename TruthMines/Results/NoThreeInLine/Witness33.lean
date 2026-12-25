module

public import TruthMines.Results.NoThreeInLine.WitnessEngine

/-!
# Exact Strictly Doubly-Orthogonal (`ort2`) Minimal-Defect Witness at `n = 33`

Constructs and kernel-verifies an explicit `64`-point (`2 * 33 - 2`) no-three-in-line
configuration on `Fin 33 × Fin 33` belonging to Flammenkamp's strict `ort2` (`+`) symmetry class,
and combines it with `card_le_four_mul_of_doubleOrthoInvariant_proof` to settle the exact minimal defect
`2 * 33 - D_ort2(33) = 2` (`D_ort2(33) = 64`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

/-- Explicit `64`-point coordinate list on the `33 × 33` grid with strict `ort2` symmetry. -/
def witnessCoords33 : List (ℕ × ℕ) := [
  (0, 7), (0, 25), (1, 11), (1, 21), (2, 4), (2, 28), (3, 9), (3, 23),
  (4, 13), (4, 19), (5, 1), (5, 31), (6, 15), (6, 17), (7, 6), (7, 26),
  (8, 10), (8, 22), (9, 8), (9, 24), (10, 0), (10, 32), (11, 14), (11, 18),
  (12, 12), (12, 20), (13, 16), (14, 2), (14, 30), (15, 3), (15, 29), (16, 5),
  (16, 27), (17, 3), (17, 29), (18, 2), (18, 30), (19, 16), (20, 12), (20, 20),
  (21, 14), (21, 18), (22, 0), (22, 32), (23, 8), (23, 24), (24, 10), (24, 22),
  (25, 6), (25, 26), (26, 15), (26, 17), (27, 1), (27, 31), (28, 13), (28, 19),
  (29, 9), (29, 23), (30, 4), (30, 28), (31, 11), (31, 21), (32, 7), (32, 25)
]

/-- Explicit `64`-point `Finset (Fin 33 × Fin 33)` witness at `n = 33`. -/
def witnessSet33 : Finset (Fin 33 × Fin 33) :=
  toGridFinset 33 witnessCoords33

/-- Pure-kernel certificate verification at `n = 33`, `card = 64`. -/
theorem witnessCert33_ok :
    checkStrictDoubleOrthoCert 33 64 witnessCoords33 = true :=
  rfl

/-- Exact minimal-defect resolution (`defect = 2`, maximum cardinality `64`) for strict `ort2`
and general `ort2` no-three-in-line configurations on `Fin 33 × Fin 33`. -/
theorem strictDoubleOrtho_order33_exact :
    (∃ S : Finset (Fin 33 × Fin 33),
      S.card = 64 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
    (∀ S : Finset (Fin 33 × Fin 33),
      IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 64) := by
  refine ⟨⟨witnessSet33, strictDoubleOrtho_of_cert witnessCert33_ok⟩, ?_⟩
  intro S hS hinv
  exact card_le_four_mul_of_doubleOrthoInvariant_proof (m := 16) (by decide) hS hinv

end TruthMines.Results.NoThreeInLine
