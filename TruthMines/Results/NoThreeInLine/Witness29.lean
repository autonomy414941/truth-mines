module

public import TruthMines.Results.NoThreeInLine.WitnessEngine

/-!
# Exact Strictly Doubly-Orthogonal (`ort2`) Minimal-Defect Witness at `n = 29`

Constructs and kernel-verifies an explicit `56`-point (`2 * 29 - 2`) no-three-in-line
configuration on `Fin 29 × Fin 29` belonging to Flammenkamp's strict `ort2` (`+`) symmetry class,
and combines it with `card_le_four_mul_of_doubleOrthoInvariant_proof` to settle the exact minimal defect
`2 * 29 - D_ort2(29) = 2` (`D_ort2(29) = 56`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

/-- Explicit `56`-point coordinate list on the `29 × 29` grid with strict `ort2` symmetry. -/
def witnessCoords29 : List (ℕ × ℕ) := [
  (0, 9), (0, 19), (1, 0), (1, 28), (2, 12), (2, 16), (3, 5), (3, 23),
  (4, 8), (4, 20), (5, 13), (5, 15), (6, 3), (6, 25), (7, 1), (7, 27),
  (8, 2), (8, 26), (9, 7), (9, 21), (10, 14), (11, 10), (11, 18), (12, 4),
  (12, 24), (13, 6), (13, 22), (14, 11), (14, 17), (15, 6), (15, 22), (16, 4),
  (16, 24), (17, 10), (17, 18), (18, 14), (19, 7), (19, 21), (20, 2), (20, 26),
  (21, 1), (21, 27), (22, 3), (22, 25), (23, 13), (23, 15), (24, 8), (24, 20),
  (25, 5), (25, 23), (26, 12), (26, 16), (27, 0), (27, 28), (28, 9), (28, 19)
]

/-- Explicit `56`-point `Finset (Fin 29 × Fin 29)` witness at `n = 29`. -/
def witnessSet29 : Finset (Fin 29 × Fin 29) :=
  toGridFinset 29 witnessCoords29

/-- Pure-kernel certificate verification at `n = 29`, `card = 56`. -/
theorem witnessCert29_ok :
    checkStrictDoubleOrthoCert 29 56 witnessCoords29 = true :=
  rfl

/-- Exact minimal-defect resolution (`defect = 2`, maximum cardinality `56`) for strict `ort2`
and general `ort2` no-three-in-line configurations on `Fin 29 × Fin 29`. -/
theorem strictDoubleOrtho_order29_exact :
    (∃ S : Finset (Fin 29 × Fin 29),
      S.card = 56 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
    (∀ S : Finset (Fin 29 × Fin 29),
      IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 56) := by
  refine ⟨⟨witnessSet29, strictDoubleOrtho_of_cert witnessCert29_ok⟩, ?_⟩
  intro S hS hinv
  exact card_le_four_mul_of_doubleOrthoInvariant_proof (m := 14) (by decide) hS hinv

end TruthMines.Results.NoThreeInLine
