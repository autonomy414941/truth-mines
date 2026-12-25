module

public import TruthMines.Results.NoThreeInLine.WitnessEngine

/-!
# Exact Strictly Doubly-Orthogonal (`ort2`) Minimal-Defect Witness at `n = 31`

Constructs and kernel-verifies an explicit `60`-point (`2 * 31 - 2`) no-three-in-line
configuration on `Fin 31 × Fin 31` belonging to Flammenkamp's strict `ort2` (`+`) symmetry class,
and combines it with `card_le_four_mul_of_doubleOrthoInvariant_proof` to settle the exact minimal defect
`2 * 31 - D_ort2(31) = 2` (`D_ort2(31) = 60`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

/-- Explicit `60`-point coordinate list on the `31 × 31` grid with strict `ort2` symmetry. -/
def witnessCoords31 : List (ℕ × ℕ) := [
  (0, 10), (0, 20), (1, 7), (1, 23), (2, 14), (2, 16), (3, 6), (3, 24),
  (4, 11), (4, 19), (5, 13), (5, 17), (6, 4), (6, 26), (7, 12), (7, 18),
  (8, 3), (8, 27), (9, 0), (9, 30), (10, 1), (10, 29), (11, 9), (11, 21),
  (12, 5), (12, 25), (13, 2), (13, 28), (14, 8), (14, 22), (16, 8), (16, 22),
  (17, 2), (17, 28), (18, 5), (18, 25), (19, 9), (19, 21), (20, 1), (20, 29),
  (21, 0), (21, 30), (22, 3), (22, 27), (23, 12), (23, 18), (24, 4), (24, 26),
  (25, 13), (25, 17), (26, 11), (26, 19), (27, 6), (27, 24), (28, 14), (28, 16),
  (29, 7), (29, 23), (30, 10), (30, 20)
]

/-- Explicit `60`-point `Finset (Fin 31 × Fin 31)` witness at `n = 31`. -/
def witnessSet31 : Finset (Fin 31 × Fin 31) :=
  toGridFinset 31 witnessCoords31

/-- Pure-kernel certificate verification at `n = 31`, `card = 60`. -/
theorem witnessCert31_ok :
    checkStrictDoubleOrthoCert 31 60 witnessCoords31 = true :=
  rfl

/-- Exact minimal-defect resolution (`defect = 2`, maximum cardinality `60`) for strict `ort2`
and general `ort2` no-three-in-line configurations on `Fin 31 × Fin 31`. -/
theorem strictDoubleOrtho_order31_exact :
    (∃ S : Finset (Fin 31 × Fin 31),
      S.card = 60 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
    (∀ S : Finset (Fin 31 × Fin 31),
      IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 60) := by
  refine ⟨⟨witnessSet31, strictDoubleOrtho_of_cert witnessCert31_ok⟩, ?_⟩
  intro S hS hinv
  exact card_le_four_mul_of_doubleOrthoInvariant_proof (m := 15) (by decide) hS hinv

end TruthMines.Results.NoThreeInLine
