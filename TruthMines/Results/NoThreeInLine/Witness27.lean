module

public import TruthMines.Results.NoThreeInLine.WitnessEngine

/-!
# Exact Strictly Doubly-Orthogonal (`ort2`) Minimal-Defect Witness at `n = 27`

Constructs and kernel-verifies an explicit `52`-point (`2 * 27 - 2`) no-three-in-line
configuration on `Fin 27 × Fin 27` belonging to Flammenkamp's strict `ort2` (`+`) symmetry class,
and combines it with `card_le_four_mul_of_doubleOrthoInvariant_proof` to settle the exact minimal defect
`2 * 27 - D_ort2(27) = 2` (`D_ort2(27) = 52`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

/-- Explicit `52`-point coordinate list on the `27 × 27` grid with strict `ort2` symmetry. -/
def witnessCoords27 : List (ℕ × ℕ) := [
  (0, 11), (0, 15), (1, 10), (1, 16), (2, 3), (2, 23), (3, 9), (3, 17),
  (4, 5), (4, 21), (5, 7), (5, 19), (6, 1), (6, 25), (7, 12), (7, 14),
  (8, 8), (8, 18), (9, 0), (9, 26), (10, 4), (10, 22), (11, 13), (12, 2),
  (12, 24), (13, 6), (13, 20), (14, 2), (14, 24), (15, 13), (16, 4), (16, 22),
  (17, 0), (17, 26), (18, 8), (18, 18), (19, 12), (19, 14), (20, 1), (20, 25),
  (21, 7), (21, 19), (22, 5), (22, 21), (23, 9), (23, 17), (24, 3), (24, 23),
  (25, 10), (25, 16), (26, 11), (26, 15)
]

/-- Explicit `52`-point `Finset (Fin 27 × Fin 27)` witness at `n = 27`. -/
def witnessSet27 : Finset (Fin 27 × Fin 27) :=
  toGridFinset 27 witnessCoords27

/-- Pure-kernel certificate verification at `n = 27`, `card = 52`. -/
theorem witnessCert27_ok :
    checkStrictDoubleOrthoCert 27 52 witnessCoords27 = true :=
  rfl

/-- Exact minimal-defect resolution (`defect = 2`, maximum cardinality `52`) for strict `ort2`
and general `ort2` no-three-in-line configurations on `Fin 27 × Fin 27`. -/
theorem strictDoubleOrtho_order27_exact :
    (∃ S : Finset (Fin 27 × Fin 27),
      S.card = 52 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
    (∀ S : Finset (Fin 27 × Fin 27),
      IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 52) := by
  refine ⟨⟨witnessSet27, strictDoubleOrtho_of_cert witnessCert27_ok⟩, ?_⟩
  intro S hS hinv
  exact card_le_four_mul_of_doubleOrthoInvariant_proof (m := 13) (by decide) hS hinv

end TruthMines.Results.NoThreeInLine
