module

public import TruthMines.Results.NoThreeInLine.WitnessEngine

/-!
# Exact Strictly Doubly-Orthogonal (`ort2`) Minimal-Defect Witness at `n = 35`

Constructs and kernel-verifies an explicit `68`-point (`2 * 35 - 2`) no-three-in-line
configuration on `Fin 35 × Fin 35` belonging to Flammenkamp's strict `ort2` (`+`) symmetry class,
and combines it with `card_le_four_mul_of_doubleOrthoInvariant_proof` to settle the exact minimal defect
`2 * 35 - D_ort2(35) = 2` (`D_ort2(35) = 68`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

/-- Explicit `68`-point coordinate list on the `35 × 35` grid with strict `ort2` symmetry. -/
def witnessCoords35 : List (ℕ × ℕ) := [
  (0, 16), (0, 18), (1, 13), (1, 21), (2, 11), (2, 23), (3, 4), (3, 30),
  (4, 10), (4, 24), (5, 7), (5, 27), (6, 0), (6, 34), (7, 2), (7, 32),
  (8, 12), (8, 22), (9, 8), (9, 26), (10, 5), (10, 29), (11, 9), (11, 25),
  (12, 3), (12, 31), (13, 6), (13, 28), (14, 17), (15, 15), (15, 19), (16, 1),
  (16, 33), (17, 14), (17, 20), (18, 1), (18, 33), (19, 15), (19, 19), (20, 17),
  (21, 6), (21, 28), (22, 3), (22, 31), (23, 9), (23, 25), (24, 5), (24, 29),
  (25, 8), (25, 26), (26, 12), (26, 22), (27, 2), (27, 32), (28, 0), (28, 34),
  (29, 7), (29, 27), (30, 10), (30, 24), (31, 4), (31, 30), (32, 11), (32, 23),
  (33, 13), (33, 21), (34, 16), (34, 18)
]

/-- Explicit `68`-point `Finset (Fin 35 × Fin 35)` witness at `n = 35`. -/
def witnessSet35 : Finset (Fin 35 × Fin 35) :=
  toGridFinset 35 witnessCoords35

/-- Pure-kernel certificate verification at `n = 35`, `card = 68`. -/
theorem witnessCert35_ok :
    checkStrictDoubleOrthoCert 35 68 witnessCoords35 = true :=
  rfl

/-- Exact minimal-defect resolution (`defect = 2`, maximum cardinality `68`) for strict `ort2`
and general `ort2` no-three-in-line configurations on `Fin 35 × Fin 35`. -/
theorem strictDoubleOrtho_order35_exact :
    (∃ S : Finset (Fin 35 × Fin 35),
      S.card = 68 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
    (∀ S : Finset (Fin 35 × Fin 35),
      IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 68) := by
  refine ⟨⟨witnessSet35, strictDoubleOrtho_of_cert witnessCert35_ok⟩, ?_⟩
  intro S hS hinv
  exact card_le_four_mul_of_doubleOrthoInvariant_proof (m := 17) (by decide) hS hinv

end TruthMines.Results.NoThreeInLine
