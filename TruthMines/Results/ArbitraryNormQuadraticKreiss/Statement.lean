module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Core.OperatorTheory.Kreiss

/-!
# Statements for the Optimal 2D Arbitrary-Norm Kreiss Constant (`C(2) = 4`)
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.Results.ArbitraryNormQuadraticKreiss

/-- **Exact Optimal Two-Dimensional Arbitrary-Norm Kreiss Matrix Constant (`C(2) = 4`)**:
1. On every complex Banach space `E`, any `K`-Kreiss-bounded (`1 ≤ K`) operator `A` annihilated by
   a quadratic polynomial satisfies `‖A ^ k‖ ≤ 4 * K` for all `k : ℕ`.
2. Every complex normed space `E` with `Module.finrank ℂ E = 2` satisfies
   `normKreissMultiplier E = 4` (with `normKreissMultiplier E ≤ 4` for `finrank ≤ 2` and
   `4 ≤ normKreissMultiplier E` for `2 ≤ finrank`).
3. `arbitraryNormKreissConstant 2 = 4` and
   `arbitraryNormKreissConstant 2 < ENNReal.ofReal (2 * Real.exp 1)`. -/
def ExactArbitraryNormQuadraticKreissConstant : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (K : ℝ),
    IsAnnihilatedByQuadratic A → 1 ≤ K → IsKreissBounded A K →
    ∀ k : ℕ, ‖A ^ k‖ ≤ 4 * K) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
    (Module.finrank ℂ E ≤ 2 →
      (∀ A : E →L[ℂ] E, kreissConstant A ≠ ⊤ → powerSup A / kreissConstant A ≤ 4) ∧
      normKreissMultiplier E ≤ 4) ∧
    (2 ≤ Module.finrank ℂ E → 4 ≤ normKreissMultiplier E) ∧
    (Module.finrank ℂ E = 2 → normKreissMultiplier E = 4)) ∧
  arbitraryNormKreissConstant 2 = 4 ∧
  arbitraryNormKreissConstant 2 < ENNReal.ofReal (2 * Real.exp 1)

/-- Claim asserting `ExactArbitraryNormQuadraticKreissConstant`. -/
def Claim.exactArbitraryNormQuadraticKreissConstant_proved : Prop :=
  ExactArbitraryNormQuadraticKreissConstant

end TruthMines.Results.ArbitraryNormQuadraticKreiss
