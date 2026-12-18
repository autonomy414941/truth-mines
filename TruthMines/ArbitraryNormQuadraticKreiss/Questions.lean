import TruthMines.ArbitraryNormQuadraticKreiss.Main

/-!
# Named Questions and Frontier for the Optimal 2D Arbitrary-Norm Kreiss Constant

This module registers for `#frontier` our unconditional Lean 4 resolution of the two-dimensional
arbitrary-norm Kreiss matrix constant (`C(2) = 4`):

* `ExactArbitraryNormQuadraticKreissConstant` (**proved**):
  1. On any complex Banach space `E`, every bounded linear operator `A` satisfying
     `IsKreissBounded A K` (`1 ≤ K`) and annihilated by a quadratic polynomial satisfies the sharp
     uniform power bound `‖A ^ k‖ ≤ 4 * K` for all `k : ℕ`.
  2. For every complex normed space `E` of dimension `2`, the operator-norm Kreiss multiplier
     supremum equals `normKreissMultiplier E = 4` (independent of the choice of norm).
  3. The universal two-dimensional arbitrary-norm Kreiss constant satisfies
     `arbitraryNormKreissConstant 2 = 4 < ENNReal.ofReal (2 * Real.exp 1)`, strictly improving
     Spijker's (*BIT* 31, 1991, 551–555) `e · N` bound at `N = 2` (and closing the
     `4 ≤ C(2) ≤ 128599 / 25920` gap from `TruthMines.QuadraticKreissPowerBounds`).

Note: `NilpotentLowerBounds.lean` and `QuadraticSharpBanach.lean` prove the Banach-space and
finite-dimensional theorems universe-polymorphically over `Type u`; the frontier proposition below
instantiates `Type 0` so that it lives in `Prop` with no universe parameters.
-/

set_option autoImplicit false

open scoped ENNReal
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.ArbitraryNormQuadraticKreiss

/-! ## Settled question -/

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

/-- Proof of `ExactArbitraryNormQuadraticKreissConstant`. -/
theorem exactArbitraryNormQuadraticKreissConstant_proved :
    ExactArbitraryNormQuadraticKreissConstant := by
  refine ⟨fun E _ _ _ A K hquad hK1 hA k =>
      norm_pow_le_four_mul_banach_quadratic hquad hK1 hA k,
    fun E _ _ _ => ⟨fun hle => ⟨powerSup_div_kreissConstant_le_four_of_finrank_le_two hle,
      normKreissMultiplier_le_four_of_finrank_le_two hle⟩,
      four_le_normKreissMultiplier_of_two_le_finrank,
      normKreissMultiplier_eq_four_of_finrank_eq_two⟩,
    arbitraryNormKreissConstant_two,
    arbitraryNormKreissConstant_two_lt_spijker⟩

end TruthMines.ArbitraryNormQuadraticKreiss
