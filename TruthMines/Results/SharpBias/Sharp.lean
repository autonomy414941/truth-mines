module

public import TruthMines.Results.SharpBias.Diagonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The optimal comparison holds separately over each finite field. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset
noncomputable section

variable {F I J O : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]

theorem diag_bias (F : Type) [Field F] [Fintype F] (r : ℕ) :
    bias (diag F r) =
      ((2 * Fintype.card F - 1 : ℝ) / (Fintype.card F : ℝ)^2)^r := by
  have hp : 1 ≤ 2 * Fintype.card F := by have := Fintype.card_pos (α := F); omega
  rw [bias, diag_count_proof, Fintype.card_fin, div_pow, ← pow_mul, two_mul r,
    Nat.cast_pow, Nat.cast_sub hp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

theorem diag_ar_proof (F : Type) [Field F] [Fintype F] (r : ℕ) :
    analyticRank (diag F r) = factor F * r := by
  rw [analyticRank, diag_bias, Real.log_pow, factor]
  ring

variable [Fintype O] [DecidableEq I]

theorem bias_le_proof {T : O → I → J → F} {r : ℕ} (h : GeomAtLeast T r) :
    bias T ≤ bias (diag F r) := by
  have hp : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  obtain ⟨hi,hj⟩ := h.sides
  rw [bias, bias, diag_count_proof, Fintype.card_fin]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show Fintype.card I + Fintype.card J =
      (Fintype.card I - r + (Fintype.card J - r)) + (r+r) by omega, pow_add _ _ (r+r),
    ← mul_assoc, mul_comm ((↑((2 * Fintype.card F - 1)^r : ℕ)) : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast count_le_proof h

/-- Sharp lower bound on analytic rank at geometric rank at least r. -/
theorem analyticRank_ge_proof {T : O → I → J → F} {r : ℕ} (h : GeomAtLeast T r) :
    factor F * r ≤ analyticRank T := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hp : 0 < zeroCount T := by
    rw [count_sum]
    exact sum_pos (fun _ _ => pow_pos Fintype.card_pos _) univ_nonempty
  have hb : 0 < bias T := by unfold bias; positivity
  rw [← diag_ar_proof, analyticRank, analyticRank]
  apply div_le_div_of_nonneg_right _ (Real.log_pos hq).le
  exact neg_le_neg ((Real.log_le_log_iff hb (hb.trans_le (bias_le_proof h))).mpr (bias_le_proof h))

end
end TruthMines.Results.SharpBias
