import TruthMines.SharpBias.Diagonal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The optimal comparison holds separately over each finite field. -/

namespace TruthMines.SharpBias
open Finset
noncomputable section

variable {F I J O : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]

/-- Probability of the zero contraction on two uniform inputs. -/
def bias (T : O → I → J → F) : ℝ :=
  (zeroCount T : ℝ) / (Fintype.card F : ℝ) ^ (Fintype.card I + Fintype.card J)

def analyticRank (T : O → I → J → F) : ℝ :=
  -Real.log (bias T) / Real.log (Fintype.card F)

def factor (F : Type) [Field F] [Fintype F] : ℝ :=
  -Real.log ((2 * Fintype.card F - 1 : ℝ) / (Fintype.card F : ℝ)^2) /
    Real.log (Fintype.card F)

theorem diag_bias (F : Type) [Field F] [Fintype F] (r : ℕ) :
    bias (diag F r) =
      ((2 * Fintype.card F - 1 : ℝ) / (Fintype.card F : ℝ)^2)^r := by
  have hp : 1 ≤ 2 * Fintype.card F := by have := Fintype.card_pos (α := F); omega
  rw [bias, diag_count, Fintype.card_fin, div_pow, ← pow_mul, two_mul r,
    Nat.cast_pow, Nat.cast_sub hp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

theorem diag_ar (F : Type) [Field F] [Fintype F] (r : ℕ) :
    analyticRank (diag F r) = factor F * r := by
  rw [analyticRank, diag_bias, Real.log_pow, factor]
  ring

variable [Fintype O] [DecidableEq I]

theorem bias_le {T : O → I → J → F} {r : ℕ} (h : GeomAtLeast T r) :
    bias T ≤ bias (diag F r) := by
  have hp : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  obtain ⟨hi,hj⟩ := h.sides
  rw [bias, bias, diag_count, Fintype.card_fin]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show Fintype.card I + Fintype.card J =
      (Fintype.card I - r + (Fintype.card J - r)) + (r+r) by omega, pow_add _ _ (r+r),
    ← mul_assoc, mul_comm ((↑((2 * Fintype.card F - 1)^r : ℕ)) : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast count_le h

/-- Sharp lower bound on analytic rank at geometric rank at least r. -/
theorem analyticRank_ge {T : O → I → J → F} {r : ℕ} (h : GeomAtLeast T r) :
    factor F * r ≤ analyticRank T := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hp : 0 < zeroCount T := by
    rw [count_sum]
    exact sum_pos (fun _ _ => pow_pos Fintype.card_pos _) univ_nonempty
  have hb : 0 < bias T := by unfold bias; positivity
  rw [← diag_ar, analyticRank, analyticRank]
  apply div_le_div_of_nonneg_right _ (Real.log_pos hq).le
  exact neg_le_neg ((Real.log_le_log_iff hb (hb.trans_le (bias_le h))).mpr (bias_le h))

end
end TruthMines.SharpBias
