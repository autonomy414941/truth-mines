module

public import TruthMines.Results.AverageTrace.Rank

/-!
# Angular slack for an almost quadratic step
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {S X Y : ℝ}

namespace Horizon

variable (h : Horizon p s R S)
include h

lemma small (hX : 20*log S ≤ X) : exp (-X) ≤ 1/100 := by
  rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith [add_one_le_exp X,h.start]

lemma angular_ok (hX : 20*log S ≤ X) (hY : X ≤ Y) (hy : Y ≤ 9/5*X) :
    2*(exp (-Y)+10^7*exp (-X))^2 ≤ angular S*exp (-Y) := by
  have he : exp (-Y) ≤ exp (-X) := exp_le_exp.mpr (by linarith)
  have hc : exp (-X/5) ≤ (S^4)⁻¹ := by
    refine le_trans (b := exp (-(4*log S))) (exp_le_exp.mpr (by linarith)) ?_
    have hh := exp_nat_mul (log S) 4
    rw [exp_log h.pos] at hh
    norm_num at hh
    rw [exp_neg,hh]
  have hs : exp (-X)^2 ≤ (S^4)⁻¹*exp (-Y) := by
    rw [sq,← exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith
  refine le_trans (b := 2*(exp (-X)+10^7*exp (-X))^2) (by gcongr) ?_
  unfold angular
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 10^16),
    sq_nonneg (exp (-X))]

lemma loss_step (X : ℝ) : 10^28*loss S X ≤ loss S (9/5*X) := by
  have hh : (10:ℝ)^28 ≤ (9/5)^110 := by norm_num
  have hs := h.pos
  rw [loss,loss,show 9/5*X/80 = 9/5*(X/80) by ring,mul_pow,mul_left_comm (10^28)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)

lemma rank_le (hX : 20*log S ≤ X) (hx : X ≤ 40*S) (hr : (r:ℝ)+2 ≤ X^3) :
    r ≤ R := by
  have he : X^3 ≤ (40*S)^3 := pow_le_pow_left₀ (by linarith [h.start]) hx _
  exact_mod_cast (show (r:ℝ) ≤ R by linarith [h.rank])

omit h in
lemma rank_step (hr : (r:ℝ)+2 ≤ X^3) :
    (↑(4*(r+1):ℕ):ℝ)+2 ≤ (9/5*X)^3 := by
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) r]

end Horizon

end

end TruthMines.Results.AverageTrace
