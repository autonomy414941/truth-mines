module

public import TruthMines.Results.AverageTrace.Horizon

/-!
# Rank and loss bounds throughout the induction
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

lemma room (ha : 0 < a) (ha' : a ≤ 1) : Room p a (angular S) R (localLength s) (capacity S) := by
  have hS := h.pos
  have hh : S ≤ S^4 := by simpa using h.power (show 1 ≤ 4 by decide)
  have ht := mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ S^4)
  refine ⟨ha,ha',by unfold angular; positivity,h.width,?_,?_⟩
  · unfold capacity
    linarith [add_one_le_exp (S^5),h.large]
  have hp : (rate p)⁻¹ ≤ exp S := by
    refine le_trans (b := S) ?_ (by linarith [add_one_le_exp S])
    rw [← one_div,div_le_iff₀ (rate_pos _)]
    linarith [h.retain]
  unfold capacity
  rw [div_eq_mul_inv]
  refine (mul_le_mul (mul_le_mul h.length (power_exp _ (by norm_num) _) (by positivity)
    (exp_pos _).le) hp (inv_nonneg.mpr (rate_pos _).le) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [h.cost_rank]

lemma size :
    2*((localLength s:ℝ)+1)*(capacity S)^(R+1) ≤ exp (S^21) := by
  have hS := h.pos
  have hN := h.length
  have hc : 2*((localLength s:ℝ)+1) ≤ exp (100*S) := by
    linarith [Nat.cast_nonneg (α := ℝ) (localLength s)]
  unfold capacity
  rw [← exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,Nat.cast_succ]
  have hh : S ≤ S^9 := by simpa using h.power (show 1 ≤ 9 by decide)
  linarith only [mul_le_mul_of_nonneg_right h.cost_rank (by positivity : 0 ≤ S^5),
    h.power (show 10 ≤ 21 by decide),hh,mul_le_mul_of_nonneg_right h.large
    (by positivity : 0 ≤ S^9),show (0:ℝ) ≤ S^9 by positivity]

lemma at_start : exp (20*log S) = S^20 := by
  simpa only [Nat.cast_ofNat,exp_log h.pos] using exp_nat_mul (log S) 20

lemma allowance :
    400*(100*S)/exp (-(20*log S)) ≤ loss S (20*log S) := by
  have hs := h.pos
  have ht : (2:ℝ)^110 ≤ (20*log S/80)^110 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [h.start]) 110
  rw [loss,exp_neg,h.at_start,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ S^21),
    show (0:ℝ) ≤ S^21 by positivity]

lemma loss_lower (hX : 20*log S ≤ X) : S^21 ≤ loss S X := by
  have hs := h.pos
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.start]))

lemma loss_upper (hX : 20*log S ≤ X) (hx : X ≤ 40*S) : 100*loss S X ≤ S^131 := by
  have hs := h.pos
  have ht : (X/80)^110 ≤ (S/2)^110 := pow_le_pow_left₀ (by linarith [h.start])
    (by linarith) _
  rw [loss,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 100*S^21)).trans ?_
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [show (0:ℝ) ≤ S^131 by positivity]

lemma loss_large : 10^40 ≤ S^21 := by
  have hh := h.power (show 1 ≤ 21 by decide)
  exact h.large.trans (by simpa using hh)

lemma long_loss : 100*S ≤ S^21 := by
  have hh := mul_le_mul_of_nonneg_right h.large h.pos.le
  linarith [h.power (show 2 ≤ 21 by decide),h.pos]

end Horizon

end

end TruthMines.Results.AverageTrace
