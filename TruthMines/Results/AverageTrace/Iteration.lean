module

public import TruthMines.Results.AverageTrace.Radial

/-!
# Reaching a separating scale
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {S X Y : ℝ}

def Reached (x y : Bits) (s d : ℕ) (S X : ℝ) :=
  20*log S ≤ X ∧ X ≤ 38*S ∧ ∃ r : ℕ, (r:ℝ)+2 ≤ X^3 ∧
    Pivot x y (localLength s) d (exp (-X)) (angular S) r (loss S X)

namespace Horizon

variable (h : Horizon p s R S) (hx : Pairing x y (localLength s) d)
include h hx

lemma begin_at : Reached x y s d S (20*log S) := by
  have hh : 160 ≤ 20*log S := by linarith [h.start]
  have hl : 20*log S ≤ 38*S := by linarith [log_le_sub_one_of_pos h.pos,h.pos]
  refine ⟨le_rfl,hl,0,?_,initial_pivot hx (exp_pos _) ((h.small le_rfl).trans (by norm_num))
    (by linarith [h.large] : 1 ≤ 100*S) ?_ h.allowance _ _⟩
  · rw [Nat.cast_zero]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 160) hh 3]
  linarith [h.length,Nat.cast_nonneg (α := ℝ) (localLength s)]

lemma proceed (hX : Reached x y s d S X) (hl : X < 21*S) :
    Reached x y s d S (9/5*X) := by
  obtain ⟨ht,hu,r,hr,hp⟩ := hX
  have hh : X ≤ 9/5*X := by linarith [h.start]
  have hy : 9/5*X ≤ 38*S := by linarith [h.pos]
  have hr' := h.rank_le ht (by linarith [h.pos]) hr
  have hm := h.small ht
  have H := h.room (exp_pos _) (hm.trans (by norm_num))
  refine ⟨ht.trans hh,hy,4*(r+1),rank_step hr,?_⟩
  refine (hp.step hx H hr' (exp_pos _) (exp_le_exp.mpr (neg_le_neg hh)) hm
    (h.angular_ok ht hh le_rfl) (h.loss_large.trans (h.loss_lower ht))
    (exp_le_exp.mpr (by linarith [h.loss_lower ht,h.long_loss,h.pos])) ?_).weaker (h.loss_step X)
  refine le_trans ?_ (h.size.trans (exp_le_exp.mpr (h.loss_lower ht)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.one (by omega)) (by positivity)

lemma reach :
    ∃ X, Reached x y s d S X ∧ 21*S ≤ X := by
  by_contra! hn
  have hi (j : ℕ) : ∃ X, Reached x y s d S X ∧ (j:ℝ) ≤ X := by
    induction j with
    | zero => exact ⟨_,h.begin_at hx,by rw [Nat.cast_zero]; linarith [h.start]⟩
    | succ j ih =>
      obtain ⟨X,hX,hj⟩ := ih
      exact ⟨_,h.proceed hx hX (hn _ hX),by rw [Nat.cast_succ]; linarith [h.start,hX.1]⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (21*S)
  obtain ⟨X,hX,hj'⟩ := hi j
  exact hj.not_ge (hj'.trans (hn _ hX).le)

end Horizon

end

end TruthMines.Results.AverageTrace
