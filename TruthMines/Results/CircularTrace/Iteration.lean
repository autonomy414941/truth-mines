module

public import TruthMines.Results.CircularTrace.Scale

/-!
# Separating individual continuations at a reduced aperture
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

/-- M pays for the smaller aperture. K can also pay for a small
initial signal, as happens with a second deletion direction. -/
def Stage {ι : Type} [Inhabited ι] [Marks ι] (x y : List ι) (N d M : ℕ) (K S X : ℝ) :=
  20*log S ≤ X ∧ X ≤ 38*S ∧ ∃ r : ℕ, (r:ℝ)+2 ≤ X^3 ∧
    Pivot x y N d (exp (-X)/M) (angular S/M) r (K*loss S X)

namespace Plan

variable (h : Plan p n R M S)
include h

lemma after_step (ht : 20*log S ≤ X) (hu : Y ≤ 38*S) :
    exp (-(M*loss S X/2)) ≤ exp (-Y)/M := by
  rw [le_div_iff₀ h.count_pos,mul_comm]
  apply times_exp
  have hh : 100*S ≤ loss S X := h.long_loss.trans (h.loss_lower ht)
  have he := mul_le_mul_of_nonneg_left hh h.count_pos.le
  have hs := le_mul_of_one_le_left h.pos.le h.one_count
  have hm := le_mul_of_one_le_right h.count_pos.le h.one
  linarith

lemma start_at (hN : N ≤ n) (hx : Pairing x y N d) : Stage x y N d M M S (20*log S) := by
  have hh : 160 ≤ 20*log S := by linarith [h.start]
  have hl : 20*log S ≤ 38*S := by linarith [log_le_sub_one_of_pos h.pos,h.pos]
  have hm := h.count_pos
  have hs := (div_le_self (exp_pos _).le h.one_count).trans (h.small le_rfl)
  refine ⟨le_rfl,hl,0,?_,initial_pivot hx (by positivity) (hs.trans (by norm_num))
    (by linarith [h.large] : 1 ≤ 100*S) ?_ ?_ _ _⟩
  · rw [Nat.cast_zero]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 160) hh 3]
  · have hn : (N:ℝ) ≤ localLength n := by exact_mod_cast short hN
    linarith [h.length,Nat.cast_nonneg (α := ℝ) N]
  rw [div_div_eq_mul_div, mul_comm _ (M:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h.allowance hm.le

variable {ι : Type} [Inhabited ι] [Marks ι] {x y : List ι}
variable (hN : N ≤ n) (hx : Pairing x y N d) (hK : (M:ℝ) ≤ K)
include hN hx hK

lemma advance (hX : Stage x y N d M K S X) (hl : X < 21*S) :
    Stage x y N d M K S (9/5*X) := by
  obtain ⟨ht,hu,r,hr,hp⟩ := hX
  have hh : X ≤ 9/5*X := by linarith [h.start]
  have hy : 9/5*X ≤ 38*S := by linarith [h.pos]
  have hr' := h.rank_le ht (by linarith [h.pos]) hr
  have hm := h.small ht
  have H := h.room_small hN (exp_pos _) (hm.trans (by norm_num))
  have hs := (div_le_self (exp_pos _).le h.one_count).trans hm
  have hloss := h.loss_lower ht
  have hc' := h.one_count.trans hK
  have hp' : 0 ≤ loss S X := by linarith [h.loss_large]
  have he := hloss.trans (le_mul_of_one_le_left hp' hc')
  have hf := (exp_le_exp.mpr (show -(K*loss S X/2) ≤ -(M*loss S X/2) by
    linarith [mul_le_mul_of_nonneg_right hK hp'])).trans (h.after_step ht hy)
  have hc := h.count_pos
  refine ⟨ht.trans hh,hy,4*(r+1),Horizon.rank_step hr,?_⟩
  refine (hp.step hx H hr' (by positivity)
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hh)) hc.le) hs
    (h.scale_angle ht hh le_rfl) (h.loss_large.trans he) hf
    ((h.size_small hN hr').trans (exp_le_exp.mpr he))).weaker ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.loss_step X) (zero_le_one.trans hc')

lemma reached (h₀ : Stage x y N d M K S (20*log S)) :
    ∃ X, Stage x y N d M K S X ∧ 21*S ≤ X := by
  by_contra! hn
  have hi (j : ℕ) : ∃ X, Stage x y N d M K S X ∧ (j:ℝ) ≤ X := by
    induction j with
    | zero => exact ⟨_,h₀,by rw [Nat.cast_zero]; linarith [h.start]⟩
    | succ j ih =>
      obtain ⟨X,hX,hj⟩ := ih
      exact ⟨_,h.advance hN hx hK hX (hn _ hX),by rw [Nat.cast_succ]; linarith [h.start,hX.1]⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (21*S)
  obtain ⟨X,hX,hj'⟩ := hi j
  exact hj.not_ge (hj'.trans (hn _ hX).le)

end Plan

end

end TruthMines.Results.CircularTrace
