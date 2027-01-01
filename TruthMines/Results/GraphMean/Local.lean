module

public import TruthMines.Results.GraphMean.Counting

/-!
# Near cancellation on a bidisk around the all-ones point
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

lemma high_power (hz : ‖z‖ ≤ 1/2) (hi : depth s ≤ i) :
    ‖z‖^i ≤ exp (-(10*(s:ℝ)^2)) := by
  have hh : (1:ℝ)/2 ≤ exp (-(1/2)) := by
    rw [exp_neg,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith [log_two_gt_d9]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hz.trans hh) i).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have ht := (Nat.cast_le (α := ℝ)).mpr hi
  simp only [depth,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at ht
  linarith

lemma low_or_high (h : Window n s) (hz : ‖z‖ ≤ 1/2) (hv : ‖v‖ ≤ 1/2)
    (hu : |X| ≤ exp (3*(s:ℝ)^2))
    (hl : i < depth s → j < depth s → |X| ≤ exp (-(2*(s:ℝ)^2))) :
    |X| * ‖z‖^i * ‖v‖^j ≤ exp (-(2*(s:ℝ)^2)) := by
  have hh : ‖z‖^i ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  have ht : ‖v‖^j ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  have he : exp (3*(s:ℝ)^2)*exp (-(10*(s:ℝ)^2)) ≤ exp (-(2*(s:ℝ)^2)) := by
    rw [← exp_add,exp_le_exp]
    linarith [h.sq,h.one]
  by_cases hi : i < depth s
  · have hb := mul_le_of_le_one_right (abs_nonneg X) hh
    by_cases hj : j < depth s
    · exact (mul_le_of_le_one_right (by positivity) ht).trans (hb.trans (hl hi hj))
    exact (mul_le_mul (hb.trans hu) (high_power hv (le_of_not_gt hj))
      (by positivity) (exp_pos _).le).trans he
  exact (mul_le_of_le_one_right (by positivity) ht).trans ((mul_le_mul hu
    (high_power hz (le_of_not_gt hi)) (by positivity) (exp_pos _).le).trans he)

lemma normalize (hδ : 0 < δ) (hz : ‖1-z‖ ≤ δ/2) :
    ∃ v : ℂ, ‖v‖ ≤ 1/2 ∧ z = 1+δ*v := by
  refine ⟨(z-1)/(δ:ℂ),?_,by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hδ.ne')]; ring⟩
  rw [norm_div,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,div_le_iff₀ hδ]
  linarith

lemma local_collision (h : Window n s) :
    ∃ P Q : Pattern (width s), P ≠ Q ∧ ∀ z v : ℂ, ‖1-z‖ ≤ radius s/2 → ‖1-v‖ ≤ radius s/2 →
      ‖block P z v - block Q z v‖ ≤ exp (-((s:ℝ)^2)) := by
  obtain ⟨P,Q,hne,hpq⟩ := h.collision
  refine ⟨P,Q,hne,fun z v hz hv => ?_⟩
  obtain ⟨α,hα,rfl⟩ := normalize h.radius_pos hz
  obtain ⟨β,hβ,rfl⟩ := normalize h.radius_pos hv
  rw [taylor,taylor,← sum_sub_distrib]
  trans (univ : Finset (Square (width s))).card * exp (-(2*(s:ℝ)^2))
  · refine (norm_sum_le_of_le _ (n := fun _ => exp (-(2*(s:ℝ)^2))) ?_).trans
      (by simp [nsmul_eq_mul])
    intro x _
    rw [← sub_mul,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,norm_pow,norm_pow]
    refine low_or_high h hα hβ ?_ (fun hi hj => hpq _ hi _ hj)
    rw [abs_le]
    constructor <;> linarith [h.weight_budget P x.1.val x.2.val,
      h.weight_budget Q x.1.val x.2.val,moment_nonneg P h.radius_pos.le x.1.val x.2.val,
      moment_nonneg Q h.radius_pos.le x.1.val x.2.val]
  simp only [card_univ,Square,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,← sq]
  have hh : (width s:ℝ)^2 ≤ exp s :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h.width_le) 2).trans h.square_le
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [h.sq]

end

end TruthMines.Results.GraphMean
