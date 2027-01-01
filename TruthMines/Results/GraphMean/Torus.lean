module

public import TruthMines.Results.GraphMean.Local
public import TruthMines.Results.GraphMean.Damping
public import TruthMines.Results.GraphMean.Spectrum

/-!
# Uniform smallness on the three-dimensional torus

For frequencies close to 1, factor out the homogeneous tail variable.
The two ratios then fall inside the bidisk of near cancellation.
Elsewhere at least one of the three margins gives Gaussian decay.
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

lemma ratio_bound (h : Window n s) (hw : ‖1-w‖ ≤ radius s/8) :
    w ≠ 0 ∧ ∀ z : ℂ, ‖1-z‖ ≤ radius s/8 → ‖1-z/w‖ ≤ radius s/2 := by
  have hh := norm_sub_norm_le (1:ℂ) w
  rw [norm_one] at hh
  have hu : 1/2 ≤ ‖w‖ := by linarith [h.small]
  have hp : 0 < ‖w‖ := by linarith
  refine ⟨norm_pos_iff.mp hp,fun z hz => ?_⟩
  rw [one_sub_div (norm_pos_iff.mp hp),norm_div,div_le_iff₀ hp]
  have he := norm_sub_le_norm_sub_add_norm_sub w 1 z
  rw [norm_sub_rev w 1] at he
  nlinarith [h.radius_pos]

lemma near_patch (h : Window n s) (p : Parameter) {P Q : Pattern (width s)}
    (hl : ∀ a b : ℂ, ‖1-a‖ ≤ radius s/2 → ‖1-b‖ ≤ radius s/2 →
      ‖block P a b - block Q a b‖ ≤ exp (-((s:ℝ)^2)))
    (hz : ‖z‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hz' : ‖1-z‖ ≤ radius s/8) (hv' : ‖1-v‖ ≤ radius s/8) (hw' : ‖1-w‖ ≤ radius s/8) :
    ‖surface (patch n (s^4) P) z v w - surface (patch n (s^4) Q) z v w‖ ≤
      (n:ℝ)^2 * exp (-(attenuation p*(s:ℝ)^2)) := by
  obtain ⟨hne,hr⟩ := ratio_bound h hw'
  rw [factor_patch h.room P z v hne,factor_patch h.room Q z v hne,← mul_sub,norm_mul]
  have hh : ‖z^(s^4)*v^(s^4)*w^(n-(2*s^4+2))‖ ≤ 1 := by
    simp only [norm_mul,norm_pow]
    exact triple_bound (by positivity) (by positivity) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hz) (pow_le_one₀ (norm_nonneg _) hv)
      (pow_le_one₀ (norm_nonneg _) hw) (Or.inl (pow_le_one₀ (norm_nonneg _) hz))
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans
    ((hl _ _ (hr z hz') (hr v hv')).trans ?_)
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by exact_mod_cast h.npos)))
  rw [exp_le_exp,neg_le_neg_iff]
  exact mul_le_of_le_one_left (sq_nonneg _) (attenuation_le p)

lemma torus_collision (h : Window n s) (p : Parameter) :
    ∃ G F : Graph n, G ≠ F ∧ jointDistance n (byLength p G) (byLength p F) ≤
      (n:ℝ)^5 * exp (-(attenuation p*(s:ℝ)^2)) := by
  obtain ⟨P,Q,hne,hl⟩ := local_collision h
  refine ⟨_,_,patch_ne h.room hne,?_⟩
  rw [show (n:ℝ)^5 = (n:ℝ)^3*(n:ℝ)^2 by ring,mul_assoc]
  apply joint_bound h.npos
  intro z v w hz hv hw
  rw [transfer,transfer,← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rate_pos p)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (rate_pos p).le (rate_lt p).le)).trans ?_
  by_cases ht : radius s/8 ≤ ‖1-channel p z‖ ∨ radius s/8 ≤ ‖1-channel p v‖ ∨
      radius s/8 ≤ ‖1-channel p w‖
  · exact far_patch h P Q hz hv hw ht
  push Not at ht
  exact near_patch h p hl (channel_unit p hz) (channel_unit p hv) (channel_unit p hw)
    ht.1.le ht.2.1.le ht.2.2.le

open Filter in
lemma close_pair (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∃ G F : Graph n, G ≠ F ∧
      jointDistance n (byLength p G) (byLength p F) ≤ exp (-(attenuation p/16 * √(n:ℝ))) := by
  have hp := attenuation_pos p
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_mul hp 2)
  filter_upwards [window_eventually N] with n hn
  obtain ⟨s,h,hs⟩ := hn
  obtain ⟨G,F,hne,hh⟩ := torus_collision h p
  refine ⟨G,F,hne,hh.trans ?_⟩
  have he : (n:ℝ)^5 ≤ exp s := by linarith [h.overhead,exp_pos s]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hu := mul_le_mul_of_nonneg_left (hN s hs) (Nat.cast_nonneg (α := ℝ) s)
  linarith [mul_le_mul_of_nonneg_left h.sqrt_bounds.2 hp.le]

end

end TruthMines.Results.GraphMean
