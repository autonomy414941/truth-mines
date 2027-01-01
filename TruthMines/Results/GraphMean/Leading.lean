module

public import TruthMines.Results.GraphMean.Cubic
public import TruthMines.Results.GraphMean.Window

/-!
# Recovering the unshifted leading row on a short arc
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

lemma bend_power (h : Window n s) (hj : j < n) (hz : ‖z‖ = 1)
    (ht : ‖1-z‖ ≤ 5*(1/(10*s))) : exp (-64) ≤ ‖bend z‖^j := by
  have hs := h.pos
  have ha : 1/(s:ℝ)^4 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ h.one
  have hb : (5*(1/(10*(s:ℝ))))^4 = 1/(s:ℝ)^4/16 := by ring
  have hu : exp (-(1/(s:ℝ)^4)) ≤ ‖bend z‖ := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) ht 4
    rw [hb] at hh
    linarith [(bend_bounds hz).2.2,(radial_gap (by positivity) ha).1,show 0 ≤ 1/(s:ℝ)^4 by positivity]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hu j)
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr hj.le).trans h.upper_real

lemma leading_arc (h : Window n s) {D : Row} (hj : j < n)
    (hD : ∀ i, ‖D i‖ ≤ 1) (he : ∀ i < j, D i = 0) (hd : ‖D j‖ = 1) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧ ‖1-v‖ ≤ 5/(s:ℝ) ∧
      exp (-(10^6*(s:ℝ))) ≤ ‖∑ i ∈ range n, v^i*D i‖ := by
  obtain ⟨Q,hQ⟩ := bend_poly D n j
  have hm (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval z‖ ≤ exp 100 := by
    rw [hQ]
    exact (bend_series hD n j hz).trans (by linarith [add_one_le_exp 100])
  have hs : exp (-100) ≤ ‖Q.eval 0‖ := by
    rw [hQ,sub_zero,one_pow,one_mul,show bend 0 = 0 by simp [bend],series_zero hj,hd]
    exact exp_le_one_iff.mpr (by norm_num)
  have hp := h.pos
  have ha : 1/(10*(s:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [h.one]
  obtain ⟨z,hz,ht,hb⟩ := arc_base (by positivity) ha (by norm_num) Q hm hs
  rw [hQ,norm_mul,norm_pow,show 400*100/(1/(10*(s:ℝ))) = 400000*s by rw [div_div_eq_mul_div]; ring] at hb
  refine ⟨bend z,(bend_bounds hz).1,(bend_dist hz).trans ?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)
    refine hh.trans ?_
    rw [show 3*(5*(1/(10*(s:ℝ)))) = (3/2)/s by ring]
    gcongr
    norm_num
  have h₁ : ‖1-z‖^4 ≤ 1 := pow_le_one₀ (norm_nonneg _) (ht.trans (by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [h.one]))
  have h₂ := hb.trans (mul_le_of_le_one_left (norm_nonneg _) h₁)
  rw [series_expand hj.le he,norm_mul,norm_pow]
  have h₃ := mul_le_mul (bend_power h hj hz ht) h₂ (exp_pos _).le (by positivity)
  rw [← exp_add] at h₃
  exact le_trans (exp_le_exp.mpr (by linarith [h.one])) h₃

end

end TruthMines.Results.GraphMean
