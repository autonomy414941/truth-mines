module

public import TruthMines.Results.HyperDeck.Annulus

/-!
# Truncation of the two Cauchy kernels
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real

variable {K : ℕ} {q L : ℝ} {w u : ℂ}

open Metric

variable {f : ℂ → ℂ}

lemma truncate {c : ℕ → ℂ} {g : ℕ → ℂ → ℂ}
    (hq : 0 < q) (hf : CircleIntegrable f 0 q)
    (hg : ∀ i ∈ range K, ContinuousOn (g i) (sphere 0 q))
    (h : ∀ w, ‖w‖ = q → q*‖f w - ∑ i ∈ range K, c i*g i w‖ ≤ L) :
    ‖contour q f - ∑ i ∈ range K, c i*contour q (g i)‖ ≤ L := by
  have hh (i : ℕ) (hi : i ∈ range K) :
      CircleIntegrable (fun w => c i*g i w) 0 q :=
    (continuousOn_const.mul (hg i hi)).circleIntegrable hq.le
  let G (w : ℂ) := ∑ i ∈ range K, c i*g i w
  have he : contour q G = ∑ i ∈ range K, c i*contour q (g i) := by
    unfold G contour
    rw [circleIntegral.integral_fun_sum (f := fun i w => c i*g i w) hh,mul_sum]
    exact sum_congr rfl fun i _ => by rw [circleIntegral.integral_const_mul,mul_left_comm]
  have hi : CircleIntegrable G 0 q := CircleIntegrable.fun_sum _ hh
  rw [← he,contour,contour,← mul_sub,← circleIntegral.integral_sub hf hi]
  have ht := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c := (0:ℂ)) (f := fun w => f w - G w) (C := L/q) hq.le
    (fun w hw => (le_div_iff₀' hq).mpr (h w (mem_sphere_zero_iff_norm.mp hw)))
  rwa [mul_div_cancel₀ _ hq.ne'] at ht

lemma outer_expansion (K : ℕ) (f : ℂ → ℂ) (hw : w ≠ 0) (hne : w ≠ u) :
    cauchy f u w - ∑ i ∈ range K, u^i * (f w*(w⁻¹)^(i+1)) =
      f w * (u*w⁻¹)^K / (w-u) := by
  rw [show (∑ i ∈ range K, u^i * (f w*(w⁻¹)^(i+1))) =
      (∑ i ∈ range K, (u*w⁻¹)^i) * f w * w⁻¹ by
        simp only [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_pow,pow_succ]
        ring,
    geom_sum_eq (show u*w⁻¹ ≠ 1 by rw [← div_eq_mul_inv,ne_eq,div_eq_one_iff_eq hw]; exact Ne.symm hne)]
  rw [show u*w⁻¹-1 = -(w-u)/w by field_simp; ring,cauchy]
  have hh := sub_ne_zero.mpr hne
  field_simp
  ring

lemma inner_expansion (K : ℕ) (f : ℂ → ℂ) (hu : u ≠ 0) (hne : w ≠ u) :
    cauchy f u w - ∑ i ∈ range K, (u⁻¹)^(i+1) * (-(f w*w^i)) =
      f w * (w*u⁻¹)^K / (w-u) := by
  rw [show (∑ i ∈ range K, (u⁻¹)^(i+1) * (-(f w*w^i))) =
      (∑ i ∈ range K, (w*u⁻¹)^i) * (-f w) * u⁻¹ by
        simp only [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_pow,pow_succ]
        ring,
    geom_sum_eq (show w*u⁻¹ ≠ 1 by rw [← div_eq_mul_inv,ne_eq,div_eq_one_iff_eq hu]; exact hne)]
  rw [show w*u⁻¹-1 = (w-u)/u by field_simp,cauchy]
  have hh := sub_ne_zero.mpr hne
  field_simp
  ring

end

end TruthMines.Results.HyperDeck
