module

public import TruthMines.Results.SquarefulTriples.MomentKernel

/-!
# A uniform two-term expansion for each moment
-/

open Filter Finset Real Topology MeasureTheory

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {P : ℕ → Prop} {p : ℕ} {a b L R t : ℝ}

lemma Expansion.slice_bound (h : Expansion P a b L R) (hp : 0 < p) (ht : 0 < t) :
    |(∫ u in (0:ℝ)..1, sliceCount P p t u) - a*t^((1:ℝ)/2)*kernel p (1/2) -
      b*t^((1:ℝ)/3)*kernel p (1/3)| ≤ R*t^((1:ℝ)/5) := by
  let f := fun u : ℝ => sliceCount P p t u - a*t^((1:ℝ)/2)*(1-u^p)^((1:ℝ)/2) -
    b*t^((1:ℝ)/3)*(1-u^p)^((1:ℝ)/3)
  have he : ∀ u ∈ Set.uIoc (0:ℝ) 1, ‖f u‖ ≤ R*t^((1:ℝ)/5) := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
    obtain ⟨hv,hw⟩ := slice_limits hu' p
    have hs := h.estimate (t*(1-u^p)) (mul_nonneg ht.le hv)
    rw [mul_rpow ht.le hv, mul_rpow ht.le hv, ← mul_assoc, ← mul_assoc] at hs
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [slice_formula P hp ht hu']
    exact hs.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg ht.le hv)
      (mul_le_of_le_one_right ht.le hw) (by norm_num)) (h.pos.le.trans h.cap))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const he
  dsimp only [f] at hi
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub
      ((slice_integrable P p t).sub (kernel_scaled p (by norm_num) _))
      (kernel_scaled p (by norm_num) _),
    intervalIntegral.integral_sub (slice_integrable P p t) (kernel_scaled p (by norm_num) _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,sub_zero,abs_one,
    mul_one] at hi
  exact hi

theorem Expansion.moment_bound (h : Expansion P a b L R) (hp : 0 < p) (ht : 0 < t) :
    |moment P p t - a*kernel p (1/2)*t^((p:ℝ)⁻¹ + 1/2) -
      b*kernel p (1/3)*t^((p:ℝ)⁻¹ + 1/3)| ≤ R*t^((p:ℝ)⁻¹ + 1/5) := by
  have he := mul_le_mul_of_nonneg_left (h.slice_bound hp ht) (rpow_nonneg ht.le (p:ℝ)⁻¹)
  rw [← abs_of_pos (rpow_pos_of_pos ht (p:ℝ)⁻¹),← abs_mul] at he
  rw [moment_identity _ _ ht,rpow_add ht,rpow_add ht,rpow_add ht]
  rw [abs_of_pos (rpow_pos_of_pos ht (p:ℝ)⁻¹)] at he
  convert he using 1
  · congr 1; ring
  · ring

end SquarefulTriples.Hyperbola
