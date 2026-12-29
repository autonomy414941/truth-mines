module

public import TruthMines.Results.WilsonElectricTail.Convolution

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

namespace Cost

variable {r M N : ℝ} {f g : FunG}

/-- In a convolution the output degree is bounded by the minimum of the
input degrees. Thus the output radius is the *square* of the input radius. -/
theorem convolution (h : Cost r M f) (j : Cost r N g) (hr : 1 ≤ r) :
    Cost (r^2) (M*N) (conv f g) := by
  have hp : 0 ≤ r := zero_le_one.trans hr
  refine ⟨sq_nonneg _, mul_nonneg h.nonneg j.nonneg, fun L c hc ht => ?_⟩
  let T := (ContinuousLinearMap.compL ℝ FunG FunG ℝ L).comp convCLM
  apply h.pair j T hc
  intro k l u v hu hv
  change |L (conv u v)| ≤ _
  have hh (i : ℕ) (hi : 2*i ≤ k+l) :
      c * (r^2)^i * (‖u‖ * ‖v‖) ≤ c * (r^k * r^l) * (‖u‖ * ‖v‖) := by
    rw [← pow_mul, ← pow_add]
    gcongr
  rcases le_total k l with hkl | hlk
  · refine le_trans ?_ (hh k (by omega))
    apply average_test (sq_nonneg r) hc ht (by positivity) (conv u v)
      (fun y x => u (x*y⁻¹) * v y) (by unfold Function.uncurry; fun_prop)
    · intro y
      simpa only [mul_comm (v y)] using (hu.right y).scale (v y)
    · intro x y
      rw [abs_mul]
      exact mul_le_mul (abs_eval _ _) (abs_eval _ _) (abs_nonneg _) (norm_nonneg _)
    · exact conv_apply _ _
  · refine le_trans ?_ (hh l (by omega))
    apply average_test (sq_nonneg r) hc ht (by positivity) (conv u v)
      (fun y x => u y * v (y⁻¹*x)) (by unfold Function.uncurry; fun_prop)
    · exact fun y => (hv.left y).scale _
    · intro x y
      rw [abs_mul]
      exact mul_le_mul (abs_eval _ _) (abs_eval _ _) (abs_nonneg _) (norm_nonneg _)
    · exact conv_flip _ _

theorem detect (h : Cost r M f) (hr : 1 ≤ r) (n : ℕ) (a : G) :
    |∫ x, χ n (x*a⁻¹) * f x ∂dg| ≤ (((n : ℝ)+1) / r^n) * M := by
  let A : FunG := ⟨fun x => χ n (x*a⁻¹), by fun_prop⟩
  let L := (av dg).comp (ContinuousLinearMap.mul ℝ FunG A)
  have hp : 0 < r := zero_lt_one.trans_le hr
  apply h.test L _ (by positivity)
  intro k g hg
  change |∫ x, χ n (x*a⁻¹) * g x ∂dg| ≤ _
  rcases lt_or_ge k n with hk | hk
  · rw [hg.vanish hk, abs_zero]; positivity
  refine le_trans ?_ (show ((n : ℝ)+1) * ‖g‖ ≤ _ from ?_)
  · apply abs_av
    intro x
    rw [abs_mul]
    have e : |χ n (x*a⁻¹)| ≤ (n : ℝ)+1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using abs_spinCharacter_le n (x*a⁻¹)
    exact mul_le_mul e (abs_eval g x) (abs_nonneg _) (by positivity)
  · have e := pow_le_pow_right₀ hr hk
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    conv_lhs => rw [← div_mul_cancel₀ ((n : ℝ)+1) (pow_ne_zero n hp.ne')]
    exact mul_le_mul_of_nonneg_left e (by positivity)

end Cost

end TruthMines.Results.WilsonElectricTail
