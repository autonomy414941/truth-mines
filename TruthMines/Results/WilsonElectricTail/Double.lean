module

public import TruthMines.Results.WilsonElectricTail.Gain

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- The dimension factor for a single link is included. -/
def project (n : ℕ) (f g : FunG) : ℝ :=
  ((n : ℝ)+1) * ∫ p : G × G, χ n (p.1*p.2⁻¹) * (f p.1 * g p.2) ∂dg.prod dg

theorem project_sq (n : ℕ) (f : FunG) :
    (∫ x, χ n x * f x ∂dg)^2 ≤ project n f f :=
  projection_test n f.continuous

theorem Cost.double {r M N : ℝ} {f g : FunG} (h : Cost r M f) (j : Cost r N g)
    (hr : 1 ≤ r) (n : ℕ) :
    |project n f g| ≤ (((n : ℝ)+1) / r^n)^2 * (M*N) := by
  let d := (n : ℝ)+1
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hd : 0 < d := by dsimp [d]; positivity
  have hn := j.nonneg
  let A : FunG := ⟨fun x => ∫ y, χ n (y*x⁻¹) * g y ∂dg,
    cAv (by unfold Function.uncurry; fun_prop)⟩
  have he : project n f g = d * ∫ x, A x * f x ∂dg := by
    unfold project
    rw [integral_prod _ (cInt (by fun_prop))]
    congr 1
    apply int_eq
    intro x
    change _ = (∫ y, χ n (y*x⁻¹) * g y ∂dg) * f x
    rw [← integral_mul_const]
    apply int_eq
    intro y
    rw [χ_symm n x]
    ring
  rw [he, abs_mul, abs_of_pos hd]
  let c := (d / r^n * N) / r^n
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [show (((n : ℝ)+1) / r^n)^2 * (M*N) = d * (c*M) by dsimp [c,d]; ring]
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply h.test ((av dg).comp (ContinuousLinearMap.mul ℝ FunG A)) _ hc
  intro k u hu
  change |∫ x, A x * u x ∂dg| ≤ _
  rcases lt_or_ge k n with hk | hk
  · have ez : (∫ x, A x * u x ∂dg) = 0 := by
      change (∫ x, (∫ y, χ n (y*x⁻¹) * g y ∂dg) * u x ∂dg) = 0
      simp_rw [← integral_mul_const]
      rw [cSwap (by unfold Function.uncurry; fun_prop)]
      have e (y : G) : (∫ x, χ n (y*x⁻¹) * g y * u x ∂dg) = 0 := by
        simp_rw [χ_symm n y, mul_right_comm _ (g y), integral_mul_const, hu.vanish hk, zero_mul]
      simp only [e, integral_zero]
    rw [ez, abs_zero]
    positivity
  · have e : d / r^n * N ≤ c * r^k := by
      rw [show c * r^k = (d / r^n * N / r^n) * r^k from rfl]
      conv_lhs => rw [← div_mul_cancel₀ (d / r^n * N) (pow_ne_zero n hp.ne')]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hk) hc
    apply abs_av
    intro x
    rw [abs_mul]
    exact mul_le_mul ((j.detect hr n x).trans e) (abs_eval u x) (abs_nonneg _) (by positivity)

end TruthMines.Results.WilsonElectricTail
