module

public import TruthMines.Results.WilsonElectricTail.Cost

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

theorem abs_av {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) : |∫ x, f x ∂μ| ≤ a := by
  simpa [Real.norm_eq_abs, Measure.real_def] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := a)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

theorem abs_eval (f : FunG) (x : G) : |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x

def conv (u v : FunG) : FunG :=
  ⟨fun x => ∫ y, u (x*y⁻¹) * v y ∂dg, cAv (by unfold Function.uncurry; fun_prop)⟩

theorem conv_apply (u v : FunG) (x : G) :
    conv u v x = ∫ y, u (x*y⁻¹) * v y ∂dg := rfl

theorem conv_flip (u v : FunG) (x : G) :
    conv u v x = ∫ z, u z * v (z⁻¹*x) ∂dg := by
  rw [conv_apply, ← integral_mul_right_eq_self _ x, ← integral_inv_eq_self _ dg]
  exact int_eq fun y => by simp only [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

def convLin : FunG →ₗ[ℝ] FunG →ₗ[ℝ] FunG :=
  LinearMap.mk₂ ℝ conv
    (fun u v w => by
      ext x
      simp only [conv_apply, ContinuousMap.add_apply, add_mul]
      rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop))])
    (fun c u v => by
      ext x
      simp only [conv_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (fun u v w => by
      ext x
      simp only [conv_apply, ContinuousMap.add_apply, mul_add]
      rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop))])
    (fun c u v => by
      ext x
      simp only [conv_apply, ContinuousMap.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ c, integral_const_mul])

def convCLM : FunG →L[ℝ] FunG →L[ℝ] FunG :=
  convLin.mkContinuous₂ 1 fun u v => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [Real.norm_eq_abs]
    change |conv u v x| ≤ _
    apply abs_av
    intro y
    rw [abs_mul]
    exact mul_le_mul (abs_eval _ _) (abs_eval _ _) (abs_nonneg _) (norm_nonneg _)

theorem Cost.average_test {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    {L : FunG →L[ℝ] ℝ}
    (ht : ∀ k (g : FunG), Band k g → |L g| ≤ c * s^k * ‖g‖)
    {k : ℕ} {d : ℝ} (hd : 0 ≤ d) (f : FunG) (A : G → G → ℝ)
    (hA : Continuous (Function.uncurry A)) (h : ∀ y, Band k (A y))
    (hb : ∀ x y, |A y x| ≤ d) (he : ∀ x, f x = ∫ y, A y x ∂dg) :
    |L f| ≤ c * s^k * d := by
  let T := (⟨_,hA⟩ : C(G × G, ℝ)).curry
  have hi := cInt (μ := dg) T.continuous
  have e : f = ∫ y, T y ∂dg := by
    ext x
    rw [ContinuousMap.integral_apply hi]
    exact he x
  rw [e, ← L.integral_comp_comm hi]
  apply abs_av
  intro y
  apply (ht k (T y) (h y)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (ContinuousMap.norm_le _ hd).mpr fun x => by rw [Real.norm_eq_abs]; exact hb x y

end TruthMines.Results.WilsonElectricTail
