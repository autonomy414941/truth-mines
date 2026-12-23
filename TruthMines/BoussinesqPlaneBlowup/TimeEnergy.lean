import TruthMines.BoussinesqPlaneBlowup.GreenOperator
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Energy identities in time

Integration by parts and one-dimensional Sobolev bounds for functions on `[0, τ]` with values in a
Hilbert space.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

variable {H : Type*} [NormedAddCommGroup H] {τ : ℝ}

/-- Cauchy–Schwarz against a constant. -/
theorem sq_integral_le (hτ : 0 < τ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0 : ℝ)..τ, f s) ^ 2 ≤ τ * ∫ s in (0 : ℝ)..τ, f s ^ 2 := by
  set A := ∫ s in (0 : ℝ)..τ, f s with hA
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..τ, (f s - τ⁻¹ * A) ^ 2 :=
    integral_nonneg hτ.le fun s _ => sq_nonneg _
  have h1 : ∫ s in (0 : ℝ)..τ, (f s - τ⁻¹ * A) ^ 2 =
      (∫ s in (0 : ℝ)..τ, f s ^ 2) - τ⁻¹ * A ^ 2 := by
    have h2 : ∀ s, (f s - τ⁻¹ * A) ^ 2 = f s ^ 2 - (2 * τ⁻¹ * A) * f s + (τ⁻¹ * A) ^ 2 :=
      fun s => by ring
    have i1 : IntervalIntegrable (fun s => f s ^ 2) volume 0 τ :=
      (hf.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => 2 * τ⁻¹ * A * f s) volume 0 τ :=
      (continuous_const.mul hf).intervalIntegrable _ _
    simp only [h2]
    rw [integral_add (i1.sub i2) (continuous_const.intervalIntegrable _ _), integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hA, sub_zero,
      smul_eq_mul]
    field_simp
    ring
  rw [h1] at h0
  have h3 : τ * (τ⁻¹ * A ^ 2) = A ^ 2 := by field_simp
  nlinarith [mul_nonneg hτ.le h0]

variable [NormedSpace ℝ H] [CompleteSpace H]

/-- A function that vanishes at time zero is controlled by its derivative. -/
theorem norm_le_integral_deriv {hτ : 0 < τ} {u v : C(Time τ, H)} (h : IsTimeDeriv hτ u v)
    (h0 : u (initialTime hτ) = 0) (t : Time τ) :
    ‖u t‖ ≤ ∫ s in (0 : ℝ)..τ, ‖lift hτ v s‖ := by
  have h1 : ∫ s in (0 : ℝ)..t, lift hτ v s = lift hτ u t - lift hτ u 0 := by
    refine integral_eq_sub_of_hasDerivAt_of_le t.2.1 (continuous_lift hτ u).continuousOn
      (fun s hs => ?_) ((continuous_lift hτ v).intervalIntegrable _ _)
    have hs' : s ∈ Ioo 0 τ := ⟨hs.1, hs.2.trans_le t.2.2⟩
    exact (h s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  have h2 : lift hτ u 0 = 0 := by
    rw [lift_of_mem hτ u (left_mem_Icc.mpr hτ.le)]; exact h0
  rw [h2, sub_zero, lift_coe] at h1
  rw [← h1]
  calc _ ≤ ∫ s in (0 : ℝ)..t, ‖lift hτ v s‖ := intervalIntegral.norm_integral_le_integral_norm t.2.1
    _ ≤ _ := integral_mono_interval le_rfl t.2.1 t.2.2
        (Filter.Eventually.of_forall fun s => norm_nonneg _)
        ((continuous_lift hτ v).norm.intervalIntegrable _ _)

theorem sq_norm_le_integral_deriv {hτ : 0 < τ} {u v : C(Time τ, H)} (h : IsTimeDeriv hτ u v)
    (h0 : u (initialTime hτ) = 0) (t : Time τ) :
    ‖u t‖ ^ 2 ≤ τ * ∫ s in (0 : ℝ)..τ, ‖lift hτ v s‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_le_integral_deriv h h0 t) 2).trans
    (sq_integral_le hτ (continuous_lift hτ v).norm)

/-- The derivative of a function vanishing at both ends is controlled by the second derivative. -/
theorem norm_deriv_le_integral {hτ : 0 < τ} {u v w : C(Time τ, H)} (h : IsTimeDeriv hτ u v)
    (h' : IsTimeDeriv hτ v w) (h0 : u (initialTime hτ) = 0) (h1 : u (finalTime hτ) = 0)
    (t : Time τ) : ‖v t‖ ≤ ∫ s in (0 : ℝ)..τ, ‖lift hτ w s‖ := by
  have hcont := (continuous_lift hτ w).norm
  have hI : ∫ s in (0 : ℝ)..τ, lift hτ v s = 0 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hτ.le (continuous_lift hτ u).continuousOn
      (fun s hs => (h s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      ((continuous_lift hτ v).intervalIntegrable _ _),
      lift_of_mem hτ u (left_mem_Icc.mpr hτ.le), lift_of_mem hτ u (right_mem_Icc.mpr hτ.le)]
    change u (finalTime hτ) - u (initialTime hτ) = 0
    rw [h0, h1, sub_zero]
  have hdiff : ∀ s ∈ Icc (0 : ℝ) τ, ‖lift hτ v t - lift hτ v s‖ ≤
      ∫ r in (0 : ℝ)..τ, ‖lift hτ w r‖ := by
    have aux : ∀ a b, a ∈ Icc (0 : ℝ) τ → b ∈ Icc (0 : ℝ) τ → a ≤ b →
        ‖lift hτ v b - lift hτ v a‖ ≤ ∫ r in (0 : ℝ)..τ, ‖lift hτ w r‖ := by
      intro a b ha hb hab
      rw [← integral_eq_sub_of_hasDerivAt_of_le hab (continuous_lift hτ v).continuousOn
        (fun s hs => (h' s ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩).hasDerivAt
          (Icc_mem_nhds (ha.1.trans_lt hs.1) (hs.2.trans_le hb.2)))
        ((continuous_lift hτ w).intervalIntegrable _ _)]
      exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
        (integral_mono_interval ha.1 hab hb.2
          (Filter.Eventually.of_forall fun s => norm_nonneg _) (hcont.intervalIntegrable _ _))
    intro s hs
    rcases le_total s (t : ℝ) with hst | hst
    · exact aux s t hs t.2 hst
    · rw [norm_sub_rev]; exact aux t s t.2 hs hst
  have h2 : ∫ s in (0 : ℝ)..τ, (lift hτ v t - lift hτ v s) = τ • v t := by
    rw [integral_sub (continuous_const.intervalIntegrable _ _)
      ((continuous_lift hτ v).intervalIntegrable _ _), hI, sub_zero,
      intervalIntegral.integral_const, sub_zero, lift_coe]
  have h3 : ‖τ • v t‖ ≤ (∫ r in (0 : ℝ)..τ, ‖lift hτ w r‖) * |τ - 0| := by
    rw [← h2]
    refine norm_integral_le_of_norm_le_const fun s hs => hdiff s ?_
    rw [uIoc_of_le hτ.le] at hs
    exact Ioc_subset_Icc_self hs
  rw [norm_smul, Real.norm_of_nonneg hτ.le, sub_zero, abs_of_pos hτ, mul_comm] at h3
  exact le_of_mul_le_mul_right h3 hτ

end TruthMines.BoussinesqPlaneBlowup
