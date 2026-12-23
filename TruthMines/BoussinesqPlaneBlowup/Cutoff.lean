import TruthMines.BoussinesqPlaneBlowup.Definitions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Radial cutoffs whose gradients live on dyadic annuli
-/

set_option autoImplicit false

open MeasureTheory Set Metric

namespace TruthMines.BoussinesqPlaneBlowup

/-- A smooth radial cutoff, equal to `1` for `‖x‖ ≤ R` and to `0` for `‖x‖² ≥ 2 R²`. -/
noncomputable def cutoff (R : ℝ) (x : Plane) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)

/-- The half-open annulus `R ≤ ‖x‖ < 2 R`. -/
def annulus (R : ℝ) : Set Plane := {x | R ≤ ‖x‖ ∧ ‖x‖ < 2 * R}

theorem measurableSet_annulus (R : ℝ) : MeasurableSet (annulus R) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem contDiff_cutoff (R : ℝ) : ContDiff ℝ 1 (cutoff R) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem cutoff_nonneg (R : ℝ) (x : Plane) : 0 ≤ cutoff R x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (R : ℝ) (x : Plane) : cutoff R x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : Plane} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖x‖ ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  linarith

theorem cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : Plane} (hx : 3 / 2 * R ≤ ‖x‖) :
    cutoff R x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ‖x‖ ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity) hx 2]
  linarith

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (3 / 2 * R)) fun x hx => ?_
  exact cutoff_eq_zero hR (by simpa using (not_le.mp (by simpa using hx)).le)

theorem fderiv_cutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : Plane} (hx : x ∉ annulus R) :
    fderiv ℝ (cutoff R) x = 0 := by
  rcases lt_or_ge ‖x‖ R with h | h
  · have : cutoff R =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact cutoff_eq_one hR (le_of_lt hy)
    rw [this.fderiv_eq]; simp
  · have h2 : 2 * R ≤ ‖x‖ := by
      by_contra h3; exact hx ⟨h, not_le.mp h3⟩
    have h3 : 3 / 2 * R < ‖x‖ := by linarith
    have : cutoff R =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h3] with y hy
      exact cutoff_eq_zero hR (le_of_lt hy)
    rw [this.fderiv_eq]; simp

/-- The cutoff gradient is `O(1/R)`, with a constant independent of `R`. -/
theorem exists_norm_fderiv_cutoff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x, ‖fderiv ℝ (cutoff R) x‖ ≤ C / R := by
  have hT : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hT.continuous_deriv le_rfl).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  refine ⟨4 * M + 1, by positivity, fun R hR x => ?_⟩
  by_cases hx : x ∈ annulus R
  · have h1 : HasFDerivAt (fun y : Plane => 2 - ‖y‖ ^ 2 / R ^ 2)
        (-((R ^ 2)⁻¹ • (2 • innerSL ℝ x))) x := by
      have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (R ^ 2)⁻¹).const_sub 2
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp [div_eq_inv_mul]
    have h2 := (hT.differentiable one_ne_zero (2 - ‖x‖ ^ 2 / R ^ 2)).hasDerivAt.comp_hasFDerivAt
      x h1
    have h3 : fderiv ℝ (cutoff R) x =
        deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2) • (-((R ^ 2)⁻¹ • (2 • innerSL ℝ x))) :=
      h2.fderiv
    have hr1 : 1 ≤ ‖x‖ ^ 2 / R ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hR.le hx.1 2
    have hr2 : ‖x‖ ^ 2 / R ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.2.le 2
        _ = 4 * R ^ 2 := by ring
    have h4 := hM (2 - ‖x‖ ^ 2 / R ^ 2) ⟨by linarith, by linarith⟩
    rw [h3, norm_smul, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ R ^ 2)]
    have h5 : ‖(2 • innerSL ℝ x : Plane →L[ℝ] ℝ)‖ ≤ 2 * (2 * R) := by
      rw [two_nsmul, ← two_smul ℝ, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg zero_le_two]
      gcongr; exact hx.2.le
    calc _ ≤ M * ((R ^ 2)⁻¹ * (2 * (2 * R))) := by gcongr
      _ = 4 * M / R := by field_simp; ring
      _ ≤ (4 * M + 1) / R := by gcongr; linarith
  · rw [fderiv_cutoff_eq_zero hR hx, norm_zero]; positivity

/-- Dyadic annuli are pairwise disjoint. -/
theorem pairwise_disjoint_annulus :
    Pairwise (Function.onFun Disjoint fun k : ℕ => annulus ((2 : ℝ) ^ k)) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (annulus ((2 : ℝ) ^ i)) (annulus ((2 : ℝ) ^ j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    have h1 : (2 : ℝ) * 2 ^ i ≤ 2 ^ j := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two hij
    linarith [hi.2, hj.1]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- The masses of a nonnegative integrable function on dyadic annuli sum to at most its mass. -/
theorem sum_setIntegral_annulus_le {f : Plane → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x)
    (n : ℕ) : ∑ k ∈ Finset.range n, ∫ x in annulus ((2 : ℝ) ^ k), f x ≤ ∫ x, f x := by
  rw [← integral_biUnion_finset _ (fun k _ => measurableSet_annulus _)
    (fun i _ j _ hij => pairwise_disjoint_annulus hij) fun k _ => hf.integrableOn]
  exact setIntegral_le_integral hf (Filter.Eventually.of_forall h0)

end TruthMines.BoussinesqPlaneBlowup
