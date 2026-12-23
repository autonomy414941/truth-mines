import TruthMines.BoussinesqPlaneBlowup.Definitions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A nonzero member of the solution class

A compactly supported steady radial vortex is a regular solution with zero density. This checks
that the solution class is not vacuous.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace TruthMines.BoussinesqPlaneBlowup

/-- The angular velocity as a function of the squared radius. -/
noncomputable def vortexProfile (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

/-- The velocity of the vortex. -/
noncomputable def vortexVelocity (x : Plane) : Plane :=
  vortexProfile (‖x‖ ^ 2) • (x 0 • EuclideanSpace.single 1 1 - x 1 • EuclideanSpace.single 0 1)

/-- The pressure of the vortex. -/
noncomputable def vortexPressure (x : Plane) : ℝ :=
  (∫ s in (0 : ℝ)..‖x‖ ^ 2, vortexProfile s ^ 2) / 2

theorem contDiff_vortexProfile {n : ℕ∞} : ContDiff ℝ n vortexProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem vortexProfile_eq_zero {s : ℝ} (hs : 1 ≤ s) : vortexProfile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_vortexVelocity {n : ℕ∞} : ContDiff ℝ n vortexVelocity := by
  have h0 : ContDiff ℝ n fun x : Plane => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ n fun x : Plane => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
  exact (contDiff_vortexProfile.comp (contDiff_norm_sq ℝ)).smul
    ((h0.smul contDiff_const).sub (h1.smul contDiff_const))

theorem hasCompactSupport_vortexVelocity : HasCompactSupport vortexVelocity := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 1) fun x hx => ?_
  have h : 1 ≤ ‖x‖ ^ 2 := by
    have : 1 < ‖x‖ := by simpa using hx
    nlinarith
  simp [vortexVelocity, vortexProfile_eq_zero h]

theorem hasFDerivAt_vortexVelocity (x : Plane) :
    HasFDerivAt vortexVelocity
      (vortexProfile (‖x‖ ^ 2) •
          ((EuclideanSpace.proj (𝕜 := ℝ) 0 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)
            - (EuclideanSpace.proj (𝕜 := ℝ) 1 : Plane →L[ℝ] ℝ).smulRight
              (EuclideanSpace.single 0 1))
        + (deriv vortexProfile (‖x‖ ^ 2) • (2 • innerSL ℝ x)).smulRight
          (x 0 • EuclideanSpace.single 1 1 - x 1 • EuclideanSpace.single 0 1)) x := by
  have hφ : HasDerivAt vortexProfile (deriv vortexProfile (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    ((contDiff_vortexProfile (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h1 : HasFDerivAt (vortexProfile ∘ fun y : Plane => ‖y‖ ^ 2)
      (deriv vortexProfile (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    hφ.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt
      (fun y : Plane => y 0 • (EuclideanSpace.single 1 1 : Plane) - y 1 • EuclideanSpace.single 0 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)
        - (EuclideanSpace.proj (𝕜 := ℝ) 1 : Plane →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 0 1)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0 : Plane →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 1 1 : Plane)).hasFDerivAt.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) 1 : Plane →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 0 1 : Plane)).hasFDerivAt
  exact h1.smul h2

theorem hasFDerivAt_vortexPressure (x : Plane) :
    HasFDerivAt vortexPressure (vortexProfile (‖x‖ ^ 2) ^ 2 • innerSL ℝ x) x := by
  have hc : Continuous fun s => vortexProfile s ^ 2 :=
    (contDiff_vortexProfile (n := 0)).continuous.pow 2
  have h1 : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, vortexProfile s ^ 2)
      (vortexProfile (‖x‖ ^ 2) ^ 2) (‖x‖ ^ 2) :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 := (h1.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul_const (1 / 2 : ℝ)
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · ext v; simp; ring
  · simp [vortexPressure, div_eq_mul_inv]

theorem isRegularSolution_vortex (T : ℝ) :
    IsRegularSolution T (fun _ => vortexVelocity) 0 (fun _ => vortexPressure) := by
  have hu := contDiff_vortexVelocity (n := 1)
  have hs := hasCompactSupport_vortexVelocity
  have hfp : ∀ x, fderiv ℝ vortexPressure x = vortexProfile (‖x‖ ^ 2) ^ 2 • innerSL ℝ x :=
    fun x => (hasFDerivAt_vortexPressure x).fderiv
  have hpc : Continuous fun x => fderiv ℝ vortexPressure x := by
    simp only [hfp]
    exact (((contDiff_vortexProfile (n := 0)).continuous.comp (continuous_norm.pow 2)).pow 2).smul
      (innerSL ℝ).continuous
  have hps : HasCompactSupport fun x => ‖fderiv ℝ vortexPressure x‖ ^ 2 := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 1) fun x hx => ?_
    have h : 1 ≤ ‖x‖ ^ 2 := by
      have : 1 < ‖x‖ := by simpa using hx
      nlinarith
    simp [hfp, vortexProfile_eq_zero h]
  have hus : HasCompactSupport fun x => ‖vortexVelocity x‖ ^ 2 :=
    hs.comp_left (g := fun v : Plane => ‖v‖ ^ 2) (by simp)
  obtain ⟨A, hA⟩ := hu.continuous.bounded_above_of_compact_support hs
  obtain ⟨B, hB⟩ := (hu.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hs.fderiv ℝ)
  have h0 : ∀ t, fderiv ℝ ((0 : ℝ → Plane → ℝ) t) = 0 := fun t => fderiv_zero
  exact
    { continuousOn_u := (hu.continuous.comp continuous_snd).continuousOn
      continuousOn_θ := continuous_const.continuousOn
      contDiffOn_u := (hu.comp contDiff_snd).contDiffOn
      contDiffOn_θ := contDiff_const.contDiffOn
      contDiff_p := fun _ _ => contDiff_one_iff_fderiv.mpr
        ⟨fun x => (hasFDerivAt_vortexPressure x).differentiableAt, hpc⟩
      bound_u := ⟨A, fun _ _ => hA⟩
      bound_fderiv_u := ⟨B, fun _ _ => hB⟩
      bound_fderiv_θ := ⟨0, fun t _ x => by simp⟩
      lipschitz_fderiv_θ := ⟨0, fun t _ => by rw [h0 t]; exact LipschitzWith.const _⟩
      energy := ⟨|∫ x, ‖vortexVelocity x‖ ^ 2|, fun _ _ =>
        ⟨(hu.continuous.norm.pow 2).integrable_of_hasCompactSupport hus, by simp,
          le_abs_self _, by simp⟩⟩
      pressure := ⟨_, fun _ _ => ⟨(hpc.norm.pow 2).integrable_of_hasCompactSupport hps, le_rfl⟩⟩
      div_free := fun _ _ x => by
        simp [divergence, (hasFDerivAt_vortexVelocity x).fderiv, Fin.sum_univ_two,
          EuclideanSpace.inner_single_right]
        ring
      momentum := fun _ _ x => by
        have hg : gradient vortexPressure x = vortexProfile (‖x‖ ^ 2) ^ 2 • x := by
          apply HasGradientAt.gradient
          rw [hasGradientAt_iff_hasFDerivAt]
          refine (hasFDerivAt_vortexPressure x).congr_fderiv ?_
          ext v; simp
        have hx : ⟪x, vortexVelocity x⟫ = 0 := by
          simp [vortexVelocity, inner_smul_right, inner_sub_right,
            EuclideanSpace.inner_single_right]
          ring_nf
          simp
        rw [hg, (hasFDerivAt_vortexVelocity x).fderiv]
        ext i
        fin_cases i <;> simp [hx] <;> simp [vortexVelocity] <;> ring
      transport := fun _ _ x => by simp }

/-- The vortex is not the zero solution. -/
theorem vortexVelocity_ne_zero : vortexVelocity ≠ 0 := by
  intro h
  have h1 := congrArg (fun w : Plane => w 1)
    (congrFun h ((1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : Plane)))
  have hpos : 0 < vortexProfile (‖(1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : Plane)‖ ^ 2) :=
    Real.smoothTransition.pos_of_pos (by rw [norm_smul]; norm_num)
  simp [vortexVelocity] at h1
  simp at hpos
  linarith

end TruthMines.BoussinesqPlaneBlowup
