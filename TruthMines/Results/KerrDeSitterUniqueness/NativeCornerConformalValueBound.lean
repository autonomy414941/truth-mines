/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRectangleAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerMatchedNormalization
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound

/-! # The matched conformal value moment on an actual corner patch

The literal raw W/w identity, with the bounded actual axis correction,
transfers a raw three-halves moment and a matched orbit-field square
moment to a matched conformal three-halves value moment. All input
moments and the volume bound are stated explicitly.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem abs_threeHalves_le_one_sq (x : ℝ) :
    |x|^(3/2:ℝ)≤1+x^2 := by
  by_cases h : |x|≤1
  · have H := Real.rpow_le_rpow (abs_nonneg x) h (by norm_num : (0:ℝ)≤3/2)
    rw [Real.one_rpow] at H
    linarith [sq_nonneg x]
  · have H := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
      (by norm_num : (3/2:ℝ)≤2)
    rw [Real.rpow_two,sq_abs] at H
    linarith

private theorem matched_corner_conformal_algebra (S : Space) (T : GlobalTwist S)
    (left north upper : Bool) (r0 B m t : ℝ) (z : E₂) :
    let q := cornerNormalizedPull 1 t (cornerRetainedOrbitW S T left north upper r0 B)
    let a := cornerNormalizedPull 1 t (cornerRetainedOrbitA S T left north upper r0)
    let σ := cornerNormalizedPull 1 t (logCornerSigma S left north r0)
    let F := cornerRetainedOrbitF S T left north upper r0 B (cornerShiftEquiv t z)
    σ z-m/2=(q z-m)-(a z-m/2)+F := by
  dsimp [cornerNormalizedPull,cornerRetainedOrbitW,cornerRetainedOrbitA,cornerRetainedOrbitF]
  cases upper
  · simp only [Bool.false_eq_true,ite_false,div_one,logCornerW_eq]
    unfold logCornerAxisCorrection
    ring
  · simp only [ite_true,div_one,logCornerw_eq]
    ring

private theorem matched_corner_correction_bound (S : Space) (T : GlobalTwist S)
    (left north upper : Bool) {r0 B t : ℝ} (z : E₂)
    (hb : upper=false → |logCornerB S T left north r0 (cornerShiftEquiv t z)|≤B) :
    |cornerRetainedOrbitF S T left north upper r0 B (cornerShiftEquiv t z)|≤
      retainedCorrectionBound B := by
  cases upper
  · exact logCornerAxisCorrection_bound S T left north (hb rfl)
  · simpa [cornerRetainedOrbitF] using retainedCorrectionBound_nonneg B

/-- Actual matched conformal values on either fixed packed rectangle.
The constant is uniform in all actual configurations and reference
levels under the stated ordinary bulk moments and twist bound. -/
theorem nativeCorner_raw_rectangle_conformal_value_bound (upper : Bool)
    {Nw Na V B : ℝ} (hNw : 0≤Nw) (hNa : 0≤Na) (hV : 0≤V) (hB : 0≤B) :
    ∃ C≥0, ∀ (S : Space) (T : GlobalTwist S) (left north : Bool)
        (r0 t_ref m : ℝ) (a b : ℝ), 0<r0 →
      let l := cornerAnchorLower upper
      let K := cornerPackedRect a b l (l+cornerAnchorWidth upper)
      let q := cornerNormalizedPull 1 t_ref (cornerRetainedOrbitW S T left north upper r0 B)
      let A := cornerNormalizedPull 1 t_ref (cornerRetainedOrbitA S T left north upper r0)
      let σ := cornerNormalizedPull 1 t_ref (logCornerSigma S left north r0)
      IntegrableOn (fun z=>|q z-m|^(3/2:ℝ)) K →
      (∫ z in K,|q z-m|^(3/2:ℝ))≤Nw →
      IntegrableOn (fun z=>(A z-m/2)^2) K →
      (∫ z in K,(A z-m/2)^2)≤Na →
      volume.real K≤V →
      (∀z∈K, upper=false → |logCornerB S T left north r0 (cornerShiftEquiv t_ref z)|≤B) →
      IntegrableOn (fun z=>|σ z-m/2|^(3/2:ℝ)) K ∧
        (∫ z in K,|σ z-m/2|^(3/2:ℝ))≤C := by
  let P := (3/2:ℝ)
  let J := (2:ℝ)^P
  let F := retainedCorrectionBound B
  let C := J*(J*(Nw+(V+Na))+V*F^P)
  have hP : 0≤P := by dsimp [P]; norm_num
  have hJ : 0≤J := Real.rpow_nonneg (by norm_num) _
  have hF : 0≤F := by
    dsimp [F,retainedCorrectionBound]
    exact add_nonneg (Real.log_nonneg (by linarith [pow_nonneg hB 2]))
      (mul_nonneg (axisSquareEta_pos B).le (pow_nonneg hB 2))
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro S T left north r0 t_ref m a b hr l K q A σ hwi hw hAi hA hv hb
  have hK : IsCompact K := cornerPackedRect_compact _ _ _ _
  let σbar := cornerNormalizedPull 1 t_ref (logCornerMatchedSigma S left north r0 m)
  have hσbar : σbar=fun z=>σ z-m/2 := by
    funext z
    simp [σbar,σ,cornerNormalizedPull,logCornerMatchedSigma]
  have hσs (z : E₂) : ContDiffAt ℝ ∞ σbar z :=
    cornerNormalizedPull_smoothAt 1 t_ref
      (((logCornerSigma_smooth_reflected S left north hr).sub contDiff_const).contDiffAt)
  have hσi : IntegrableOn (fun z=>|σ z-m/2|^P) K := by
    have hc : Continuous σbar := continuous_iff_continuousAt.mpr (fun z=>(hσs z).continuousAt)
    have hi : IntegrableOn (fun z=>|σbar z|^P) K (volume : Measure E₂) :=
      ((Real.continuous_rpow_const (q:=P) hP).comp hc.abs).continuousOn.integrableOn_compact hK
    rw [hσbar] at hi
    exact hi
  have hpoint (z : E₂) (hz:z∈K) :
      |σ z-m/2|^P≤J*(J*(|q z-m|^P+(1+(A z-m/2)^2))+F^P) := by
    have hE := matched_corner_conformal_algebra S T left north upper r0 B m t_ref z
    have hB' := matched_corner_correction_bound S T left north upper (r0:=r0) (B:=B)
      (t:=t_ref) z (hb z hz)
    change σ z-m/2=(q z-m)-(A z-m/2)+
      cornerRetainedOrbitF S T left north upper r0 B (cornerShiftEquiv t_ref z) at hE
    have h := abs_add_le ((q z-m)-(A z-m/2))
      (cornerRetainedOrbitF S T left north upper r0 B (cornerShiftEquiv t_ref z))
    have h' := abs_sub (q z-m) (A z-m/2)
    change |cornerRetainedOrbitF S T left north upper r0 B (cornerShiftEquiv t_ref z)|≤F at hB'
    rw [←hE] at h
    have habs : |σ z-m/2|≤(|q z-m|+|A z-m/2|)+F := h.trans (add_le_add h' hB')
    have h1 := Real.rpow_le_rpow (abs_nonneg _) habs hP
    have h2 := NativeStrip.pow_add_bound
      (add_nonneg (abs_nonneg (q z-m)) (abs_nonneg (A z-m/2))) hF
    have h3 := NativeStrip.pow_add_bound (abs_nonneg (q z-m)) (abs_nonneg (A z-m/2))
    have h4 := abs_threeHalves_le_one_sq (A z-m/2)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (h3.trans (mul_le_mul_of_nonneg_left (add_le_add_right h4 _) hJ)) _) hJ))
  let W := fun z=>|q z-m|^P
  let O := fun z=>(A z-m/2)^2
  let G := fun z=>J*(J*(W z+(1+O z))+F^P)
  have hconst (d : ℝ) : IntegrableOn (fun _ : E₂=>d) K := integrableOn_const hK.measure_lt_top.ne
  have hinner : IntegrableOn (fun z=>1+O z) K :=
    ((hconst 1).add hAi).congr (Eventually.of_forall fun _=>rfl)
  have hmid : IntegrableOn (fun z=>J*(W z+(1+O z))) K :=
    ((hwi.add hinner).congr (Eventually.of_forall fun _=>rfl)).const_mul J
  have hGi : IntegrableOn G K :=
    ((hmid.add (hconst (F^P))).congr (Eventually.of_forall fun _=>rfl)).const_mul J
  have H := setIntegral_mono_on hσi hGi hK.measurableSet hpoint
  change (∫z in K,|σ z-m/2|^P)≤∫z in K,J*(J*(W z+(1+O z))+F^P) at H
  rw [integral_const_mul,integral_add hmid (hconst (F^P)),integral_const_mul,
    integral_add hwi hinner,integral_add (hconst 1) hAi,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one] at H
  refine ⟨hσi,H.trans ?_⟩
  change J*(J*((∫z in K,W z)+(volume.real K+∫z in K,O z))+volume.real K*F^P)≤C
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hw (add_le_add hv hA)) hJ)
    (mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hF _))) hJ

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
