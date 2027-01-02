/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerPhysicalJacobian

/-! # Full angular sector physical volume transform

The true physical logarithmic polar map is injective on the entire
closed angular interval, not just the outer seam sector. Its
already established Euclidean absolute Jacobian is r². The genuine
conformal density exp(3σ) therefore pulls back with weight r⁻¹
times exp(3Σ) on any measurable subset of this full sector.

This statement is only the change of variables, not surjectivity
onto an entire collar or summability of the radial windows.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerFullSector : Set E₂ := {z|z 1∈Icc (0:ℝ) (Real.pi/2)}

/-- True injectivity of the physical logarithmic polar map on the
whole closed physical quadrant, including both edges. -/
theorem logCornerPhysicalMap_full_injOn (S:Space)(left north:Bool){r0:ℝ}(hr:0<r0):
    InjOn (logCornerPhysicalMap S left north r0) logCornerFullSector:=by
  intro z hz v hv he
  have hX:logCornerX r0 (euclideanPlane z)=logCornerX r0 (euclideanPlane v):=by
    have H:=congrArg (fun q:E₂=>q 0) he
    change logCornerPhysicalMap S left north r0 z 0=logCornerPhysicalMap S left north r0 v 0 at H
    rw [(logCornerPhysicalMap_coords S left north r0 z).1,
      (logCornerPhysicalMap_coords S left north r0 v).1] at H
    cases left <;> simp only [logCornerSign,logCornerSide,Bool.false_eq_true,ite_false,ite_true] at H <;>
      linarith only [H]
  have hY:logCornerY r0 (euclideanPlane z)=logCornerY r0 (euclideanPlane v):=by
    have H:=congrArg (fun q:E₂=>q 1) he
    change logCornerPhysicalMap S left north r0 z 1=logCornerPhysicalMap S left north r0 v 1 at H
    rw [(logCornerPhysicalMap_coords S left north r0 z).2,
      (logCornerPhysicalMap_coords S left north r0 v).2] at H
    cases north <;> simp only [logCornerSign,logCornerSide,Bool.false_eq_true,ite_false,ite_true] at H <;>
      linarith only [H]
  have hR:logCornerRadius r0 (euclideanPlane z)=logCornerRadius r0 (euclideanPlane v):=by
    apply (sq_eq_sq₀ (logCornerRadius_pos hr _).le (logCornerRadius_pos hr _).le).mp
    rw [←logCornerRadius_sq,←logCornerRadius_sq,hX,hY]
  have ht:z 0=v 0:=by
    unfold logCornerRadius at hR
    change r0*Real.exp (-(z 0))=r0*Real.exp (-(v 0)) at hR
    have h:=Real.exp_injective (mul_left_cancel₀ hr.ne' hR)
    linarith only [h]
  have hcos:Real.cos (z 1)=Real.cos (v 1):=by
    unfold logCornerX at hX
    rw [hR] at hX
    exact mul_left_cancel₀ (logCornerRadius_pos hr _).ne' hX
  have hθ:z 1=v 1:=Real.strictAntiOn_cos.injOn
    ⟨hz.1,by linarith [hz.2,Real.pi_pos]⟩
      ⟨hv.1,by linarith [hv.2,Real.pi_pos]⟩ hcos
  ext i
  fin_cases i <;> assumption

theorem logCornerPhysicalMap_full_integrableOn_iff (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0){D:Set E₂}(hD:MeasurableSet D)(hsub:D⊆logCornerFullSector)(f:E₂→ℝ):
    IntegrableOn f (logCornerPhysicalMap S left north r0 '' D) volume↔
      IntegrableOn (fun z=>(logCornerRadius r0 (euclideanPlane z))^2*
        f (logCornerPhysicalMap S left north r0 z)) D volume:=by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hD
    (fun z _=>((logCornerPhysicalMap_smooth S left north r0).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    ((logCornerPhysicalMap_full_injOn S left north hr).mono hsub)]
  simp only [logCornerPhysicalMap_abs_det,smul_eq_mul]

theorem logCornerPhysicalMap_full_integral (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0){D:Set E₂}(hD:MeasurableSet D)(hsub:D⊆logCornerFullSector)(f:E₂→ℝ):
    (∫x in logCornerPhysicalMap S left north r0 '' D,f x)=
      ∫z in D,(logCornerRadius r0 (euclideanPlane z))^2*f (logCornerPhysicalMap S left north r0 z):=by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hD
    (fun z _=>((logCornerPhysicalMap_smooth S left north r0).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    ((logCornerPhysicalMap_full_injOn S left north hr).mono hsub)]
  simp only [logCornerPhysicalMap_abs_det,smul_eq_mul]

/-- The actual Jacobian-weighted physical conformal exponential is
the precise inverse-radius factor times the logarithmic conformal
exponential. This identity holds at both angular edges. -/
theorem logCornerPhysicalMap_expThreeSigma_density (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0)(z:E₂):
    (logCornerRadius r0 (euclideanPlane z))^2*
      Real.exp (3*S.a (physicalTargetPoint S (logCornerPhysicalMap S left north r0 z)))=
    (logCornerRadius r0 (euclideanPlane z))⁻¹*
      Real.exp (3*logCornerSigma S left north r0 (euclideanPlane z)):=by
  rw [logCornerPhysicalMap_target]
  let r:=logCornerRadius r0 (euclideanPlane z)
  let a:=S.a (logCornerMap S.μ left north r0 (euclideanPlane z))
  have hp:0<r:=logCornerRadius_pos hr _
  change r^2*Real.exp (3*a)=r⁻¹*Real.exp (3*(a+Real.log r))
  rw [show 3*(a+Real.log r)=3*a+(3:ℕ)*Real.log r by norm_num;ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
  field_simp [hp.ne']

theorem logCornerPhysicalMap_expThreeSigma_integrableOn_iff (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0){D:Set E₂}(hD:MeasurableSet D)(hsub:D⊆logCornerFullSector):
    IntegrableOn (fun x=>Real.exp (3*S.a (physicalTargetPoint S x)))
      (logCornerPhysicalMap S left north r0 '' D) volume↔
      IntegrableOn (fun z=>(logCornerRadius r0 (euclideanPlane z))⁻¹*
        Real.exp (3*logCornerSigma S left north r0 (euclideanPlane z))) D volume:=by
  rw [logCornerPhysicalMap_full_integrableOn_iff S left north hr hD hsub]
  simp_rw [logCornerPhysicalMap_expThreeSigma_density S left north hr]

theorem logCornerPhysicalMap_expThreeSigma_integral (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0){D:Set E₂}(hD:MeasurableSet D)(hsub:D⊆logCornerFullSector):
    (∫x in logCornerPhysicalMap S left north r0 '' D,Real.exp (3*S.a (physicalTargetPoint S x)))=
      ∫z in D,(logCornerRadius r0 (euclideanPlane z))⁻¹*
        Real.exp (3*logCornerSigma S left north r0 (euclideanPlane z)):=by
  rw [logCornerPhysicalMap_full_integral S left north hr hD hsub]
  simp_rw [logCornerPhysicalMap_expThreeSigma_density S left north hr]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
