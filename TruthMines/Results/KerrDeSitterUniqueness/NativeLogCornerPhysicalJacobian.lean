/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAxisOverlapGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSigmaBlowupSelection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-! # The genuine physical corner change of variables

This is the actual Euclidean packing of the logarithmic corner chart,
including the two possible orientation signs and the regular axis edge.
The ordinary change of variables is justified by its derivative and
injectivity on the angular sector; no seam estimate is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped ContDiff Topology Matrix
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual physical Euclidean corner map, not the normalized rectangular
map (whose Jacobian has an additional factor of the modulus). -/
def logCornerPhysicalMap (S : Space) (left north : Bool) (r0 : ℝ) : E₂→E₂ :=
  physicalPointOfOrbit S ∘ logCornerMap S.μ left north r0 ∘ euclideanPlane

theorem logCornerPhysicalMap_target (S : Space) (left north : Bool) (r0 : ℝ) (z : E₂) :
    physicalTargetPoint S (logCornerPhysicalMap S left north r0 z)=
      logCornerMap S.μ left north r0 (euclideanPlane z) :=
  physicalTargetPoint_ofOrbit S _

theorem logCornerPhysicalMap_coords (S : Space) (left north : Bool) (r0 : ℝ) (z : E₂) :
    logCornerPhysicalMap S left north r0 z 0 =
      S.μ*logCornerSide left+logCornerSign left*logCornerX r0 (euclideanPlane z) ∧
    logCornerPhysicalMap S left north r0 z 1 =
      logCornerSide north+logCornerSign north*logCornerY r0 (euclideanPlane z) := by
  change S.μ*(logCornerSide left+logCornerSign left*logCornerX r0 (euclideanPlane z)/S.μ)=_ ∧ _=_
  constructor
  · field_simp [S.μ_pos.ne']
  · rfl

theorem logCornerPhysicalMap_smooth (S : Space) (left north : Bool) (r0 : ℝ) :
    ContDiff ℝ ∞ (logCornerPhysicalMap S left north r0) := by
  have hp : ContDiff ℝ ∞ (physicalPointOfOrbit S) :=
    microscopicEuclidean_smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  exact hp.comp ((logCornerMap_smooth S.μ left north r0).comp euclideanPlane.contDiff)

private theorem affine_orbD (a s : ℝ) {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f)
    (p : OrbitPlane) (i : Fin 2) :
    orbD i (fun q=>a+s*f q) p=s*orbD i f p := by
  change fderiv ℝ (fun q=>a+s*f q) p (planarBasis i)=_
  rw [((hf.differentiable (by simp) p).hasFDerivAt.const_mul s |>.const_add a).fderiv]
  rfl

private theorem logCornerPhysicalMap_dcoord (S : Space) (left north : Bool) (r0 : ℝ) (z : E₂)
    (i j : Fin 2) :
    (fderiv ℝ (logCornerPhysicalMap S left north r0) z (stdBasis i)) j =
      partialDeriv i (fun q=>logCornerPhysicalMap S left north r0 q j) z := by
  unfold partialDeriv
  change _ = fderiv ℝ ((EuclideanSpace.proj j)∘logCornerPhysicalMap S left north r0) z (stdBasis i)
  rw [((EuclideanSpace.proj j).hasFDerivAt.comp z
    ((logCornerPhysicalMap_smooth S left north r0).differentiable (by simp) z).hasFDerivAt).fderiv]
  rfl

theorem logCornerPhysicalMap_derivatives (S : Space) (left north : Bool) (r0 : ℝ) (z : E₂) :
    let A:=fderiv ℝ (logCornerPhysicalMap S left north r0) z
    let X:=logCornerX r0 (euclideanPlane z)
    let Y:=logCornerY r0 (euclideanPlane z)
    A (stdBasis 0) 0= -(logCornerSign left)*X ∧
      A (stdBasis 1) 0= -(logCornerSign left)*Y ∧
      A (stdBasis 0) 1= -(logCornerSign north)*Y ∧
      A (stdBasis 1) 1= logCornerSign north*X := by
  have h0 : (fun q=>logCornerPhysicalMap S left north r0 q 0)=
      (fun p:OrbitPlane=>S.μ*logCornerSide left+logCornerSign left*logCornerX r0 p)∘euclideanPlane :=
    funext fun q=>(logCornerPhysicalMap_coords S left north r0 q).1
  have h1 : (fun q=>logCornerPhysicalMap S left north r0 q 1)=
      (fun p:OrbitPlane=>logCornerSide north+logCornerSign north*logCornerY r0 p)∘euclideanPlane :=
    funext fun q=>(logCornerPhysicalMap_coords S left north r0 q).2
  have hs0 : ContDiff ℝ ∞ (fun p:OrbitPlane=>S.μ*logCornerSide left+logCornerSign left*logCornerX r0 p) :=
    contDiff_const.add (contDiff_const.mul (logCornerX_smooth _))
  have hs1 : ContDiff ℝ ∞ (fun p:OrbitPlane=>logCornerSide north+logCornerSign north*logCornerY r0 p) :=
    contDiff_const.add (contDiff_const.mul (logCornerY_smooth _))
  simp only [logCornerPhysicalMap_dcoord,h0,h1,plane_partial (hs0.differentiable (by simp) _),
    plane_partial (hs1.differentiable (by simp) _),affine_orbD _ _ (logCornerX_smooth _),
    affine_orbD _ _ (logCornerY_smooth _),(logCornerX_derivatives _ _).1,
    (logCornerX_derivatives _ _).2,(logCornerY_derivatives _ _).1,(logCornerY_derivatives _ _).2]
  exact ⟨by ring,by ring,by ring,trivial⟩

/-- The true physical Jacobian determinant, with both inward signs. -/
theorem logCornerPhysicalMap_det (S : Space) (left north : Bool) (r0 : ℝ) (z : E₂) :
    (fderiv ℝ (logCornerPhysicalMap S left north r0) z).det =
      -(logCornerSign left)*logCornerSign north*(logCornerRadius r0 (euclideanPlane z))^2 := by
  let A:=fderiv ℝ (logCornerPhysicalMap S left north r0) z
  let e:Module.Basis (Fin 2) ℝ E₂:=(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M:=LinearMap.toMatrix e e A.toLinearMap
  have hM (i j : Fin 2) : M i j=A (stdBasis j) i := by
    change (LinearMap.toMatrix e e A.toLinearMap) i j=_
    rw [LinearMap.toMatrix_apply]
    simp [e,EuclideanSpace.basisFun_apply,stdBasis]
  obtain ⟨h00,h01,h10,h11⟩:=logCornerPhysicalMap_derivatives S left north r0 z
  change LinearMap.det A.toLinearMap=_
  rw [←LinearMap.det_toMatrix e]
  change M.det=_
  rw [Matrix.det_fin_two,hM,hM,hM,hM,h00,h01,h10,h11,
    ←logCornerRadius_sq]
  ring

theorem logCornerPhysicalMap_abs_det (S : Space) (left north : Bool) (r0 : ℝ) (z : E₂) :
    |(fderiv ℝ (logCornerPhysicalMap S left north r0) z).det|=
      (logCornerRadius r0 (euclideanPlane z))^2 := by
  rw [logCornerPhysicalMap_det,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (logCornerRadius r0 (euclideanPlane z)))]
  cases left <;> cases north <;> simp [logCornerSign]

def logCornerAxisSector : Set E₂:={z|0≤z 1 ∧ z 1≤Real.pi/6}

/-- The regular axis endpoint is included. Injectivity is only claimed on an
angular sector where the actual polar angular coordinate is unique. -/
theorem logCornerPhysicalMap_injOn (S : Space) (left north : Bool) {r0 : ℝ} (hr : 0<r0) :
    InjOn (logCornerPhysicalMap S left north r0) logCornerAxisSector := by
  intro z hz v hv he
  have hX : logCornerX r0 (euclideanPlane z)=logCornerX r0 (euclideanPlane v) := by
    have H:=congrArg (fun q:E₂=>q 0) he
    change logCornerPhysicalMap S left north r0 z 0=logCornerPhysicalMap S left north r0 v 0 at H
    rw [(logCornerPhysicalMap_coords S left north r0 z).1,
      (logCornerPhysicalMap_coords S left north r0 v).1] at H
    cases left <;> simp only [logCornerSign,logCornerSide,Bool.false_eq_true,ite_false,ite_true] at H <;>
      linarith only [H]
  have hY : logCornerY r0 (euclideanPlane z)=logCornerY r0 (euclideanPlane v) := by
    have H:=congrArg (fun q:E₂=>q 1) he
    change logCornerPhysicalMap S left north r0 z 1=logCornerPhysicalMap S left north r0 v 1 at H
    rw [(logCornerPhysicalMap_coords S left north r0 z).2,
      (logCornerPhysicalMap_coords S left north r0 v).2] at H
    cases north <;> simp only [logCornerSign,logCornerSide,Bool.false_eq_true,ite_false,ite_true] at H <;>
      linarith only [H]
  have hR : logCornerRadius r0 (euclideanPlane z)=logCornerRadius r0 (euclideanPlane v) := by
    apply (sq_eq_sq₀ (logCornerRadius_pos hr _).le (logCornerRadius_pos hr _).le).mp
    rw [←logCornerRadius_sq,←logCornerRadius_sq,hX,hY]
  have ht : z 0=v 0 := by
    unfold logCornerRadius at hR
    change r0*Real.exp (-(z 0))=r0*Real.exp (-(v 0)) at hR
    have h := Real.exp_injective (mul_left_cancel₀ hr.ne' hR)
    linarith only [h]
  have hcos : Real.cos (z 1)=Real.cos (v 1) := by
    unfold logCornerX at hX
    rw [hR] at hX
    exact mul_left_cancel₀ (logCornerRadius_pos hr _).ne' hX
  have hθ : z 1=v 1:=Real.strictAntiOn_cos.injOn
    ⟨hz.1,by linarith [hz.2,Real.pi_pos]⟩ ⟨hv.1,by linarith [hv.2,Real.pi_pos]⟩ hcos
  ext i
  fin_cases i <;> assumption

/-- Ordinary integrability under the actual Euclidean change of variables. -/
theorem logCornerPhysicalMap_integrableOn_iff (S : Space) (left north : Bool) {r0 : ℝ}
    (hr : 0<r0) {D : Set E₂} (hD : MeasurableSet D) (hsub : D⊆logCornerAxisSector)
    (f : E₂→ℝ) :
    IntegrableOn f (logCornerPhysicalMap S left north r0 '' D) volume ↔
      IntegrableOn (fun z=>(logCornerRadius r0 (euclideanPlane z))^2*
        f (logCornerPhysicalMap S left north r0 z)) D volume := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hD
    (fun z _=>((logCornerPhysicalMap_smooth S left north r0).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) ((logCornerPhysicalMap_injOn S left north hr).mono hsub)]
  simp only [logCornerPhysicalMap_abs_det,smul_eq_mul]

theorem logCornerPhysicalMap_integral (S : Space) (left north : Bool) {r0 : ℝ}
    (hr : 0<r0) {D : Set E₂} (hD : MeasurableSet D) (hsub : D⊆logCornerAxisSector)
    (f : E₂→ℝ) :
    (∫ x in logCornerPhysicalMap S left north r0 '' D,f x)=
      ∫ z in D,(logCornerRadius r0 (euclideanPlane z))^2*f (logCornerPhysicalMap S left north r0 z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hD
    (fun z _=>((logCornerPhysicalMap_smooth S left north r0).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) ((logCornerPhysicalMap_injOn S left north hr).mono hsub)]
  simp only [logCornerPhysicalMap_abs_det,smul_eq_mul]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
