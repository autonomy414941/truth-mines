/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupWindowEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonicTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! # Physical open-horizon reflection coordinates

The two target fields are genuinely smooth across each open horizon.
The signed affine coordinate maps preserve physical Lebesgue measure,
the Laplacian and the square of the Euclidean gradient. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def horizonAffineLinear (flip:Bool):E₂→L[ℝ]E₂ :=
  if flip then microscopicReverseD else ContinuousLinearMap.id ℝ E₂

def horizonAffine (a b:ℝ)(flip:Bool)(z:E₂):E₂ :=
  microscopicEuclidean (a,b)+horizonAffineLinear flip z

theorem horizonAffine_coords (a b:ℝ)(flip:Bool)(z:E₂):
    (horizonAffine a b flip z) 0=a+(if flip then -z 0 else z 0) ∧
    (horizonAffine a b flip z) 1=b+z 1:=by
  cases flip <;> constructor <;> simp [horizonAffine,horizonAffineLinear,microscopicReverseD,
    microscopicEuclidean,stdBasis]
  ring

theorem horizonAffine_smooth (a b:ℝ)(flip:Bool):ContDiff ℝ ∞ (horizonAffine a b flip):=
  contDiff_const.add (horizonAffineLinear flip).contDiff

private theorem horizonAffine_deriv (a b:ℝ)(flip:Bool)(z:E₂):
    HasFDerivAt (horizonAffine a b flip) (horizonAffineLinear flip) z:=by
  have h := (hasFDerivAt_const (microscopicEuclidean (a,b)) z).add (horizonAffineLinear flip).hasFDerivAt
  convert h using 1
  · funext w
    rfl
  · rw [zero_add]

private def horizonSign (flip:Bool)(i:Fin 2):ℝ := if flip ∧ i=0 then -1 else 1

private theorem horizonAffine_basis (flip:Bool)(i:Fin 2):
    horizonAffineLinear flip (stdBasis i)=horizonSign flip i • stdBasis i:=by
  ext j
  cases flip <;> fin_cases i <;> fin_cases j <;>
    norm_num [horizonAffineLinear,microscopicReverseD,horizonSign,stdBasis]

private theorem horizonAffine_partial (a b:ℝ)(flip:Bool){f:E₂→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (horizonAffine a b flip z))(i:Fin 2):
    partialDeriv i (f∘horizonAffine a b flip) z=
      horizonSign flip i*partialDeriv i f (horizonAffine a b flip z):=by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.comp z (horizonAffine_deriv a b flip z)).fderiv,
    ContinuousLinearMap.comp_apply,horizonAffine_basis,map_smul,smul_eq_mul]

theorem horizonAffine_gradSq (a b:ℝ)(flip:Bool){f:E₂→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (horizonAffine a b flip z)):
    gradSq (f∘horizonAffine a b flip) z=gradSq f (horizonAffine a b flip z):=by
  unfold gradSq
  apply Finset.sum_congr rfl
  intro i _
  rw [horizonAffine_partial a b flip hf i]
  cases flip <;> fin_cases i <;> simp [horizonSign]

theorem horizonAffine_laplacian (a b:ℝ)(flip:Bool){f:E₂→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (horizonAffine a b flip z)):
    Δ (f∘horizonAffine a b flip) z=Δ f (horizonAffine a b flip z):=by
  let H:=horizonAffine a b flip
  have hs:ContDiffAt ℝ ∞ (f∘H) z:=hf.comp z (horizonAffine_smooth a b flip).contDiffAt
  rw [euclidean_laplacian_eq_partial_sum hs,euclidean_laplacian_eq_partial_sum hf]
  apply Finset.sum_congr rfl
  intro i _
  have hf1 : ContDiffAt ℝ 1 f (H z) := hf.of_le (by simp)
  have hh : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 f (H w) :=
    (horizonAffine_smooth a b flip).continuous.continuousAt.tendsto.eventually (hf1.eventually (by simp))
  have he : partialDeriv i (f∘H) =ᶠ[𝓝 z] fun w=>horizonSign flip i*partialDeriv i f (H w) := by
    filter_upwards [hh] with w hw
    exact horizonAffine_partial a b flip (hw.differentiableAt (by simp)) i
  have hd : ContDiffAt ℝ ∞ (partialDeriv i f) (H z) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  change fderiv ℝ (partialDeriv i (f∘H)) z (stdBasis i)=_
  rw [he.fderiv_eq]
  have hj := ((hd.comp z (horizonAffine_smooth a b flip).contDiffAt).differentiableAt
    (by simp)).hasFDerivAt.const_mul (horizonSign flip i)
  change fderiv ℝ (fun w=>horizonSign flip i*(partialDeriv i f∘H) w) z (stdBasis i)=_
  rw [hj.fderiv]
  change horizonSign flip i*partialDeriv i (partialDeriv i f∘H) z=_
  rw [horizonAffine_partial a b flip (hd.differentiableAt (by simp)) i]
  cases flip <;> fin_cases i <;> simp [horizonSign,partialDeriv]

def horizonAffineEquiv (a b:ℝ)(flip:Bool):E₂≃ᵐ E₂ :=
  { toEquiv := {
      toFun := horizonAffine a b flip
      invFun := horizonAffine (if flip then a else -a) (-b) flip
      left_inv := by
        intro z
        ext i
        have h:=horizonAffine_coords a b flip z
        have h':=horizonAffine_coords (if flip then a else -a) (-b) flip
          (horizonAffine a b flip z)
        fin_cases i <;> cases flip <;> simp_all
      right_inv := by
        intro z
        ext i
        have h:=horizonAffine_coords (if flip then a else -a) (-b) flip z
        have h':=horizonAffine_coords a b flip
          (horizonAffine (if flip then a else -a) (-b) flip z)
        fin_cases i <;> cases flip <;> simp_all }
    measurable_toFun := (horizonAffine_smooth a b flip).continuous.measurable
    measurable_invFun := (horizonAffine_smooth _ _ flip).continuous.measurable }

theorem horizonAffine_preserving (a b:ℝ)(flip:Bool):
    MeasurePreserving (horizonAffine a b flip) volume volume:=by
  let f:ℝ→ℝ:=fun x=>a+(if flip then -x else x)
  let g:ℝ→ℝ:=fun y=>b+y
  have hf:MeasurePreserving f volume volume:=by
    cases flip
    · exact measurePreserving_add_left volume a
    · exact (measurePreserving_add_left volume a).comp (Measure.measurePreserving_neg volume)
  have hg:MeasurePreserving g volume volume:=measurePreserving_add_left volume b
  have hfg:MeasurePreserving (Prod.map f g) (volume:Measure OrbitPlane) volume:=by
    rw [Measure.volume_eq_prod]
    exact hf.prod hg
  have H:=microscopicMeasureEquiv_preserving.comp (hfg.comp euclideanPlane_measurePreserving)
  convert H using 1
  funext z
  have h:=horizonAffine_coords a b flip z
  ext i
  fin_cases i <;> simpa [microscopicMeasureEquiv_apply,microscopicEuclidean,euclideanPlane_apply,
    f,g,stdBasis] using (by first | exact h.1 | exact h.2)

def nativeOpenHorizonPull (S:Space)(right:Bool)(y₀:ℝ)(f:OrbitPlane→ℝ)(z:E₂):ℝ:=
  f (horizonOrbit S right (z 0,y₀+z 1))

def nativeOpenHorizonPoint (S:Space)(right:Bool)(y₀:ℝ):E₂→E₂ :=
  horizonAffine (if right then S.μ*Real.pi else 0) y₀ right

theorem nativeOpenHorizonPull_eq (S:Space)(right:Bool)(y₀:ℝ)(f:OrbitPlane→ℝ):
    nativeOpenHorizonPull S right y₀ f=
      physicalTargetScalar S f∘nativeOpenHorizonPoint S right y₀:=by
  funext z
  have h:=horizonAffine_coords (if right then S.μ*Real.pi else 0) y₀ right z
  simp only [nativeOpenHorizonPull,physicalTargetScalar,physicalTargetPoint,nativeOpenHorizonPoint,
    Function.comp_apply]
  rw [euclideanPlane_apply,h.1,h.2]
  cases right
  · simp [horizonOrbit]
  · congr 1
    apply Prod.ext
    · simp [horizonOrbit]
      field_simp [S.μ_pos.ne']
      ring
    · rfl

theorem nativeOpenHorizon_target_p_eq (S:Space)(T:GlobalTwist S):
    (actualTargetBackground S T).p=fun z=>Real.log (S.V z):=by
  change (nativeRegularFields S T).logAxial=_
  unfold RegularTrialFields.logAxial
  rw [nativeRegularFields_axial]

theorem nativePhysicalPQ_smoothAt (S:Space)(T:GlobalTwist S){z:E₂}
    (hy:z 1∈Ioo (0:ℝ) Real.pi):
    ContDiffAt ℝ ∞ (physicalCoord S T 1) z ∧ ContDiffAt ℝ ∞ (physicalCoord S T 2) z:=by
  have hp:0<S.V (physicalTargetPoint S z):=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have hV:ContDiffAt ℝ ∞ (fun w=>Real.log (S.V (physicalTargetPoint S w))) z:=
    ((V_smooth S).contDiffAt.comp z (physicalTargetPoint_smooth S).contDiffAt).log hp.ne'
  have hA:ContDiffAt ℝ ∞ (S.a∘physicalTargetPoint S) z:=
    S.a_smooth.contDiffAt.comp z (physicalTargetPoint_smooth S).contDiffAt
  constructor
  · change ContDiffAt ℝ ∞ (physicalTargetScalar S (actualTargetBackground S T).p) z
    rw [nativeOpenHorizon_target_p_eq]
    exact hV
  · change ContDiffAt ℝ ∞ (physicalTargetScalar S (actualTargetBackground S T).q) z
    rw [show (actualTargetBackground S T).q=fun w=>S.a w+Real.log (S.V w) from
      nativeRegularFields_conformalLogField S T]
    exact hA.add hV

theorem nativeOpenHorizonPQ_smoothAt (S:Space)(T:GlobalTwist S)(right:Bool)(y₀:ℝ){z:E₂}
    (hy:y₀+z 1∈Ioo (0:ℝ) Real.pi):
    ContDiffAt ℝ ∞ (nativeOpenHorizonPull S right y₀ (actualTargetBackground S T).p) z ∧
    ContDiffAt ℝ ∞ (nativeOpenHorizonPull S right y₀ (actualTargetBackground S T).q) z:=by
  have H:=nativePhysicalPQ_smoothAt S T (z:=nativeOpenHorizonPoint S right y₀ z)
    ((horizonAffine_coords (if right then S.μ*Real.pi else 0) y₀ right z).2 ▸ hy)
  rw [nativeOpenHorizonPull_eq,nativeOpenHorizonPull_eq]
  exact ⟨H.1.comp z (horizonAffine_smooth _ _ right).contDiffAt,
    H.2.comp z (horizonAffine_smooth _ _ right).contDiffAt⟩

theorem nativeOpenHorizonPQ_even (S:Space)(T:GlobalTwist S)(right:Bool)(y₀:ℝ):
    let N:=horizonAffine 0 0 true
    let p:=nativeOpenHorizonPull S right y₀ (actualTargetBackground S T).p
    let q:=nativeOpenHorizonPull S right y₀ (actualTargetBackground S T).q
    p∘N=p ∧ q∘N=q:=by
  dsimp only
  constructor <;> funext z
  · have He:=horizonAffine_coords 0 0 true z
    simp only [ite_true,zero_add] at He
    simp only [Function.comp_apply,nativeOpenHorizonPull,nativeOpenHorizon_target_p_eq]
    rw [He.1,He.2]
    change Real.log (S.V (horizonOrbit S right (-z 0,y₀+z 1)))=
      Real.log (S.V (horizonOrbit S right (z 0,y₀+z 1)))
    cases right
    · change Real.log (Real.sin (y₀+z 1)*S.v₀ ((-z 0)/S.μ,y₀+z 1))=
        Real.log (Real.sin (y₀+z 1)*S.v₀ (z 0/S.μ,y₀+z 1))
      rw [neg_div,(S.v₀_reflected (z 0/S.μ) (y₀+z 1)).1]
    · rw [show horizonOrbit S true (-z 0,y₀+z 1)=
        (2*Real.pi-(Real.pi-z 0/S.μ),y₀+z 1) by simp [horizonOrbit]; ring]
      simp [horizonOrbit,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,
        (S.v₀_reflected (Real.pi-z 0/S.μ) (y₀+z 1)).2.1]
  · have He:=horizonAffine_coords 0 0 true z
    simp only [ite_true,zero_add] at He
    simp only [Function.comp_apply,nativeOpenHorizonPull]
    rw [He.1,He.2]
    cases right
    · change (actualTargetBackground S T).q ((-z 0)/S.μ,y₀+z 1)=
        (actualTargetBackground S T).q (z 0/S.μ,y₀+z 1)
      rw [neg_div]
      exact (nativeHorizonSquarePotential_even S T (z 0/S.μ) (y₀+z 1)).1
    · rw [show horizonOrbit S true (-z 0,y₀+z 1)=
        (2*Real.pi-(Real.pi-z 0/S.μ),y₀+z 1) by simp [horizonOrbit]; ring]
      exact (nativeHorizonSquarePotential_even S T (Real.pi-z 0/S.μ) (y₀+z 1)).2

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
