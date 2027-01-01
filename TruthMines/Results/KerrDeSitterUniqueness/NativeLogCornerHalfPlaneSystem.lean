/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerMatchedNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupScaling
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistEquations
import Mathlib.Tactic

/-! # Actual scalar target system in packed logarithmic corner coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem corner_orbit_fields_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)
    {w:OrbitPlane}(hw:logCornerMap S.μ left north r0 w∈Exterior):
    ContDiffAt ℝ ∞ (logCornerP S T left north r0) w∧
    ContDiffAt ℝ ∞ (logCornerActualY S T left north r0) w∧
    ContDiffAt ℝ ∞ (logCornerA S left north r0) w∧
    ContDiffAt ℝ ∞ (fun v=>Real.log (logCornerR S T left north r0 v)) w:=by
  let x:=logCornerMap S.μ left north r0 w
  let A:=actualTargetBackground S T
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have hmap:= (logCornerMap_smooth S.μ left north r0).contDiffAt (x:=w)
  have ps:ContDiffAt ℝ ∞ A.p x:=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt (O.mem_nhds hw)
  have Ys:ContDiffAt ℝ ∞ A.Y x:=T.smooth.contDiffAt
  have as:ContDiffAt ℝ ∞ (nativeAxisLogLapse S) x:=(U_smooth S).contDiffAt.log (U_pos S hw).ne'
  exact ⟨ps.comp w hmap,Ys.comp w hmap,(as.comp w hmap).sub contDiffAt_const,
    (logCornerR_smooth S T left north r0).contDiffAt.log (logCornerR_pos S T left north r0 hw).ne'⟩

/-- Actual packed fields and the literal logarithmic drift are smooth on
the physical open corner domain. No uniform bound is inferred. -/
theorem nativeLogCorner_halfPlane_fields_smooth (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0):
    let U:=logCornerDifferenceDomain S left north r0
    let p:=logCornerP S T left north r0∘euclideanPlane
    let Y:=logCornerActualY S T left north r0∘euclideanPlane
    let a:=logCornerA S left north r0∘euclideanPlane
    let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
    let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
    ContDiffOn ℝ ∞ p U∧ContDiffOn ℝ ∞ Y U∧ContDiffOn ℝ ∞ a U∧
    ContDiffOn ℝ ∞ f U∧ContDiffOn ℝ ∞ V U∧
      ∀i:Fin 2,ContDiffOn ℝ ∞ (partialDeriv i f) U:=by
  let U:=logCornerDifferenceDomain S left north r0
  let p:=logCornerP S T left north r0∘euclideanPlane
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let a:=logCornerA S left north r0∘euclideanPlane
  let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
  let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
  have hs:∀z∈U,ContDiffAt ℝ ∞ p z∧ContDiffAt ℝ ∞ Y z∧
      ContDiffAt ℝ ∞ a z∧ContDiffAt ℝ ∞ f z:=by
    intro z hz
    obtain ⟨hp,hY,ha,hf⟩:=corner_orbit_fields_smoothAt S T left north r0 (w:=euclideanPlane z) hz
    exact ⟨hp.comp z euclideanPlane.contDiff.contDiffAt,hY.comp z euclideanPlane.contDiff.contDiffAt,
      ha.comp z euclideanPlane.contDiff.contDiffAt,hf.comp z euclideanPlane.contDiff.contDiffAt⟩
  have hf:ContDiffOn ℝ ∞ f U:=fun z hz=>(hs z hz).2.2.2.contDiffWithinAt
  have hV:ContDiff ℝ ∞ V:=((logCornerQ_reflected_smooth S left north hr).comp euclideanPlane.contDiff).div_const _
  exact ⟨fun z hz=>(hs z hz).1.contDiffWithinAt,fun z hz=>(hs z hz).2.1.contDiffWithinAt,
    fun z hz=>(hs z hz).2.2.1.contDiffWithinAt,hf,hV.contDiffOn,
    fun i=>((hf.fderiv_of_isOpen (logCornerDifferenceDomain_open S left north r0) (m:=∞) (by simp)).clm_apply contDiffOn_const)⟩

private theorem packed_physicalDot {u v:OrbitPlane→ℝ}{z:E₂}
    (hu:DifferentiableAt ℝ u (euclideanPlane z))(hv:DifferentiableAt ℝ v (euclideanPlane z)):
    physicalGradientDot (u∘euclideanPlane) (v∘euclideanPlane) z=
      conformalDot 1 u v (euclideanPlane z):=by
  unfold physicalGradientDot
  simp only [Fin.sum_univ_two,plane_partial hu,plane_partial hv]
  change _=(1:ℝ)⁻¹^2*(orbD 0 u (euclideanPlane z)*orbD 0 v (euclideanPlane z))+
    orbD 1 u (euclideanPlane z)*orbD 1 v (euclideanPlane z)
  ring

/-- Literal normalized Ernst equations, drift, and energy under the
actual conformal logarithmic coordinate change, before any blowup or
compactness argument. -/
theorem nativeLogCorner_halfPlane_system (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){z:E₂}(hz:z∈logCornerDifferenceDomain S left north r0):
    let p:=logCornerP S T left north r0∘euclideanPlane
    let Y:=logCornerActualY S T left north r0∘euclideanPlane
    let a:=logCornerA S left north r0∘euclideanPlane
    let f:=(fun w=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
    let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
    let D:=fun z i=>partialDeriv i f z
    Δ p z=halfPlanePSource p Y D V z∧
    Δ Y z=halfPlaneYSource p Y D z∧
    (∑i:Fin 2,(hyperbolicZ p Y i z)^2)=logCornerTwistSource S T left north r0 (euclideanPlane z)∧
    Frequency.gradSq p z=conformalDot 1 (logCornerP S T left north r0) (logCornerP S T left north r0) (euclideanPlane z)∧
    Frequency.gradSq a z=conformalDot 1 (logCornerA S left north r0) (logCornerA S left north r0) (euclideanPlane z)∧
    f z=a z+p z∧
    planarGradient a z+planarGradient p z=planarGradient f z:=by
  let w:=euclideanPlane z
  let m:=logCornerMap S.μ left north r0
  let x:=m w
  let A:=actualTargetBackground S T
  let P:=logCornerP S T left north r0
  let Y0:=logCornerActualY S T left north r0
  let A0:=logCornerA S left north r0
  let F:=fun v=>Real.log (logCornerR S T left north r0 v)
  let p:=P∘euclideanPlane
  let Y:=Y0∘euclideanPlane
  let a:=A0∘euclideanPlane
  let f:=F∘euclideanPlane
  let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
  let D:=fun z i=>partialDeriv i f z
  let R2:=(logCornerRadius r0 w)^2
  have hw:x∈Exterior:=hz
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have ρs:ContDiffAt ℝ ∞ A.ρ x:=(nativeRegularFields S T).rho_smooth.contDiffAt
  have ps:ContDiffAt ℝ ∞ A.p x:=(nativeRegularFields S T).logAxial_smoothOn.contDiffAt (O.mem_nhds hw)
  have Ys:ContDiffAt ℝ ∞ A.Y x:=T.smooth.contDiffAt
  obtain ⟨hP,hY,hA,hF⟩:=corner_orbit_fields_smoothAt S T left north r0 hw
  have ρp:0<A.ρ x:=native_axis_rho_pos S T hw
  obtain ⟨_,hp0,_,hy0⟩:=targetEquations_semilinear S.μ A ρs ps Ys ρp (actualTargetBackground_equations S T hw)
  have hpD:drift S.μ A.ρ A.p x= -targetPotential A x-2*targetTwistEnergy S.μ A x:=by
    rw [drift_target_form S.μ A ps,hp0]
    ring
  have hyD:drift S.μ A.ρ A.Y x=4*targetGradientDot S.μ A.p A.Y x:=by
    rw [drift_target_form S.μ A Ys,hy0]
    ring
  have hpPull:=corner_logDrift_pull S T left north r0 0 hw ps
  have hyPull:=corner_logDrift_pull S T left north r0 0 hw Ys
  simp only [add_zero] at hpPull hyPull
  change conformalLaplacian 1 P w+conformalDot 1 F P w=R2*drift S.μ A.ρ A.p x at hpPull
  change conformalLaplacian 1 Y0 w+conformalDot 1 F Y0 w=R2*drift S.μ A.ρ A.Y x at hyPull
  have hPP:physicalGradientDot p p z=conformalDot 1 P P w:=packed_physicalDot (hP.differentiableAt (by simp)) (hP.differentiableAt (by simp))
  have hAA:physicalGradientDot a a z=conformalDot 1 A0 A0 w:=packed_physicalDot (hA.differentiableAt (by simp)) (hA.differentiableAt (by simp))
  have hFP:halfPlaneDriftDot D p z=conformalDot 1 F P w:=
    packed_physicalDot (hF.differentiableAt (by simp)) (hP.differentiableAt (by simp))
  have hFY:halfPlaneDriftDot D Y z=conformalDot 1 F Y0 w:=
    packed_physicalDot (hF.differentiableAt (by simp)) (hY.differentiableAt (by simp))
  have hPY:physicalGradientDot p Y z=R2*targetGradientDot S.μ A.p A.Y x:=by
    rw [packed_physicalDot (hP.differentiableAt (by simp)) (hY.differentiableAt (by simp))]
    exact logCornerPull_dot _ _ _ _ (ps.differentiableAt (by simp)) (Ys.differentiableAt (by simp))
  have hYY:physicalGradientDot Y Y z=R2*targetGradientDot S.μ A.Y A.Y x:=by
    rw [packed_physicalDot (hY.differentiableAt (by simp)) (hY.differentiableAt (by simp))]
    exact logCornerPull_dot _ _ _ _ (Ys.differentiableAt (by simp)) (Ys.differentiableAt (by simp))
  have hZ:(∑i:Fin 2,(hyperbolicZ p Y i z)^2)=logCornerTwistSource S T left north r0 w:=by
    calc
      _=(1/4:ℝ)*Real.exp (-4*p z)*physicalGradientDot Y Y z:=by
        unfold hyperbolicZ physicalGradientDot
        rw [Fin.sum_univ_two,Fin.sum_univ_two,show -4*p z=(-2*p z)+(-2*p z) by ring,Real.exp_add]
        ring
      _=_:=by
        rw [hYY]
        change (1/4:ℝ)*Real.exp (-4*A.p x)*(R2*targetGradientDot S.μ A.Y A.Y x)=
          R2*targetTwistEnergy S.μ A x
        unfold targetTwistEnergy
        ring
  have hV:V z=R2*targetPotential A x:=by
    change logCornerQ S left north r0 w/2=_
    rw [logCornerQ_eq S T left north r0 hr]
    change R2*(2*targetPotential A x)/2=_
    ring
  have hpf:Δ p z=halfPlanePSource p Y D V z:=by
    rw [cornerPacked_laplacian hP,halfPlanePSource,hFP,hZ,hV]
    rw [hpD] at hpPull
    change _= -conformalDot 1 F P w-2*(R2*targetTwistEnergy S.μ A x)-R2*targetPotential A x
    linarith only [hpPull]
  have hyf:Δ Y z=halfPlaneYSource p Y D z:=by
    rw [cornerPacked_laplacian hY,halfPlaneYSource,hFY,hPY,hyD] at *
    linarith only [hyPull]
  have hGp:Frequency.gradSq p z=conformalDot 1 P P w:=by
    rw [←hPP]
    simp only [Frequency.gradSq,physicalGradientDot,pow_two]
  have hGa:Frequency.gradSq a z=conformalDot 1 A0 A0 w:=by
    rw [←hAA]
    simp only [Frequency.gradSq,physicalGradientDot,pow_two]
  have hval:f z=a z+p z:=logCorner_density_log_eq S T left north r0 hw
  have hgerm:f=ᶠ[𝓝 z] (fun y=>a y+p y):=by
    filter_upwards [(logCornerDifferenceDomain_open S left north r0).mem_nhds hz] with y hy
    exact logCorner_density_log_eq S T left north r0 hy
  have hPa:DifferentiableAt ℝ a z:=(hA.comp z euclideanPlane.contDiff.contDiffAt).differentiableAt (by simp)
  have hPp:DifferentiableAt ℝ p z:=(hP.comp z euclideanPlane.contDiff.contDiffAt).differentiableAt (by simp)
  have hgrad:planarGradient a z+planarGradient p z=planarGradient f z:=by
    ext i
    change partialDeriv i a z+partialDeriv i p z=partialDeriv i f z
    rw [←partialDeriv_add hPa hPp]
    unfold partialDeriv
    rw [hgerm.fderiv_eq]
  exact ⟨hpf,hyf,hZ,hGp,hGa,hval,hgrad⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
