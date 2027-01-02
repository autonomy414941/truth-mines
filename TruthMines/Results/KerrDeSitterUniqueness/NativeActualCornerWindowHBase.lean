/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowHolderData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualNearSigmaC1
import Mathlib.Tactic

/-! The actual same-field initial H package at both corner types.
The density normalization is its true value at the same physical
center; the axial, twist and conformal fields are unchanged. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem windowC1_normalizedDensity {q:E₂→ℝ}{r R K:ℝ}{C L H:ℝ≥0}
    (hR:0<R)(hr:3*R/2≤r)(hR1:R≤1/16)(hC:C≤H)
    (hq:NormalizedDensityC1DataAt (densityNormalizedAt q 0) 0 r K C L (15/16)):
    (∀x∈closedBall (0:E₂) R,K⁻¹≤densityNormalizedAt q 0 x∧densityNormalizedAt q 0 x≤K)∧
    SixNormalTwistC1Data (densityNormalizedAt q 0) (3*R/2) H:=by
  have hsub:closedBall (0:E₂) R⊆closedBall 0 r:=closedBall_subset_closedBall (by linarith only [hR,hr])
  exact ⟨fun x hx=>hq.positive_range x (hsub hx),
    physicalWindow_C1_data_restrict hr (by linarith only [hR1]) hC (by rw [←NNReal.coe_le_coe];norm_num)
      hq.value_gradient hq.derivative_holder⟩

theorem fixedSpin_corner_physical_H_base {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1/16∧∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      let q:=densityNormalizedAt (cornerPhysicalDensityProfile S right north∘euclideanPlane) 0
      let v:=cornerPhysicalVLog S right north∘euclideanPlane
      let z:=cornerPhysicalTwistZ S T right north∘euclideanPlane
      let σ:=S.a∘cornerPhysicalOrbit S right north∘euclideanPlane
      let K:=euclideanNewtonHarnackConstant 4
      PhysicalWindowHolderData 1 (1/3) q v z σ R N K⁻¹ K:=by
  obtain ⟨Rq,hRq,_hRq1,Cq,Lq,Hq⟩:=fixedSpin_corner_physical_density_C1_p96 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨rv,hrv,_hrv1,Cv,Cz,Hv⟩:=fixedSpin_corner_physical_fourthTwist_C1 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨rs,hrs,_hrs1,Cs,Hs⟩:=fixedSpin_corner_physical_sigma_C1 (A:=A) hΛ hJ hδ hδπ
  let R:=min (Rq/128) (min (rv/2) (min (rs/2) (1/16)))
  have hR:0<R:=by dsimp[R];positivity
  have hRqR:R≤Rq/128:=min_le_left _ _
  have hRvR:R≤rv/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hRsR:R≤rs/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR1:R≤1/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let H:=max Cq (max Cv (max Cz Cs))
  have hCq:Cq≤H:=le_max_left _ _
  have hCv:Cv≤H:=(le_max_left _ _).trans (le_max_right _ _)
  have hCz:Cz≤H:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCs:Cs≤H:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨N,hN,HN⟩:=physicalWindowHolderData_of_C1 hR H
  refine ⟨R,hR,hR1,N,hN,?_⟩
  intro S T hS hT hAl hAr right north
  let p:=cornerPhysicalDensityProfile S right north∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=cornerPhysicalVLog S right north∘euclideanPlane
  let z:=cornerPhysicalTwistZ S T right north∘euclideanPlane
  let σ:=S.a∘cornerPhysicalOrbit S right north∘euclideanPlane
  obtain ⟨_hD,_hq0,_hp0,_hQ6,hp⟩:=Hq S T hS hT hAl hAr right north
  have hp':NormalizedDensityC1DataAt q 0 (Rq/32) (euclideanNewtonHarnackConstant 4) Cq Lq (15/16):=hp
  obtain ⟨hRange,hq⟩:=windowC1_normalizedDensity (q:=p) hR (by linarith only [hRqR,hRq]) hR1 hCq hp'
  obtain ⟨hv,hz,_hZ6⟩:=Hv S T hS hT hAl hAr right north
  have hv':SixNormalTwistC1Data v (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hrv]) (by linarith only [hR1])
      hCv (by rw [←NNReal.coe_le_coe];norm_num) hv.v_value_gradient hv.v_derivative_holder
  have hz':SixNormalTwistC1Data z (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hrv]) (by linarith only [hR1])
      hCz le_rfl hz.value_gradient hz.gradient_holder
  obtain ⟨hs0,hs1⟩:=Hs S T hS hT hAl hAr right north
  have hs':SixNormalTwistC1Data σ (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRsR,hrs]) (by linarith only [hR1])
      hCs le_rfl hs0 hs1
  have qs:ContDiff ℝ ∞ q:=( (cornerPhysicalDensityProfile_smooth S right north).comp
    euclideanPlane.contDiff).div_const (p 0)
  have vs:ContDiff ℝ ∞ v:=(cornerPhysicalVLog_smooth S right north).comp euclideanPlane.contDiff
  have zs:ContDiff ℝ ∞ z:=(cornerPhysicalTwistZ_smooth S T right north).comp euclideanPlane.contDiff
  have ss:ContDiff ℝ ∞ σ:=(S.a_smooth.comp (cornerPhysicalOrbit_smooth S right north)).comp euclideanPlane.contDiff
  exact HN q v z σ _ _ qs vs zs ss hRange hq hv' hz' hs'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
