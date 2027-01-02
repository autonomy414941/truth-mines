/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerWindowHBase
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerWindowHBase
import Mathlib.Tactic

/-! The actual ordinary-axis initial H package, with every center
and smaller radius chosen using the original cap-aware charts. -/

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

theorem fixedSpin_axis_physical_H_base {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin/2∧R≤1/16∧∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),4*margin≤c→c+4*margin≤S.μ*Real.pi→
      let q:=densityNormalizedAt (axisPhysicalDensityProfile S north c∘euclideanPlane) 0
      let v:=axisPhysicalVLog S north c∘euclideanPlane
      let z:=axisPhysicalTwistZ S T north c∘euclideanPlane
      let σ:=S.a∘axisPhysicalOrbit S north c∘euclideanPlane
      let K:=euclideanNewtonHarnackConstant 2
      PhysicalWindowHolderData 1 (1/3) q v z σ R N K⁻¹ K:=by
  obtain ⟨Rq,hRq,hRqcap,_hRq1,Cq,Lq,Hq⟩:=fixedSpin_axis_physical_density_C1_p96 (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨mv,hmv,hmvcap,rv,hrv,_hrvm,_hrv1,Cv,Cz,Hv⟩:=
    fixedSpin_axis_physical_fourthTwist_C1 (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨ms,hms,hmscap,rs,hrs,_hrsm,_hrs1,Cs,Hs⟩:=
    fixedSpin_axis_physical_sigma_C1 (A:=A) hΛ hJ hδ hδπ hcap
  let margin:=max Rq (max mv ms)
  have hmq:Rq≤margin:=le_max_left _ _
  have hmv':mv≤margin:=(le_max_left _ _).trans (le_max_right _ _)
  have hms':ms≤margin:=(le_max_right _ _).trans (le_max_right _ _)
  have hm:0<margin:=hRq.trans_le hmq
  have hmcap:margin≤Rcap:=max_le hRqcap (max_le hmvcap hmscap)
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
  refine ⟨margin,hm,hmcap,R,hR,by linarith only [hRqR,hmq,hm],hR1,N,hN,?_⟩
  intro S T hS hT hAl hAr north c hc hc'
  have hcq:4*Rq≤c:=by linarith only [hc,hmq]
  have hcq':c+4*Rq≤S.μ*Real.pi:=by linarith only [hc',hmq]
  have hcv:4*mv≤c:=by linarith only [hc,hmv']
  have hcv':c+4*mv≤S.μ*Real.pi:=by linarith only [hc',hmv']
  have hcs:4*ms≤c:=by linarith only [hc,hms']
  have hcs':c+4*ms≤S.μ*Real.pi:=by linarith only [hc',hms']
  let p:=axisPhysicalDensityProfile S north c∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=axisPhysicalVLog S north c∘euclideanPlane
  let z:=axisPhysicalTwistZ S T north c∘euclideanPlane
  let σ:=S.a∘axisPhysicalOrbit S north c∘euclideanPlane
  obtain ⟨_hD,_hq0,_hp0,_hQ4,hp⟩:=Hq S T hS hT hAl hAr north c hcq hcq'
  have hp':NormalizedDensityC1DataAt q 0 (Rq/32) (euclideanNewtonHarnackConstant 2) Cq Lq (15/16):=hp
  obtain ⟨hRange,hq⟩:=windowC1_normalizedDensity (q:=p) hR (by linarith only [hRqR,hRq]) hR1 hCq hp'
  obtain ⟨hv,hz,_hZ6⟩:=Hv S T hS hT hAl hAr north c hcv hcv'
  have hv':SixNormalTwistC1Data v (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hrv]) (by linarith only [hR1])
      hCv (by rw [←NNReal.coe_le_coe];norm_num) hv.v_value_gradient hv.v_derivative_holder
  have hz':SixNormalTwistC1Data z (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hrv]) (by linarith only [hR1])
      hCz le_rfl hz.value_gradient hz.gradient_holder
  obtain ⟨hs0,hs1⟩:=Hs S T hS hT hAl hAr north c hcs hcs'
  have hs':SixNormalTwistC1Data σ (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRsR,hrs]) (by linarith only [hR1])
      hCs le_rfl hs0 hs1
  have qs:ContDiff ℝ ∞ q:=((axisPhysicalDensityProfile_smooth S north c).comp
    euclideanPlane.contDiff).div_const (p 0)
  have vs:ContDiff ℝ ∞ v:=(axisPhysicalVLog_smooth S north c).comp euclideanPlane.contDiff
  have zs:ContDiff ℝ ∞ z:=(axisPhysicalTwistZ_smooth S T north c).comp euclideanPlane.contDiff
  have ss:ContDiff ℝ ∞ σ:=(S.a_smooth.comp (axisPhysicalOrbit_smooth S north c)).comp euclideanPlane.contDiff
  exact HN q v z σ _ _ qs vs zs ss hRange hq hv' hz' hs'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
