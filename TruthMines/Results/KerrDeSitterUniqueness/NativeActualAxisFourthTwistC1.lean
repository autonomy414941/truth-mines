/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerFourthTwistC1
import Mathlib.Tactic

/-! Actual ordinary-axis fourth-twist H3 estimate with the
adjustable longitudinal center margins. -/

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
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem axisTwistC1_value (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ){R M δ:ℝ}
    (hc:R≤c)(hc':c+R≤S.μ*Real.pi)(hRy:R≤min δ (1/4))
    (HZ:∀x y:ℝ,(unitPhysicalChart S false true false north c 0 (x,0)).1∈Icc 0 Real.pi→
      |y|≤min δ (1/4)→|unitPhysicalRegularTwistZ S T false false north c 0 (x,y)|≤M):
    ∀z∈closedBall (0:E₂) R,|axisPhysicalTwistZ S T north c (euclideanPlane z)|≤M:=by
  intro z hz
  have hzR:‖z‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hz
  have hx:|z 1|≤R:=(microscopic_coordinate_abs_le z 1).trans hzR
  have hy:|z 0|≤min δ (1/4):=((microscopic_coordinate_abs_le z 0).trans hzR).trans hRy
  have hp0:0≤(c+z 1)/S.μ:=div_nonneg (by linarith only [(abs_le.mp hx).1,hc]) S.μ_pos.le
  have hp1:(c+z 1)/S.μ≤Real.pi:=(div_le_iff₀ S.μ_pos).mpr (by
    have H:c+z 1≤S.μ*Real.pi:=by linarith only [(abs_le.mp hx).2,hc']
    simpa [mul_comm] using H)
  have hA:(unitPhysicalChart S false true false north c 0 (z 1,0)).1∈Icc 0 Real.pi:=by
    rw [unitPhysicalChart_coords]
    exact ⟨hp0,hp1⟩
  exact HZ (z 1) (z 0) hA hy

private theorem axisTwistC1_meridian (z:OrbitPlane→ℝ)(he:∀x y,z (-x,y)=z (x,y)):
    z∘euclideanPlane=lift61 z∘radialMeridianSection61:=by
  funext p
  change z (p 0,p 1)=z (radialPoint61 (radialMeridianSection61 p))
  rw [radialMeridianSection61_point]
  by_cases h0:0≤p 0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg (lt_of_not_ge h0),he]

private theorem axisTwistC1_restrict (z:OrbitPlane→ℝ)(zs:ContDiff ℝ ∞ z)(ze:∀x y,z (-x,y)=z (x,y))
    {r:ℝ}{C:ℝ≥0}(H:SixNormalTwistC1Data (lift61 z) r C):
    SixNormalTwistC1Data (z∘euclideanPlane) r C:=by
  have J:=physicalC1_section radialMeridianSection61 radialMeridianSection61_norm
    (lift61_smooth zs ze) H.value_gradient H.gradient_holder
  rw [←axisTwistC1_meridian z ze] at J
  exact ⟨J.1,J.2⟩

theorem fixedSpin_axis_physical_fourthTwist_C1 {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin/2∧r≤1/8∧∃K C:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀(north:Bool)(c:ℝ),4*margin≤c→c+4*margin≤S.μ*Real.pi→
        let q:=axisPhysicalDensityProfile S north c
        let v:=axisPhysicalVLog S north c
        let z:=axisPhysicalTwistZ S T north c
        PhysicalAxialC1Data (q∘euclideanPlane) (v∘euclideanPlane) r K∧
        SixNormalTwistC1Data (z∘euclideanPlane) r C∧SixNormalTwistC1Data (lift61 z) r C:=by
  obtain ⟨margin,hm,hmcap,r0,hr0,hrm,hr01,K,HH⟩:=
    fixedSpin_axis_physical_axial_C1 (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨M,hM,HZ⟩:=fixedSpin_native_regularTwistZ_uniform (A:=A) hΛ hJ hδ hδπ
  let R:=min (r0/2) (min δ (1/4))
  have hR:0<R:=by dsimp[R];positivity
  have hR0:R≤r0/2:=min_le_left _ _
  have hRy:R≤min δ (1/4):=min_le_right _ _
  have hR4:R≤1/4:=hRy.trans (min_le_right _ _)
  obtain ⟨C,HC⟩:=axisPhysical_fourthTwist_C1_of_meridional_data (H:=K)
    hR hR4 hM K.coe_nonneg
  refine ⟨margin,hm,hmcap,R/32,by positivity,by linarith only [hR0,hrm,hm],
    by linarith only [hR4],K,C,?_⟩
  intro S T hS hT hAl hAr north c hc hc'
  have hRc:R≤c:=by linarith only [hR0,hrm,hm,hc]
  have hRc':c+R≤S.μ*Real.pi:=by linarith only [hR0,hrm,hm,hc']
  have H:PhysicalAxialC1Data (axisPhysicalDensityProfile S north c∘euclideanPlane)
      (axisPhysicalVLog S north c∘euclideanPlane) r0 K:=
    HH S T hS hT hAl hAr north c hc hc'
  have hd:=axisSixNormalMeridianData_of_axialC1 S north c hR (by linarith only [hR0]) H
  have hz:=axisTwistC1_value S T north c hRc hRc' hRy
    (HZ S T hS hT hAl hAr false false north c 0)
  have hTw:=HC S T north c hRc hRc' hd hz
  exact ⟨H.mono (by linarith only [hR0,hr0]),
    axisTwistC1_restrict _ (axisPhysicalTwistZ_smooth S T north c)
      (axisPhysicalTwistZ_even S T north c) hTw,hTw⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
