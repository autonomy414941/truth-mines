/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalSixNormalMeridianData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUniformFourthTwistValue
import Mathlib.Tactic

/-! Actual fourth twist first derivative estimate at both corners.
The normalized lower-field and twist estimates are for the same
signed native fields, and the original lifted field is retained. -/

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

private theorem cornerTwistC1_value (S:Space)(T:GlobalTwist S)(right north:Bool){R M δ:ℝ}
    (hRx:R≤S.μ*Real.pi)(hRy:R≤min δ (1/4))
    (HZ:∀x y:ℝ,(unitPhysicalChart S true true right north 0 0 (x,0)).1∈Icc 0 Real.pi→
      |y|≤min δ (1/4)→|unitPhysicalRegularTwistZ S T true right north 0 0 (x,y)|≤M):
    ∀z∈closedBall (0:E₂) R,|cornerPhysicalTwistZ S T right north (euclideanPlane z)|≤M:=by
  intro z hz
  have hzR:‖z‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hz
  have hx:|z 0|≤S.μ*Real.pi:=((microscopic_coordinate_abs_le z 0).trans hzR).trans hRx
  have hy:|z 1|≤min δ (1/4):=((microscopic_coordinate_abs_le z 1).trans hzR).trans hRy
  have hp0:0≤|z 0|/S.μ:=div_nonneg (abs_nonneg _) S.μ_pos.le
  have hp1:|z 0|/S.μ≤Real.pi:=(div_le_iff₀ S.μ_pos).mpr (by simpa [mul_comm] using hx)
  have hA:(unitPhysicalChart S true true right north 0 0 (|z 0|,0)).1∈Icc 0 Real.pi:=by
    rw [unitPhysicalChart_coords]
    cases right
    · exact ⟨hp0,hp1⟩
    · exact ⟨sub_nonneg.mpr hp1,sub_le_self _ hp0⟩
  have H:=HZ (|z 0|) (z 1) hA hy
  change |cornerPhysicalTwistZ S T right north (|z 0|,z 1)|≤M at H
  rw [euclideanPlane_apply]
  by_cases he:0≤z 0
  · simpa [abs_of_nonneg he] using H
  · rw [abs_of_neg (lt_of_not_ge he),(cornerPhysicalTwistZ_even S T right north).1] at H
    exact H

private theorem cornerTwistC1_meridian (z:OrbitPlane→ℝ)(he:DoublyEven z):
    z∘euclideanPlane=lift26 z∘radialMeridianSection26:=by
  funext p
  change z (p 0,p 1)=z (radialPoint26 (radialMeridianSection26 p))
  rw [radialMeridianSection26_point]
  by_cases h0:0≤p 0
  · rw [abs_of_nonneg h0]
    by_cases h1:0≤p 1
    · rw [abs_of_nonneg h1]
    · rw [abs_of_neg (lt_of_not_ge h1),he.2]
  · rw [abs_of_neg (lt_of_not_ge h0)]
    by_cases h1:0≤p 1
    · rw [abs_of_nonneg h1,he.1]
    · rw [abs_of_neg (lt_of_not_ge h1),he.1,he.2]

private theorem cornerTwistC1_restrict (z:OrbitPlane→ℝ)(zs:ContDiff ℝ ∞ z)(ze:DoublyEven z)
    {r:ℝ}{C:ℝ≥0}(H:SixNormalTwistC1Data (lift26 z) r C):
    SixNormalTwistC1Data (z∘euclideanPlane) r C:=by
  have J:=physicalC1_section radialMeridianSection26 radialMeridianSection26_norm
    (lift26_smooth zs ze) H.value_gradient H.gradient_holder
  rw [←cornerTwistC1_meridian z ze] at J
  exact ⟨J.1,J.2⟩

theorem fixedSpin_corner_physical_fourthTwist_C1 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃r>0,r≤1/8∧∃K C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
        let q:=cornerPhysicalDensityProfile S right north
        let v:=cornerPhysicalVLog S right north
        let z:=cornerPhysicalTwistZ S T right north
        PhysicalAxialC1Data (q∘euclideanPlane) (v∘euclideanPlane) r K∧
        SixNormalTwistC1Data (z∘euclideanPlane) r C∧SixNormalTwistC1Data (lift26 z) r C:=by
  obtain ⟨r0,hr0,hr01,K,HH⟩:=fixedSpin_corner_physical_axial_C1 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨M,hM,HZ⟩:=fixedSpin_native_regularTwistZ_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
  let R:=min (r0/2) (min (ε/2) (min δ (1/4)))
  have hR:0<R:=by dsimp[R];positivity
  have hR0:R≤r0/2:=min_le_left _ _
  have hRε:R≤ε/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hRy:R≤min δ (1/4):=(min_le_right _ _).trans (min_le_right _ _)
  have hR4:R≤1/4:=hRy.trans (min_le_right _ _)
  obtain ⟨C,HC⟩:=cornerPhysical_fourthTwist_C1_of_meridional_data (H:=K)
    hR hR4 hM K.coe_nonneg
  refine ⟨R/32,by positivity,by linarith only [hR4],K,C,?_⟩
  intro S T hS hT hAl hAr right north
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hRx:R<S.μ*Real.pi:=by linarith only [hRε,hε,Hε S hS hspin]
  have H:PhysicalAxialC1Data (cornerPhysicalDensityProfile S right north∘euclideanPlane)
      (cornerPhysicalVLog S right north∘euclideanPlane) r0 K:=
    HH S T hS hT hAl hAr right north
  have hd:=cornerSixNormalMeridianData_of_axialC1 S right north hR (by linarith only [hR0]) H
  have hz:=cornerTwistC1_value S T right north hRx.le hRy
    (HZ S T hS hT hAl hAr true right north 0 0)
  have hTw:=HC S T right north hRx hd hz
  exact ⟨H.mono (by linarith only [hR0,hr0]),
    cornerTwistC1_restrict _ (cornerPhysicalTwistZ_smooth S T right north)
      (cornerPhysicalTwistZ_even S T right north) hTw,hTw⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
