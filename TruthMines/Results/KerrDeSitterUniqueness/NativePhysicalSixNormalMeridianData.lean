/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisAxialC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualFourthTwistC1Holder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConcreteFiniteRadialRestriction
import Mathlib.Tactic

/-! The shared same-field H2 data supplies the actual signed
normal-derivative conditions for the six-normal fourth-twist
equation, with only a reduction of the physical radius. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem PhysicalAxialC1Data.mono {q v:E₂→ℝ}{r r':ℝ}{K:ℝ≥0}
    (H:PhysicalAxialC1Data q v r K)(hr:r'≤r):PhysicalAxialC1Data q v r' K:=by
  have hsub:closedBall (0:E₂) r'⊆closedBall 0 r:=closedBall_subset_closedBall hr
  exact ⟨fun z hz=>H.q_pos z (hsub hz),fun z hz=>H.v_value_gradient z (hsub hz),
    H.v_derivative_holder.mono hsub,fun z hz=>H.log_gradient z (hsub hz),H.log_derivative_holder.mono hsub,
    fun z hz=>H.ell_gradient z (hsub hz),H.ell_derivative_holder.mono hsub⟩

/-- Only genuine vanishing normal derivatives are used. The
positive-radius logarithm derivative is the derivative of the
actual positive density, not a separate extended logarithm. -/
theorem sixNormalMeridianData_of_axialC1 {q v:OrbitPlane→ℝ}{r R:ℝ}{K:ℝ≥0}
    (hR:0<R)(hr:2*R≤r)(i:Fin 2)(qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)
    (q0:∀p:OrbitPlane,microscopicEuclidean p i=0 → orbD i q p=0)
    (v0:∀p:OrbitPlane,microscopicEuclidean p i=0 → orbD i v p=0)
    (H:PhysicalAxialC1Data (q∘euclideanPlane) (v∘euclideanPlane) r K):
    SixNormalMeridianData i (q∘euclideanPlane) (v∘euclideanPlane) R K K:=by
  have hsub:closedBall (0:E₂) R⊆closedBall 0 r:=closedBall_subset_closedBall (by linarith)
  have hpos:∀z∈ball (0:E₂) (2*R),0<q (euclideanPlane z):=
    fun z hz=>H.q_pos z (closedBall_subset_closedBall hr (ball_subset_closedBall hz))
  refine ⟨qs.comp euclideanPlane.contDiff,vs.comp euclideanPlane.contDiff,hpos,
    fun z hz=>H.log_gradient z (hsub hz),fun z hz=>(H.v_value_gradient z (hsub hz)).2,
    H.log_derivative_holder.mono hsub,H.v_derivative_holder.mono hsub,?_,?_⟩
  · intro z hz hz0
    have hz':microscopicEuclidean (euclideanPlane z)=z:=by ext j;fin_cases j <;> rfl
    have hq:0<q (euclideanPlane z):=H.q_pos z (hsub hz)
    change partialDeriv i (fun y:E₂=>Real.log (q (euclideanPlane y))) z=0
    rw [←hz',packed_logDensity_partial qs i hq,q0 _ (by rw [hz'];exact hz0),zero_div]
  · intro z _hz hz0
    have hz':microscopicEuclidean (euclideanPlane z)=z:=by ext j;fin_cases j <;> rfl
    rw [plane_partial (vs.differentiable (by simp) _) i,v0 _ (by rw [hz'];exact hz0)]

theorem cornerSixNormalMeridianData_of_axialC1 (S:Space)(right north:Bool){r R:ℝ}{K:ℝ≥0}
    (hR:0<R)(hr:2*R≤r)
    (H:PhysicalAxialC1Data (cornerPhysicalDensityProfile S right north∘euclideanPlane)
      (cornerPhysicalVLog S right north∘euclideanPlane) r K):
    SixNormalMeridianData 1 (cornerPhysicalDensityProfile S right north∘euclideanPlane)
      (cornerPhysicalVLog S right north∘euclideanPlane) R K K:=by
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  obtain ⟨g,_,_,hg⟩:=doublyEven_quotientY qs (cornerPhysicalDensityProfile_even S right north)
  obtain ⟨h,_,_,hh⟩:=doublyEven_quotientY vs (cornerPhysicalVLog_even S right north)
  apply sixNormalMeridianData_of_axialC1 hR hr 1 qs vs _ _ H
  · intro p hp
    change p.2=0 at hp
    rw [hg,hp,zero_mul]
  · intro p hp
    change p.2=0 at hp
    rw [hh,hp,zero_mul]

theorem axisSixNormalMeridianData_of_axialC1 (S:Space)(north:Bool)(c:ℝ){r R:ℝ}{K:ℝ≥0}
    (hR:0<R)(hr:2*R≤r)
    (H:PhysicalAxialC1Data (axisPhysicalDensityProfile S north c∘euclideanPlane)
      (axisPhysicalVLog S north c∘euclideanPlane) r K):
    SixNormalMeridianData 0 (axisPhysicalDensityProfile S north c∘euclideanPlane)
      (axisPhysicalVLog S north c∘euclideanPlane) R K K:=by
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have vs:=axisPhysicalVLog_smooth S north c
  obtain ⟨g,_,_,hg⟩:=even_normal_derivative_quotient qs (axisPhysicalDensityProfile_even S north c)
  obtain ⟨h,_,_,hh⟩:=even_normal_derivative_quotient vs (axisPhysicalVLog_even S north c)
  apply sixNormalMeridianData_of_axialC1 hR hr 0 qs vs _ _ H
  · intro p hp
    change p.1=0 at hp
    rw [hg,hp,zero_mul]
  · intro p hp
    change p.1=0 at hp
    rw [hh,hp,zero_mul]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
