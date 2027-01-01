/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedPotentialDefect
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Tactic

/-! # Actual normalized gradient integrals and their limiting bound

The smooth native defect and a measurable interior patch suffice
for the energy's measurability. Integrability follows from the
source mass bound itself. This closes the explicit L²-smallness
step of the contradiction normalization only, without asserting
the mass bound, compactness, or the full window estimate. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeAxisPotentialDefect_smoothAt (S:Space)(T:GlobalTwist S)(north:Bool)(B:ℝ)
    {z:OrbitPlane}(hz:z∈Exterior):ContDiffAt ℝ ∞ (nativeAxisPotentialDefect S T north B) z:=by
  rw [nativeAxisPotentialDefect_eq]
  have ha:ContDiffAt ℝ ∞ (nativeAxisLogLapse S) z:=(U_smooth S).contDiffAt.log (U_pos S hz).ne'
  have hb:=native_b_data S T north hz
  exact ha.sub (((contDiffAt_const.add (hb.pow 2)).log (by positivity)).add (contDiffAt_const.mul (hb.pow 2)))

theorem nativeHorizonPotentialDefect_smoothAt (S:Space)(T:GlobalTwist S)
    {z:OrbitPlane}(hz:z∈Exterior):ContDiffAt ℝ ∞ (nativeHorizonPotentialDefect S T) z:=by
  rw [nativeHorizonPotentialDefect_eq]
  exact (nativeRegularFields S T).logAxial_smoothOn.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds hz)

theorem logCornerAxisDefect_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0 B:ℝ){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    ContDiffAt ℝ ∞ (logCornerAxisDefect S T left north r0 B) z:=by
  rw [logCornerAxisDefect_eq]
  exact ((nativeAxisPotentialDefect_smoothAt S T north B hz).comp z
    (logCornerMap_smooth S.μ left north r0).contDiffAt).sub contDiffAt_const

theorem logCornerHorizonDefect_smoothAt (S:Space)(T:GlobalTwist S)(left north:Bool)
    (r0:ℝ){z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    ContDiffAt ℝ ∞ (logCornerHorizonDefect S T left north r0) z:=by
  rw [logCornerHorizonDefect_eq]
  exact (nativeHorizonPotentialDefect_smoothAt S T hz).comp z
    (logCornerMap_smooth S.μ left north r0).contDiffAt

theorem conformalGradientEnergy_nonneg (μ:ℝ)(f:OrbitPlane→ℝ)(z:OrbitPlane):
    0≤conformalDot μ f f z:=by
  rw [dot_eq_dsum]
  exact Finset.sum_nonneg fun i _=>mul_self_nonneg _

theorem conformalGradientEnergy_continuousOn (μ:ℝ)(f:OrbitPlane→ℝ)(U:Set OrbitPlane)
    (hf:∀ z∈U,ContDiffAt ℝ ∞ f z):
    ContinuousOn (fun z=>conformalDot μ f f z) U:=by
  have he:(fun z=>conformalDot μ f f z)=fun z=>∑i:Fin 2,(d μ i f z)^2:=by
    funext z
    rw [dot_eq_dsum]
    simp only [pow_two]
  rw [he]
  refine continuousOn_finsetSum _ fun i _=>?_
  have h:ContinuousOn (d μ i f) U:=fun z hz=>(d_smoothAt μ i (hf z hz)).continuousAt.continuousWithinAt
  exact h.pow 2

theorem conformalGradientEnergy_integrable_of_source (μ:ℝ)(f H:OrbitPlane→ℝ)(U:Set OrbitPlane)
    (hU:MeasurableSet U){C:ℝ}
    (hf:∀ z∈U,ContDiffAt ℝ ∞ f z)(hH:IntegrableOn H U)
    (hPoint:∀ z∈U,conformalDot μ f f z≤C*H z):
    IntegrableOn (fun z=>conformalDot μ f f z) U:=by
  have hC:=conformalGradientEnergy_continuousOn μ f U hf
  apply (hH.const_mul C).mono' (hC.aestronglyMeasurable hU)
  filter_upwards [ae_restrict_mem hU] with z hz
  simpa only [Real.norm_of_nonneg (conformalGradientEnergy_nonneg μ f z)] using hPoint z hz

theorem normalizedPotentialDefect_integral_of_source (μ:ℝ)(f H:OrbitPlane→ℝ)(U:Set OrbitPlane)
    (hU:MeasurableSet U){C M:ℝ}(hC:0≤C)(hM:0<M)
    (hf:∀ z∈U,ContDiffAt ℝ ∞ f z)(hH:IntegrableOn H U)
    (hPoint:∀ z∈U,conformalDot μ f f z≤C*H z)
    (hMass:(∫ z in U,H z)≤M):
    IntegrableOn (fun z=>conformalDot μ (fun w=>f w/M) (fun w=>f w/M) z) U ∧
      (∫ z in U,conformalDot μ (fun w=>f w/M) (fun w=>f w/M) z)≤C/M:=
  normalizedPotentialDefect_integral μ f H U hU hC hM
    (conformalGradientEnergy_integrable_of_source μ f H U hU hf hH hPoint) hH hPoint hMass

/-- Fixed-size physical axis chart, with no artificial energy integrability assumption. -/
theorem nativeAxis_normalized_integral_of_source (S:Space)(T:GlobalTwist S)(north:Bool)
    {B M:ℝ}(hB:0≤B)(hM:0<M)(U:Set OrbitPlane)(hU:MeasurableSet U)
    (hz:U⊆Exterior)(hb:∀ z∈U,|nativeAxisNormalizedTwist S T north z|≤B)
    (hH:IntegrableOn (fun z=>-conformalLaplacian S.μ (nativeAxisSquarePotential S T north (axisSquareEta B)) z) U)
    (hMass:(∫ z in U,-conformalLaplacian S.μ (nativeAxisSquarePotential S T north (axisSquareEta B)) z)≤M):
    let f:=nativeAxisPotentialDefect S T north B
    IntegrableOn (fun z=>conformalDot S.μ (fun w=>f w/M) (fun w=>f w/M) z) U ∧
     (∫ z in U,conformalDot S.μ (fun w=>f w/M) (fun w=>f w/M) z)≤axisDefectConstant B/M:=
  normalizedPotentialDefect_integral_of_source S.μ _ _ U hU (axisDefectConstant_nonneg B) hM
    (fun _z h=>nativeAxisPotentialDefect_smoothAt S T north B (hz h)) hH
    (fun z h=>nativeAxisPotentialDefect_bound S T north hB (hz h) (hb z h)) hMass

theorem nativeHorizon_normalized_integral_of_source (S:Space)(T:GlobalTwist S)(north:Bool)
    {M:ℝ}(hM:0<M)(U:Set OrbitPlane)(hU:MeasurableSet U)(hz:U⊆Exterior)
    (hG:IntegrableOn (fun z=>-conformalLaplacian S.μ (actualTargetBackground S T).q z) U)
    (hMass:(∫ z in U,-conformalLaplacian S.μ (actualTargetBackground S T).q z)≤M):
    let f:=nativeHorizonPotentialDefect S T
    IntegrableOn (fun z=>conformalDot S.μ (fun w=>f w/M) (fun w=>f w/M) z) U ∧
      (∫ z in U,conformalDot S.μ (fun w=>f w/M) (fun w=>f w/M) z)≤1/M:=
  normalizedPotentialDefect_integral_of_source S.μ _ _ U hU (by norm_num) hM
    (fun z h=>nativeHorizonPotentialDefect_smoothAt S T (hz h)) hG
    (fun z h=>by simpa only [one_mul] using nativeHorizonPotentialDefect_bound S T north (hz h)) hMass

theorem logCorner_axis_normalized_integral_of_source (S:Space)(T:GlobalTwist S)(left north:Bool)
    {B r0 M:ℝ}(hB:0≤B)(hr:0<r0)(hM:0<M)(U:Set OrbitPlane)(hU:MeasurableSet U)
    (hz:∀ z∈U,logCornerMap S.μ left north r0 z∈Exterior)
    (hb:∀ z∈U,|logCornerB S T left north r0 z|≤B)
    (hH:IntegrableOn (fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z) U)
    (hMass:(∫ z in U,-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z)≤M):
    let f:=logCornerAxisDefect S T left north r0 B
    IntegrableOn (fun z=>conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z) U ∧
      (∫ z in U,conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z)≤axisDefectConstant B/M:=
  normalizedPotentialDefect_integral_of_source 1 _ _ U hU (axisDefectConstant_nonneg B) hM
    (fun z h=>logCornerAxisDefect_smoothAt S T left north r0 B (hz z h)) hH
    (fun z h=>logCorner_gradient_defect_bound S T left north hB hr (hz z h) (hb z h)) hMass

theorem logCorner_horizon_normalized_integral_of_source (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 M:ℝ}(hr:0<r0)(hM:0<M)(U:Set OrbitPlane)(hU:MeasurableSet U)
    (hz:∀ z∈U,logCornerMap S.μ left north r0 z∈Exterior)
    (hG:IntegrableOn (fun z=>-conformalLaplacian 1 (logCornerw S T left north r0) z) U)
    (hMass:(∫ z in U,-conformalLaplacian 1 (logCornerw S T left north r0) z)≤M):
    let f:=logCornerHorizonDefect S T left north r0
    IntegrableOn (fun z=>conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z) U ∧
      (∫ z in U,conformalDot 1 (fun w=>f w/M) (fun w=>f w/M) z)≤1/M:=
  normalizedPotentialDefect_integral_of_source 1 _ _ U hU (by norm_num) hM
    (fun z h=>logCornerHorizonDefect_smoothAt S T left north r0 (hz z h)) hG
    (fun z h=>by simpa only [one_mul] using logCorner_horizon_gradient_defect_bound S T left north hr (hz z h)) hMass

/-- The actual square-integral convergence for any sequence of
eligible coordinate patches and fields, once the supplied
normalizing masses diverge. -/
theorem normalizedPotentialDefect_integral_tendsto_zero
    (μ M:ℕ→ℝ)(f H:ℕ→OrbitPlane→ℝ)(U:ℕ→Set OrbitPlane){C:ℝ}
    (hC:0≤C)(hM:∀ n,0<M n)(hLim:Tendsto M atTop atTop)
    (hU:∀ n,MeasurableSet (U n))(hf:∀ n z,z∈U n→ContDiffAt ℝ ∞ (f n) z)
    (hH:∀ n,IntegrableOn (H n) (U n))
    (hPoint:∀ n z,z∈U n→conformalDot (μ n) (f n) (f n) z≤C*H n z)
    (hMass:∀ n,(∫ z in U n,H n z)≤M n):
    Tendsto (fun n=>∫ z in U n,conformalDot (μ n) (fun w=>f n w/M n) (fun w=>f n w/M n) z)
      atTop (𝓝 0):=by
  have hUp(n:ℕ): (∫ z in U n,conformalDot (μ n) (fun w=>f n w/M n) (fun w=>f n w/M n) z)≤C/M n:=
    (normalizedPotentialDefect_integral_of_source (μ n) (f n) (H n) (U n) (hU n) hC (hM n)
      (hf n) (hH n) (hPoint n) (hMass n)).2
  have hLo(n:ℕ):0≤∫ z in U n,conformalDot (μ n) (fun w=>f n w/M n) (fun w=>f n w/M n) z:=
    integral_nonneg fun z=>conformalGradientEnergy_nonneg _ _ _
  have hT:Tendsto (fun n=>C/M n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hLim).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall hLo) (Eventually.of_forall hUp)


/-- The exact corner-cylinder axis normalization along diverging actual source masses. -/
theorem logCorner_axis_normalized_tendsto_zero
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:ℕ→Bool)
    (r0 M:ℕ→ℝ)(U:ℕ→Set OrbitPlane){B:ℝ}(hB:0≤B)
    (hr:∀ n,0<r0 n)(hM:∀ n,0<M n)(hLim:Tendsto M atTop atTop)
    (hU:∀ n,MeasurableSet (U n))
    (hz:∀ n z,z∈U n→logCornerMap (S n).μ (left n) (north n) (r0 n) z∈Exterior)
    (hb:∀ n z,z∈U n→|logCornerB (S n) (T n) (left n) (north n) (r0 n) z|≤B)
    (hH:∀ n,IntegrableOn (fun z=>-conformalLaplacian 1
        (logCornerW (S n) (T n) (left n) (north n) (r0 n) (axisSquareEta B)) z) (U n))
    (hMass:∀ n,(∫ z in U n,-conformalLaplacian 1
        (logCornerW (S n) (T n) (left n) (north n) (r0 n) (axisSquareEta B)) z)≤M n):
    let f:=fun n=>logCornerAxisDefect (S n) (T n) (left n) (north n) (r0 n) B
    Tendsto (fun n=>∫ z in U n,conformalDot 1 (fun w=>f n w/M n) (fun w=>f n w/M n) z)
      atTop (𝓝 0):=
  normalizedPotentialDefect_integral_tendsto_zero (fun _=>1) M
    (fun n=>logCornerAxisDefect (S n) (T n) (left n) (north n) (r0 n) B)
    (fun n z=>-conformalLaplacian 1 (logCornerW (S n) (T n) (left n) (north n) (r0 n) (axisSquareEta B)) z)
    U (axisDefectConstant_nonneg B) hM hLim hU
    (fun n z hz' =>logCornerAxisDefect_smoothAt (S n) (T n) (left n) (north n) (r0 n) B (hz n z hz'))
    hH (fun n z hz'=>logCorner_gradient_defect_bound (S n) (T n) (left n) (north n) hB (hr n)
      (hz n z hz') (hb n z hz')) hMass

/-- The corresponding horizon normalization on the actual corner cylinder. -/
theorem logCorner_horizon_normalized_tendsto_zero
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:ℕ→Bool)
    (r0 M:ℕ→ℝ)(U:ℕ→Set OrbitPlane)
    (hr:∀ n,0<r0 n)(hM:∀ n,0<M n)(hLim:Tendsto M atTop atTop)
    (hU:∀ n,MeasurableSet (U n))
    (hz:∀ n z,z∈U n→logCornerMap (S n).μ (left n) (north n) (r0 n) z∈Exterior)
    (hG:∀ n,IntegrableOn (fun z=>-conformalLaplacian 1
        (logCornerw (S n) (T n) (left n) (north n) (r0 n)) z) (U n))
    (hMass:∀ n,(∫ z in U n,-conformalLaplacian 1
        (logCornerw (S n) (T n) (left n) (north n) (r0 n)) z)≤M n):
    let f:=fun n=>logCornerHorizonDefect (S n) (T n) (left n) (north n) (r0 n)
    Tendsto (fun n=>∫ z in U n,conformalDot 1 (fun w=>f n w/M n) (fun w=>f n w/M n) z)
      atTop (𝓝 0):=
  normalizedPotentialDefect_integral_tendsto_zero (fun _=>1) M
    (fun n=>logCornerHorizonDefect (S n) (T n) (left n) (north n) (r0 n))
    (fun n z=>-conformalLaplacian 1 (logCornerw (S n) (T n) (left n) (north n) (r0 n)) z)
    U (by norm_num:0≤(1:ℝ)) hM hLim hU
    (fun n z hz'=>logCornerHorizonDefect_smoothAt (S n) (T n) (left n) (north n) (r0 n) (hz n z hz'))
    hG (fun n z hz'=>by simpa only [one_mul] using
      logCorner_horizon_gradient_defect_bound (S n) (T n) (left n) (north n) (hr n) (hz n z hz')) hMass

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
