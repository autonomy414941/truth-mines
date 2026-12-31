/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeGlobalCoordinate
import Mathlib.Tactic

/-! # The actual conformal product coordinates of equation (6.6)

The independent normal-time primitive has derivative α(τ)>0.
Together with the true meridional primitive η, this explicitly
realizes the diagonal pullback of the spatial orbit metric as
β(s)²(dη²+dτ̂²), with the actual axial and twist functions constant
on each normal line. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def tubeTimeFactor (S:Space)(φ:OrbitPlane→OrbitPlane)(t:ℝ):ℝ:=
  tubeLapse S φ ((1/2:ℝ),t)/tubeLapse S φ ((1/2:ℝ),0)

def tubeTimeCoordinate (S:Space)(φ:OrbitPlane→OrbitPlane)(t:ℝ):ℝ:=
  ∫r in (0:ℝ)..t,tubeTimeFactor S φ r

variable {S:Space}(W:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F

theorem LapseNormalFamily.tube_time_factor_pos {t:ℝ}(ht:t∈Ioo (-δ) δ):
    0<tubeTimeFactor S φ t:=by
  have h:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  exact div_pos (F.tube_lapse_pos (show ((1/2:ℝ),t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨h,ht⟩))
    (F.tube_lapse_pos (show ((1/2:ℝ),0)∈Ioo 0 1×ˢIoo (-δ) δ from
      ⟨h,neg_lt_zero.mpr F.time_pos,F.time_pos⟩))

theorem LapseNormalFamily.tube_time_derivative {t:ℝ}(ht:t∈Ioo (-δ) δ):
    HasDerivAt (tubeTimeCoordinate S φ) (tubeTimeFactor S φ t) t:=by
  have h:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have C:ContinuousOn (tubeTimeFactor S φ) (Ioo (-δ) δ):=by
    intro r hr
    have R:ContinuousAt (fun a=>tubeLapse S φ ((1/2:ℝ),a)) r:=
      (F.tube_lapse_regular (show ((1/2:ℝ),r)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨h,hr⟩)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    exact (R.div_const _).continuousWithinAt
  have sub:uIcc (0:ℝ) t⊆Ioo (-δ) δ:=by
    rcases le_total 0 t with H|H
    · rw [uIcc_of_le H];exact fun r hr=>⟨h0.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
    · rw [uIcc_of_ge H];exact fun r hr=>⟨ht.1.trans_le hr.1,hr.2.trans_lt h0.2⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((C.mono sub).intervalIntegrable) (C.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (C.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- Both actual new coordinate derivatives are positive and the
native metric pullback is exactly the common conformal factor
times their squared derivatives. -/
theorem LapseNormalFamily.tube_conformal_product
    (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
    (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
      ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    0<deriv (tubeEta S φ) z.1 ∧ 0<deriv (tubeTimeCoordinate S φ) z.2 ∧
      lapseTubeMetric S φ z 0 0=(tubeInitialLapse S φ z.1)^2*(deriv (tubeEta S φ) z.1)^2 ∧
      lapseTubeMetric S φ z 1 1=(tubeInitialLapse S φ z.1)^2*(deriv (tubeTimeCoordinate S φ) z.2)^2 ∧
      lapseTubeMetric S φ z 0 1=0 ∧ lapseTubeMetric S φ z 1 0=0 := by
  have M:=F.tube_metric_orth hz
  have B:=F.tube_metric_rigid W hc hm hz
  have E:=F.tube_lapse_factorization W hc hm hz
  have b:=F.tube_initial_lapse_pos hz.1
  have g:=F.tube_initial_metric_pos hz.1
  rw [(F.tube_eta_derivative hz.1).deriv,(F.tube_time_derivative hz.2).deriv]
  refine ⟨div_pos (Real.sqrt_pos.mpr g) b,F.tube_time_factor_pos hz.2,?_,?_,M.1,M.2.1⟩
  · rw [B.1]
    change tubeInitialMetric S φ z.1=(tubeInitialLapse S φ z.1)^2*
      (Real.sqrt (tubeInitialMetric S φ z.1)/tubeInitialLapse S φ z.1)^2
    rw [div_pow,Real.sq_sqrt g.le,mul_div_cancel₀]
    exact pow_ne_zero _ b.ne'
  · rw [M.2.2]
    change (tubeLapse S φ z)^2=(tubeInitialLapse S φ z.1)^2*(tubeTimeFactor S φ z.2)^2
    rw [E]
    simp only [tubeInitialLapse,tubeTimeFactor,mul_pow]

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
