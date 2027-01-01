/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTubeSpatialIndependence
public import TruthMines.Results.KerrDeSitterUniqueness.XIndependentTypeD
import Mathlib.Tactic

/-! # Analytic reduction of the actual rigid tube to longitudinal independence

A common harmonic coordinate of the full twist range propagates to the
connected exterior. Reflection at the two nonpolar sides and the two
polar values then determine it uniquely. The actual split spatial
metric consequently has vanishing longitudinal derivatives. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

variable {S:Space}(T:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F

theorem LapseNormalFamily.analytic_tube_longitudinal
    (hJ:T.J≠0)
    (hβ:∀s∈Icc 0 1,ContDiffAt ℝ ∞ β s)
    (hc:∀s∈Ioo 0 1,lapseFlowMean S T φ (s,0)=0)
    (hm:∀t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S T φ (s,0))≤
      ∫s in (0:ℝ)..1,lapseFlowDensity S T φ (s,t))
    (hbx:∀s∈Icc 0 1,(β s).1∈Ioo 0 Real.pi)
    (edge0:(φ (0,0)).2=0)(edge1:(φ (1,0)).2=Real.pi)
    (hy:AnalyticOnNhd ℝ T.Y Exterior)
    (hv:AnalyticOnNhd ℝ S.V Exterior)(ha:AnalyticOnNhd ℝ S.a Exterior):
    ∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 T.Y p=0:=by
  have hn(p:OrbitPlane)(hp:p∈Exterior):¬(orbD 0 T.Y p=0∧orbD 1 T.Y p=0):=
    RadialLift.nativeOrbitTwist_noncritical S T hJ hp
  have range:=F.tube_twist_range_axes T hc hm hn edge0 edge1
  have e1:min (-4*T.J) (4*T.J)= -4*|T.J|:=by
    rcases le_total 0 T.J with h|h
    · rw [abs_of_nonneg h,min_eq_left (by linarith)]
    · rw [abs_of_nonpos h,min_eq_right (by linarith)]
      ring
  have e2:max (-4*T.J) (4*T.J)=4*|T.J|:=by
    rcases le_total 0 T.J with h|h
    · rw [abs_of_nonneg h,max_eq_right (by linarith)]
    · rw [abs_of_nonpos h,max_eq_left (by linarith)]
      ring
  have closedRange:tubeInitialTwist T φ '' Icc 0 1=Icc (-4*|T.J|) (4*|T.J|):=by
    rw [range.1,uIcc,e1,e2]
  have openRange:tubeInitialTwist T φ '' Ioo 0 1=Ioo (-4*|T.J|) (4*|T.J|):=by
    rw [range.2,e1,e2]
  obtain ⟨G,Gc,Ge,Gs,H⟩:=F.tube_global_twist_coordinate T hβ hc hm hbx hn
  rw [closedRange] at Gc
  have D(t:ℝ)(ht:t∈Ioo (-4*|T.J|) (4*|T.J|)):ContDiffAt ℝ 2 G t∧deriv G t≠0:=by
    rw [←openRange] at ht
    obtain ⟨s,hs,e⟩:=ht
    rw [←e]
    exact ⟨(Gs s hs).1.of_le (by simp),(Gs s hs).2⟩
  have tr(p:OrbitPlane)(hp:p∈Exterior):T.Y p∈Ioo (-4*|T.J|) (4*|T.J|):=
    RadialLift.nativeTwist_range_strict S T hJ
      ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩ hp.2
  have ht0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have tube(t:ℝ)(ht:t∈T.Y '' Exterior):∃p∈Exterior,T.Y p=t∧
      (∀ᶠ q in 𝓝 p,conformalLaplacian S.μ (G∘T.Y) q=0):=by
    obtain ⟨q,hq,e⟩:=ht
    have hi:=tr q hq
    rw [e,←openRange] at hi
    obtain ⟨s,hs,eq⟩:=hi
    have hz:(s,0)∈Ioo 0 1×ˢIoo (-δ) δ:=⟨hs,ht0⟩
    exact ⟨φ (s,0),F.interiorImage hz,eq,(H _ hz).2⟩
  have harm:=Comparison.analytic_native_twist_harmonic_global S.μ_pos.ne' hy hn
    (fun t ht=>by obtain ⟨q,hq,rfl⟩:=ht;exact (D _ (tr q hq)).1)
    (fun t ht=>by obtain ⟨q,hq,rfl⟩:=ht;exact (D _ (tr q hq)).2) tube
  have yd:=Comparison.nativeHarmonicTwist_x_independent S T hJ Gc
    (fun t ht=>(D t ht).1) (fun t ht=>(D t ht).2) harm
  have e:=F.analytic_spatial_independence T hJ yd hc hm hv ha
  exact fun p hp=>⟨(e p hp).1,(e p hp).2,yd p hp⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness

theorem longitudinalIndependent_of_native (S:Space)(P:ReducedConformalRouthianPackage S)
    (h:∀p∈Exterior,orbD 0 S.V p=0∧orbD 0 S.a p=0∧orbD 0 P.Y p=0):
    LongitudinalIndependent S P:=h

end TruthMines.Results.KerrDeSitterUniqueness
