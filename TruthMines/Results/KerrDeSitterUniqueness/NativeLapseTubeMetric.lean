/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseNormalFlowMinimum
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Tactic

/-! # The actual pullback metric on a rigid lapse-normal strip

Equation (6.6), before meridional arclength reparametrization.  The
horizontal part is the raw native metric Q evaluated on the actual
coordinate derivatives of the optical family. The angular coefficient
is the physical axial radius squared. -/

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

/-- Pullback by the actual meridional coordinate map, in the physical
horizontal metric. -/
def lapseTubeMetric (S:Space)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane)
    (i j:OrbitSlot):ℝ :=
  conformalAreaPair S.μ S.a (φ z) (planeD i φ z) (planeD j φ z)

def tubeSlot (v:OrbitPlane)(i:OrbitSlot):ℝ:=if i=0 then v.1 else v.2

theorem lapseTubeMetric_eq_Q (S:Space)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane)
    (i j:OrbitSlot):
    lapseTubeMetric S φ z i j =
      ∑ a:OrbitSlot,∑ b:OrbitSlot,tubeSlot (planeD i φ z) a*
        Q S (φ z) a b*tubeSlot (planeD j φ z) b := by
  simp [lapseTubeMetric,tubeSlot,Q,CircularNative.sym2,Fin.sum_univ_two,
    conformalAreaPair,flatAreaPair_apply]
  ring

variable {S : Space} (W : GlobalTwist S)
variable {β : ℝ→OrbitPlane} {φ : OrbitPlane→OrbitPlane} {δ : ℝ}
variable (F : LapseNormalFamily S β φ δ)
include F

theorem LapseNormalFamily.tube_metric_orth {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ) :
    lapseTubeMetric S φ z 0 1=0 ∧ lapseTubeMetric S φ z 1 0=0 ∧
      lapseTubeMetric S φ z 1 1=(S.U (φ z))^2 := by
  have h:=F.unit z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have o:=F.orth z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have U:=U_pos S (F.interiorImage hz)
  have E:Real.exp (2*(S.a (φ z)-Real.log (S.U (φ z)))) =
    Real.exp (2*S.a (φ z))/(S.U (φ z))^2 := by
    rw [show 2*(S.a (φ z)-Real.log (S.U (φ z)))=2*S.a (φ z)-2*Real.log (S.U (φ z)) by ring,
      Real.exp_sub,show 2*Real.log (S.U (φ z))=(2:ℕ)*Real.log (S.U (φ z)) by norm_num,
      Real.exp_nat_mul,Real.exp_log U]
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,E] at h o
  unfold lapseTubeMetric
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]
  constructor
  · field_simp [U.ne'] at o
    linear_combination o
  constructor
  · field_simp [U.ne'] at o
    linear_combination o
  · field_simp [U.ne'] at h
    linear_combination h

theorem LapseNormalFamily.tube_metric_ss {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    0<lapseTubeMetric S φ z 0 0 ∧
      lapseFlowDensity S W φ z ^ 2=(S.V (φ z))^2*lapseTubeMetric S φ z 0 0 := by
  refine ⟨conformalAreaPair_positive S.μ_pos.ne' S.a (φ z) _
    (F.tangent_nonzero z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩),?_⟩
  have v:=V_pos S (F.interiorImage hz)
  unfold lapseFlowDensity
  rw [areaSpeed_sq S.μ (comparisonFields S W) (show 0<(comparisonFields S W).axial (φ z) from v)]
  rw [metric_pair_comparison]
  simp only [lapseTubeMetric,conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]
  change Real.exp (2*(S.a (φ z)+Real.log (S.V (φ z))))*_ = _
  rw [show 2*(S.a (φ z)+Real.log (S.V (φ z)))=2*S.a (φ z)+2*Real.log (S.V (φ z)) by ring,
    Real.exp_add,show 2*Real.log (S.V (φ z))=(2:ℕ)*Real.log (S.V (φ z)) by norm_num,
    Real.exp_nat_mul,Real.exp_log v]
  ring

omit F in
/-- A scalar with zero time derivative throughout the open strip is
constant on each normal trajectory. -/
theorem tube_const_time {f:OrbitPlane→ℝ}{δ:ℝ} (hδ:0<δ)
    (h:∀ z∈Ioo 0 1×ˢIoo (-δ) δ,HasDerivAt (fun t=>f (z.1,t)) 0 z.2)
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    f z=f (z.1,0) := by
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr hδ,hδ⟩
  let I:=Ioo (-δ) δ
  have d(t:ℝ)(ht:t∈I):HasDerivAt (fun r=>f (z.1,r)) 0 t:=
    h (z.1,t) ⟨hz.1,ht⟩
  have C:ContinuousOn (fun r=>f (z.1,r)) I:=fun t ht=>(d t ht).continuousAt.continuousWithinAt
  have M:MonotoneOn (fun r=>f (z.1,r)) I:=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) C
    · intro t ht;rw [isOpen_Ioo.interior_eq] at ht;exact (d t ht).differentiableAt.differentiableWithinAt
    · intro t ht;rw [isOpen_Ioo.interior_eq] at ht;rw [(d t ht).deriv]
  have A:AntitoneOn (fun r=>f (z.1,r)) I:=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) C
    · intro t ht;rw [isOpen_Ioo.interior_eq] at ht;exact (d t ht).differentiableAt.differentiableWithinAt
    · intro t ht;rw [isOpen_Ioo.interior_eq] at ht;rw [(d t ht).deriv]
  have e:f (z.1,z.2)=f (z.1,0):=by
    rcases le_total 0 z.2 with h|h
    · exact le_antisymm (A h0 hz.2 h) (M h0 hz.2 h)
    · exact le_antisymm (M hz.2 h0 h) (A hz.2 h0 h)
  exact e

/-- The covariant coefficients of the true physical metric pullback,
and both the axial radius and twist, are independent of normal time
except for the lapse coefficient. -/
theorem LapseNormalFamily.tube_metric_rigid
    (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
    (hm:∀ t∈Ioo (-δ) δ,
      (∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
        ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ) :
    lapseTubeMetric S φ z 0 0=lapseTubeMetric S φ (z.1,0) 0 0 ∧
      S.V (φ z)=S.V (φ (z.1,0)) ∧ W.Y (φ z)=W.Y (φ (z.1,0)) := by
  have R:=(F.minimum_rigidity W hc hm).2
  have N(q:OrbitPlane)(hq:q∈Ioo 0 1×ˢIoo (-δ) δ):=
    F.normal_invariants W hq (R q hq).2.2.2 (R q hq).2.2.1
  have v:S.V (φ z)=S.V (φ (z.1,0)):=
    tube_const_time (f:=fun q=>S.V (φ q)) F.time_pos (fun q hq=>(N q hq).1) hz
  have y:W.Y (φ z)=W.Y (φ (z.1,0)):=
    tube_const_time (f:=fun q=>W.Y (φ q)) F.time_pos (fun q hq=>(N q hq).2) hz
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have E:= (F.minimum_density_eq W hc hm hz.2).2 z.1 hz.1
  have L:=(F.tube_metric_ss W hz).2
  have L0:=(F.tube_metric_ss W (show (z.1,0)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hz.1,h0⟩)).2
  change lapseFlowDensity S W φ z=lapseFlowDensity S W φ (z.1,0) at E
  rw [E, L0,←v] at L
  exact ⟨(mul_left_cancel₀ (pow_ne_zero 2 (V_pos S (F.interiorImage hz)).ne') L).symm,v,y⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
