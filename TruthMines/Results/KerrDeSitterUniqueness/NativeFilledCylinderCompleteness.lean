/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderTimeProjection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeScalarRiemannianDistance
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! # Conditional completeness of the actual filled cylinder

The native quadratic time estimate gives a genuine path-distance
bound. Every finite-radius distance ball is contained in an actual
compact time slab on the filled sphere. The Riemannian extended
metric constructed from the supplied matching bundle has the
original topology, so compactness proves completeness. No other
metric or model atlas is substituted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Metric Bundle
open scoped Manifold ContDiff ENNReal Topology Bundle
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian

namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local notation "IX" => filledCylinderModel
local notation "IR" => 𝓘(ℝ,ℝ)

variable [RiemannianBundle (fun z:FilledCylinder=>TangentSpace IX z)]

/-- The actual native metric distance controls elapsed time when the
bundle norm squares to the given positive tensor. -/
theorem filledCylinder_time_riemannianEDist_lower {R m:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hσ:∀q∈(univ:Set ℝ)×ˢ Ioo 0 (Real.pi/2),m≤F.sigmaField q)
    (hmatch:∀z:FilledCylinder,∀u:TangentSpace IX z,‖u‖^2=G.form z u u)
    (x y:FilledCylinder):
    ENNReal.ofReal (Real.exp m*|y.1-x.1|)≤riemannianEDist IX x y:=by
  refine riemannianEDist_lower_of_scalar_differential IX cylinderTimeProjection
    (cylinderTimeProjection_smooth.of_le (by simp)) (Real.exp_pos m) ?_ x y
  intro z u
  have h:=filledCylinder_time_lower F G hG hσ z u
  rw [←hmatch z u] at h
  have he:(Real.exp m)^2=Real.exp (2*m):=by rw [two_mul,Real.exp_add,pow_two]
  have hsq:(Real.exp m*|mvfderiv IX cylinderTimeProjection z u|)^2≤‖u‖^2:=by
    rw [mul_pow,sq_abs,he]
    exact h
  have hnon:0≤Real.exp m*|mvfderiv IX cylinderTimeProjection z u|:=by positivity
  nlinarith [sq_nonneg ‖u‖,norm_nonneg u]

omit [RiemannianBundle (fun z:FilledCylinder=>TangentSpace IX z)] in
private theorem compact_filled_time_slab (a b:ℝ):
    IsCompact (Icc a b×ˢ(univ:Set FilledS3)):=by
  let _ : CompactSpace FilledS3:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:SphereAmbient) 1)
  exact isCompact_Icc.prod isCompact_univ

/-- A finite-radius ball of the genuine native Riemannian metric is
compact, not merely bounded in a coordinate proxy. -/
theorem filledCylinder_time_metric_ball_compact
    [IsContinuousRiemannianBundle CylinderModel (fun z:FilledCylinder=>TangentSpace IX z)]
    {m:ℝ}(h:∀x y:FilledCylinder,ENNReal.ofReal (Real.exp m*|y.1-x.1|)≤riemannianEDist IX x y)
    (p:FilledCylinder)(R:ℝ)(hR:0≤R):
    letI:EMetricSpace FilledCylinder:=EMetricSpace.ofRiemannianMetric IX FilledCylinder
    IsCompact {q:FilledCylinder|edist q p≤ENNReal.ofReal R}:=by
  let d:EMetricSpace FilledCylinder:=EMetricSpace.ofRiemannianMetric IX FilledCylinder
  change IsCompact {q:FilledCylinder|riemannianEDist IX q p≤ENNReal.ofReal R}
  let K:Set FilledCylinder:=Icc (p.1-R/Real.exp m) (p.1+R/Real.exp m)×ˢ(univ:Set FilledS3)
  have hK:IsCompact K:=compact_filled_time_slab _ _
  have hcont:Continuous (fun w:FilledCylinder×FilledCylinder=>riemannianEDist IX w.1 w.2):=
    @continuous_edist FilledCylinder d.toPseudoEMetricSpace
  have hclosed:IsClosed {q:FilledCylinder|riemannianEDist IX q p≤ENNReal.ofReal R}:=
    isClosed_le (hcont.comp (continuous_id.prodMk continuous_const)) continuous_const
  apply hK.of_isClosed_subset hclosed
  intro q hq
  have hq':riemannianEDist IX q p≤ENNReal.ofReal R:=hq
  have H:Real.exp m*|p.1-q.1|≤R:=
    (ENNReal.ofReal_le_ofReal_iff hR).mp ((h q p).trans hq')
  have ht:|p.1-q.1|≤R/Real.exp m:=(le_div_iff₀ (Real.exp_pos m)).mpr (by linarith)
  exact ⟨⟨by linarith [(abs_le.mp ht).2],by linarith [(abs_le.mp ht).1]⟩,mem_univ _⟩

/-- Completeness of the genuine native length metric from the time
lower bound, with the original topology supplied by Mathlib's actual
Riemannian emetric construction. -/
theorem filledCylinder_complete_of_time_distance
    [IsContinuousRiemannianBundle CylinderModel (fun z:FilledCylinder=>TangentSpace IX z)]
    {m:ℝ}(h:∀x y:FilledCylinder,ENNReal.ofReal (Real.exp m*|y.1-x.1|)≤riemannianEDist IX x y):
    letI:EMetricSpace FilledCylinder:=EMetricSpace.ofRiemannianMetric IX FilledCylinder
    CompleteSpace FilledCylinder:=by
  let d:EMetricSpace FilledCylinder:=EMetricSpace.ofRiemannianMetric IX FilledCylinder
  change @CompleteSpace FilledCylinder d.toUniformSpace
  apply @EMetric.complete_of_cauchySeq_tendsto FilledCylinder d.toPseudoEMetricSpace
  intro u hu
  let _ : PseudoEMetricSpace FilledCylinder:=d.toPseudoEMetricSpace
  let _ : UniformSpace FilledCylinder:=d.toUniformSpace
  obtain ⟨N,hN⟩:=EMetric.cauchySeq_iff'.mp hu 1 zero_lt_one
  have hK:=filledCylinder_time_metric_ball_compact h (u N) 1 zero_le_one
  change IsCompact {q:FilledCylinder|riemannianEDist IX q (u N)≤ENNReal.ofReal 1} at hK
  have hmem:∀ᶠ n in atTop,u n∈{q:FilledCylinder|riemannianEDist IX q (u N)≤ENNReal.ofReal 1}:=by
    filter_upwards [eventually_ge_atTop N] with n hn
    have H:=hN n hn
    change riemannianEDist IX (u n) (u N)<1 at H
    simpa only [ENNReal.ofReal_one] using H.le
  obtain ⟨z,_,hz⟩:=hK.isSeqCompact.exists_tendsto_of_frequently_mem hmem.frequently hu
  exact ⟨z,hz⟩

/-- Direct native conditional completeness for the actual filled
tensor and its explicitly matching continuous Riemannian bundle. -/
theorem filledCylinder_conditional_complete
    [IsContinuousRiemannianBundle CylinderModel (fun z:FilledCylinder=>TangentSpace IX z)]
    {R m:ℝ}(F:FilledStaticProfiles R)(G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hσ:∀q∈(univ:Set ℝ)×ˢ Ioo 0 (Real.pi/2),m≤F.sigmaField q)
    (hmatch:∀z:FilledCylinder,∀u:TangentSpace IX z,‖u‖^2=G.form z u u):
    letI:EMetricSpace FilledCylinder:=EMetricSpace.ofRiemannianMetric IX FilledCylinder
    CompleteSpace FilledCylinder:=
  filledCylinder_complete_of_time_distance (filledCylinder_time_riemannianEDist_lower F G hG hσ hmatch)

/-- The genuine unbounded time coordinate forces arbitrarily large
Riemannian extended distances. -/
theorem filledCylinder_time_distance_unbounded {m:ℝ}
    (h:∀x y:FilledCylinder,ENNReal.ofReal (Real.exp m*|y.1-x.1|)≤riemannianEDist IX x y)
    (L:ℝ)(hL:0≤L):
    ∃x y:FilledCylinder,ENNReal.ofReal L<riemannianEDist IX x y:=by
  let s:FilledS3:=polarCapMap false (0,1)
  let x:FilledCylinder:=(0,s)
  let y:FilledCylinder:=((L+1)/Real.exp m,s)
  have htime:0≤(L+1)/Real.exp m:=by positivity
  have H:Real.exp m*|y.1-x.1|=L+1:=by
    change Real.exp m*|(L+1)/Real.exp m-0|=_
    rw [sub_zero,abs_of_nonneg htime]
    field_simp [(Real.exp_pos m).ne']
  refine ⟨x,y,?_⟩
  have hxy:=h x y
  rw [H] at hxy
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity:0<L+1)).mpr (by linarith)).trans_le hxy

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
end
