/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReferenceGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity

/-! # Actual conditional retained-centre trace comparison

The actual reflected-disc boundary comparison and the existing
Whitney chains compare either edge with the same middle logarithmic
density mean. The retained-disc conditions remain explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Inward derivative in the physical normal chart equals the positive
angular derivative in magnitude, by the exact native edge traces. -/
theorem cornerNormal_edge_derivative (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    {r0 t : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi) (ht : 0≤t) :
    let f := cornerNormalDensity S T left north upper r0
    let d := partialDeriv 0 f (microscopicEuclidean (0,t))
    0<d ∧ d=|orbD 1 (logCornerR S T left north r0) (t,cornerNormalOffset upper)| := by
  let f := cornerNormalDensity S T left north upper r0
  let R := logCornerR S T left north r0
  have fs := cornerNormalDensity_smooth S T left north upper r0
  have Rs := logCornerR_smooth S T left north r0
  have H := retainedPacked_orbD_at (p:=(0,t)) (fs.differentiable (by simp) _) 0
  rw [cornerNormal_packed_eq S T left north upper r0,
    cornerNormal_partial upper (Rs.differentiable (by simp) _) 0] at H
  have He : cornerNormalOrbit upper (0,t)=(t,cornerNormalOffset upper) := by
    rw [cornerNormalOrbit_apply,mul_zero,add_zero]
  rw [He] at H
  change 0<partialDeriv 0 f (microscopicEuclidean (0,t)) ∧
    partialDeriv 0 f (microscopicEuclidean (0,t))=|orbD 1 R (t,cornerNormalOffset upper)|
  rw [←H]
  cases upper
  · have hp := (logCorner_axis_trace S T left north hr hrx 0 ht).2.2.1
    simp [cornerNormalCoefficient,cornerNormalSlot,cornerNormalSign,cornerNormalOffset,abs_of_pos hp,R] at *
    exact hp
  · have hp := (logCorner_horizon_trace S T left north hr hry ht).2.2.1
    have hn := neg_pos.mpr hp
    simp [cornerNormalCoefficient,cornerNormalSlot,cornerNormalSign,cornerNormalOffset,abs_of_neg hp,R] at *
    exact hn

/-- The comparison of (3.5) with (3.8), at every actual retained
centre. The common reference mean is identical for both edges. -/
theorem actualCorner_retained_trace_comparison {B : ℝ} (hB : 0≤B) :
    ∃ ε₀>0, ∃ r>0, r≤1/8 ∧ ∀ (S : Space) (T : GlobalTwist S) (left north upper : Bool)
        (r0 t t_ref h : ℝ), 0<r0 → r0<S.μ*Real.pi → r0<Real.pi →
      Real.pi/2≤t → Real.pi/2≤t_ref → 0<h → 4*h<t → 4*h<Real.pi/3 →
      (∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B) →
      (∫ z in ball (microscopicEuclidean (0,t)) (4*h),
        cornerRetainedH S T left north upper r0 B z)≤ε₀ →
      h⁻¹*(∫ z in ball (microscopicEuclidean (0,t)) (4*h),
        gradientMagnitude (cornerRetainedW S T left north upper r0 B) z)≤1 →
      let d := partialDeriv 0 (cornerNormalDensity S T left north upper r0) (microscopicEuclidean (0,t))
      let m_ref := whitneyMean (logCornerLogDensityPlane S T left north r0) t_ref ((Real.pi/2)/4)
      0<d ∧ d=|orbD 1 (logCornerR S T left north r0) (t,cornerNormalOffset upper)| ∧
      |Real.log d-m_ref|≤Real.log 2048+|Real.log (h*r/2)|+
        whitneyCommonConstant (4*whitneyCutoffEnergy)*
          (1+|Real.log ((h*r/4)/(Real.pi/2))|+|t-t_ref|/(Real.pi/2)) := by
  obtain ⟨ε,hε,r,hr,hr₁,H⟩ := actualCorner_retained_log_reference hB
  refine ⟨ε,hε,r,hr,hr₁,?_⟩
  intro S T left north upper r0 t t_ref h h0 h0x h0y ht htr hh hht hθ hb hmass hgrad
  let f := cornerNormalDensity S T left north upper r0
  let d := partialDeriv 0 f (microscopicEuclidean (0,t))
  let g := logCornerLogDensityPlane S T left north r0
  let m := whitneyMean g t_ref ((Real.pi/2)/4)
  let a := h*r/4
  let m₁ := whitneySideMean g upper (Real.pi/2) t a
  obtain ⟨hd,hdeq⟩ := cornerNormal_edge_derivative S T left north upper h0 h0x h0y
    (by linarith [Real.pi_pos] : 0≤t)
  obtain ⟨_,hcmp⟩ := H S T left north upper r0 t h h0 h0x h0y hh hht hθ hb hmass hgrad
  change |diskMean (fun z=>Real.log (f z)) (microscopicEuclidean (a,t)) (h*r/256)-
    Real.log ((h*r/2)*d)|≤Real.log 2048 at hcmp
  rw [show h*r/256=a/64 by dsimp [a];ring,
    cornerNormal_reference_mean S T left north upper r0 t a,
    Real.log_mul (by positivity : h*r/2≠0) hd.ne'] at hcmp
  have hcmp' : |m₁-(Real.log (h*r/2)+Real.log d)|≤Real.log 2048 := hcmp
  have ha : 0<a := by dsimp [a]; positivity
  have haL : a≤(Real.pi/2)/4 := by
    have hhL : h≤Real.pi/2 := by linarith [Real.pi_pos]
    have Hr := mul_le_mul_of_nonneg_left (show r≤1 by linarith) hh.le
    dsimp [a]
    linarith
  have hw := logCornerWhitney_common_reference_bound S T left north upper h0 h0x h0y t t_ref a
    ht htr ha haL
  have hw' : |m₁-m|≤whitneyCommonConstant (4*whitneyCutoffEnergy)*
      (1+|Real.log (a/(Real.pi/2))|+|t-t_ref|/(Real.pi/2)) := hw
  have hleg : |Real.log d-m₁|≤Real.log 2048+|Real.log (h*r/2)| := by
    rw [show Real.log d-m₁=-(m₁-(Real.log (h*r/2)+Real.log d)) + -Real.log (h*r/2) by ring]
    calc
      _ ≤ |-(m₁-(Real.log (h*r/2)+Real.log d))|+|-Real.log (h*r/2)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg,abs_neg]; exact add_le_add hcmp' le_rfl
  refine ⟨hd,hdeq,?_⟩
  change |Real.log d-m|≤Real.log 2048+|Real.log (h*r/2)|+
    whitneyCommonConstant (4*whitneyCutoffEnergy)*
      (1+|Real.log (a/(Real.pi/2))|+|t-t_ref|/(Real.pi/2))
  calc
    _ = |(Real.log d-m₁)+(m₁-m)| := by ring_nf
    _ ≤ |Real.log d-m₁|+|m₁-m| := abs_add_le _ _
    _ ≤ _ := add_le_add hleg hw'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
