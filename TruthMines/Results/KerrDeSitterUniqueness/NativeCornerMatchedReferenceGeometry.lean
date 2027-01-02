/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerMeanMatching
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # The exact common compact reference disk

The Whitney reference of the actual good-edge estimates has height
pi/8 and radius pi/512. Its closed disk is used for the compact
reference mean and is contained in both the axis patch and the
widened horizon patch. Open and closed disks give exactly the
same ordinary mean, because their difference is a Haar-null sphere.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerReferenceDisk (t:ℝ):Set OrbitPlane:=
  microscopicMeasureEquiv ⁻¹' closedBall (microscopicEuclidean (t,Real.pi/8)) (Real.pi/512)

theorem nativeCornerReferenceDisk_compact (t:ℝ):IsCompact (nativeCornerReferenceDisk t):=by
  have H:nativeCornerReferenceDisk t=euclideanPlane '' closedBall (microscopicEuclidean (t,Real.pi/8)) (Real.pi/512):=by
    ext p
    change microscopicMeasureEquiv p∈closedBall (microscopicEuclidean (t,Real.pi/8)) (Real.pi/512)↔p∈euclideanPlane '' closedBall (microscopicEuclidean (t,Real.pi/8)) (Real.pi/512)
    constructor
    · intro hp
      exact ⟨microscopicMeasureEquiv p,hp,by rw [←microscopicMeasureEquiv_symm_apply];simp⟩
    · rintro ⟨z,hz,rfl⟩
      rw [←microscopicMeasureEquiv_symm_apply]
      simpa using hz
  rw [H]
  exact (isCompact_closedBall _ _).image euclideanPlane.continuous

theorem nativeCornerReferenceDisk_volume (t:ℝ):
    volume.real (nativeCornerReferenceDisk t)=Real.pi*(Real.pi/512)^2:=by
  have hpre:volume (nativeCornerReferenceDisk t)=
      (volume:Measure E₂) (closedBall (microscopicEuclidean (t,Real.pi/8)) (Real.pi/512)):=
    microscopicMeasureEquiv_preserving.measure_preimage measurableSet_closedBall.nullMeasurableSet
  change (volume (nativeCornerReferenceDisk t)).toReal=_
  rw [hpre]
  change (volume:Measure E₂).real (closedBall _ _)=_
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
  exact plane_ball_real_volume _ (by positivity)

theorem nativeCornerReferenceDisk_subset (t:ℝ):
    nativeCornerReferenceDisk t⊆Icc (t-1) (t+1)×ˢ Icc (Real.pi/10) (Real.pi/3):=by
  intro p hp
  let c:=microscopicEuclidean (t,Real.pi/8)
  let z:=microscopicEuclidean p
  have h:‖z-c‖≤Real.pi/512:=by
    change microscopicMeasureEquiv p∈closedBall c (Real.pi/512) at hp
    simpa only [microscopicMeasureEquiv_apply,mem_closedBall,dist_eq_norm] using hp
  have h0:|p.1-t|≤Real.pi/512:=by
    have H:=(microscopic_coordinate_abs_le (z-c) 0).trans h
    exact H
  have h1:|p.2-Real.pi/8|≤Real.pi/512:=by
    have H:=(microscopic_coordinate_abs_le (z-c) 1).trans h
    exact H
  obtain ⟨h0L,h0R⟩:=abs_le.mp h0
  obtain ⟨h1L,h1R⟩:=abs_le.mp h1
  exact ⟨⟨by linarith [Real.pi_lt_four],by linarith [Real.pi_lt_four]⟩,
    by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem nativeCornerReferenceDisk_interior (S:Space)(left north:Bool){r0 t:ℝ}
    (hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)(ht:1≤t) {z:OrbitPlane}
    (hz:z∈nativeCornerReferenceDisk t):
    logCornerMap S.μ left north r0 z∈Exterior:=by
  have H:=nativeCornerReferenceDisk_subset t hz
  exact logCornerMap_interior S.μ_pos hr
    (by nlinarith [mul_pos S.μ_pos Real.pi_pos]) (by linarith [Real.pi_pos]) left north
    (by linarith [H.1.1]) ⟨by linarith [H.2.1,Real.pi_pos],by linarith [H.2.2,Real.pi_pos]⟩

theorem nativeCornerRetainedReference_eq_referenceMean
    (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ):
    nativeCornerRetainedReference S T left north r0 t=
      NativeStrip.referenceMean (nativeCornerReferenceDisk t)
        (fun z=>Real.log (logCornerR S T left north r0 z)):=by
  let c:=microscopicEuclidean (t,Real.pi/8)
  let R:=Real.pi/512
  let f:=logCornerLogDensityPlane S T left north r0
  have hr:0<R:=by dsimp [R];positivity
  have hae:closedBall c R=ᵐ[volume] ball c R:=by
    rw [ae_eq_set]
    refine ⟨?_,?_⟩
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere_of_ne_zero volume c hr.ne'
    · rw [sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]
  have he: (∫z in nativeCornerReferenceDisk t,Real.log (logCornerR S T left north r0 z))=
      ∫z in closedBall c R,f z:=by
    have H:=microscopicMeasureEquiv_preserving.setIntegral_preimage_emb
      microscopicMeasureEquiv.measurableEmbedding f (closedBall c R)
    have E(p:OrbitPlane):f (microscopicMeasureEquiv p)=Real.log (logCornerR S T left north r0 p):=by
      unfold f logCornerLogDensityPlane
      rw [microscopicMeasureEquiv_apply,microscopicEuclidean_plane]
    simpa only [nativeCornerReferenceDisk,c,R,E] using H
  unfold nativeCornerRetainedReference whitneyMean diskMean NativeStrip.referenceMean
  have h1:((Real.pi/2)/4)=Real.pi/8:=by ring
  have h2:(Real.pi/8)/64=R:=by dsimp [R];ring
  rw [h1,h2,he,nativeCornerReferenceDisk_volume,plane_ball_real_volume _ hr.le]
  exact congrArg (fun x:ℝ=>x/(Real.pi*R^2)) (setIntegral_congr_set hae).symm

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
