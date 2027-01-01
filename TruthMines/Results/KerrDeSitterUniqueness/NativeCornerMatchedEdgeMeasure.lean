/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedSpinCornerMatchedMoments
import Mathlib.Tactic

/-! # Actual reflected edge disks from the anchored rectangles

Use ordinary Lebesgue measure under the time translation, angular
reflection, and Euclidean/product identification. Restriction to the
small edge-centered disk does not change the chart density or scale.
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

def cornerMatchedEdgeEquiv (upper:Bool)(t:ℝ):E₂≃ᵐOrbitPlane:=
  (horizonAffineEquiv 0 (cornerNormalOffset upper) false).trans (cornerShiftEquiv t)

theorem cornerMatchedEdgeEquiv_apply (upper:Bool)(t:ℝ)(z:E₂):
    cornerMatchedEdgeEquiv upper t z=(t+z 0,cornerNormalOffset upper+z 1):=by
  change cornerShiftEquiv t (horizonAffine 0 (cornerNormalOffset upper) false z)=_
  rw [cornerShiftEquiv_apply]
  have h:=horizonAffine_coords 0 (cornerNormalOffset upper) false z
  simp only [Bool.false_eq_true,ite_false,zero_add] at h
  exact Prod.ext (congrArg (t+·) h.1) h.2

theorem cornerMatchedEdgeEquiv_preserving (upper:Bool)(t:ℝ):
    MeasurePreserving (cornerMatchedEdgeEquiv upper t) volume volume:=
  (cornerShiftEquiv_preserving t).comp (horizonAffine_preserving 0 (cornerNormalOffset upper) false)

def cornerMatchedEdgePull (upper:Bool)(t:ℝ)(f:OrbitPlane→ℝ):E₂→ℝ:=
  f∘cornerMatchedEdgeEquiv upper t

theorem cornerMatchedEdgePull_eq (upper:Bool)(t:ℝ)(f:OrbitPlane→ℝ):
    cornerMatchedEdgePull upper t f=cornerNormalizedPull 1 t f∘horizonAffine 0 (cornerNormalOffset upper) false:=by
  funext z
  simp [cornerMatchedEdgePull,cornerMatchedEdgeEquiv,cornerNormalizedPull]
  rfl

/-- A nonnegative even density on either actual anchor rectangle has
at most twice its one-sided integral on a small full edge disk. -/
theorem cornerMatchedEdge_disk_moment (upper:Bool)(t:ℝ)(f:OrbitPlane→ℝ){R N:ℝ}
    (hR:0<R)(hsmall:R≤Real.pi/16)
    (he:∀p∈Icc (t-1) (t+1)×ˢ Icc (cornerAnchorLower upper)
      (cornerAnchorLower upper+cornerAnchorWidth upper), f (cornerThetaReflect (cornerNormalOffset upper) p)=f p)
    (hn:∀p,0≤f p)
    (hi:IntegrableOn (cornerNormalizedPull 1 t f) (cornerPackedRect (-1) 1 (cornerAnchorLower upper)
      (cornerAnchorLower upper+cornerAnchorWidth upper)))
    (hm:(∫z in cornerPackedRect (-1) 1 (cornerAnchorLower upper)
      (cornerAnchorLower upper+cornerAnchorWidth upper),cornerNormalizedPull 1 t f z)≤N):
    IntegrableOn (cornerMatchedEdgePull upper t f) (ball 0 R) ∧
      (∫z in ball 0 R,cornerMatchedEdgePull upper t f z)≤2*N:=by
  let l:=cornerAnchorLower upper
  let u:=l+cornerAnchorWidth upper
  let e:=cornerNormalOffset upper
  let I:=Icc (t-1) (t+1)×ˢ Icc l u
  let J:=Icc (t-1) (t+1)×ˢ Icc (e-cornerAnchorWidth upper) (e+cornerAnchorWidth upper)
  have hpre:cornerShiftEquiv t ⁻¹' I=cornerPackedRect (-1) 1 l u:=by
    simpa only [I,sub_eq_add_neg] using cornerShift_preimage_packedRect t (-1) 1 l u
  have eq:cornerNormalizedPull 1 t f=f∘cornerShiftEquiv t:=by
    funext z
    change f (cornerShiftEquiv t z)/1=f (cornerShiftEquiv t z)
    simp
  have hiI:IntegrableOn f I:=by
    apply (cornerShift_integrableOn t f I).mp
    rw [hpre]
    simpa only [eq,l,u] using hi
  have hmassI:(∫z in I,f z)≤N:=by
    rw [←cornerShift_integral t f I,hpre]
    simpa only [eq,l,u,Function.comp_apply] using hm
  have hj:IntegrableOn f J ∧ (∫z in J,f z)=2*(∫z in I,f z):=by
    cases upper
    · have E:=cornerThetaReflect_symmetric_integral_right f
        (e:=0) (u:=Real.pi/3) (a:=t-1) (b:=t+1) (by positivity)
        (show IntegrableOn f (Icc (t-1) (t+1)×ˢ Icc 0 (Real.pi/3)) by
          simpa [I,l,u,cornerAnchorLower,cornerAnchorWidth] using hiI)
        (fun z hz=>he z (by simpa [cornerAnchorLower,cornerAnchorWidth] using hz))
      simpa [J,I,l,u,e,cornerNormalOffset,cornerAnchorLower,cornerAnchorWidth] using E
    · have hu:u=Real.pi/2:=by simp [u,l,cornerAnchorLower,cornerAnchorWidth]
      have hi':IntegrableOn f (Icc (t-1) (t+1)×ˢ Icc (Real.pi/10) (Real.pi/2)):=by
        simpa [I,hu,l,cornerAnchorLower] using hiI
      have E:=cornerThetaReflect_symmetric_integral_left f
        (e:=Real.pi/2) (l:=Real.pi/10) (a:=t-1) (b:=t+1)
        (by linarith [Real.pi_pos]) hi' (fun z hz=>he z (by simpa [cornerAnchorLower,cornerAnchorWidth] using hz))
      have eL:Real.pi/2-(Real.pi/2-Real.pi/10)=Real.pi/10:=by ring
      have eU:Real.pi/2+(Real.pi/2-Real.pi/10)=2*(Real.pi/2)-Real.pi/10:=by ring
      simpa [J,I,hu,l,e,cornerAnchorLower,cornerAnchorWidth,cornerNormalOffset,eL,eU] using E
  let A:=cornerMatchedEdgeEquiv upper t
  have hsub:ball (0:E₂) R⊆A⁻¹' J:=by
    intro z hz
    have hnorm:‖z‖<R:=by simpa [mem_ball,dist_zero_right] using hz
    have h0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hnorm)
    have h1:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hnorm)
    change A z∈J
    rw [show A z=(t+z 0,e+z 1) from cornerMatchedEdgeEquiv_apply upper t z]
    have hwidth:R≤cornerAnchorWidth upper:=by
      cases upper <;> simp [cornerAnchorWidth] <;> linarith [Real.pi_pos]
    exact ⟨⟨by linarith [Real.pi_lt_four],by linarith [Real.pi_lt_four]⟩,
      ⟨by linarith,by linarith⟩⟩
  have hp:=cornerMatchedEdgeEquiv_preserving upper t
  have hi' : IntegrableOn (f∘A) (A⁻¹' J):=
    (hp.integrableOn_comp_preimage A.measurableEmbedding).mpr hj.1
  have hE:(∫z in A⁻¹' J,f (A z))=∫p in J,f p:=by
    conv_rhs=>rw [←hp.map_eq,setIntegral_map_equiv]
  refine ⟨hi'.mono_set hsub,?_⟩
  change (∫z in ball 0 R,f (A z))≤2*N
  calc
    _≤∫z in A⁻¹' J,f (A z):=setIntegral_mono_set hi'
      (Eventually.of_forall (fun z=>hn (A z))) (Eventually.of_forall hsub)
    _=2*(∫z in I,f z):=hE.trans hj.2
    _≤2*N:=by linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
