/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedGoodDisc
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWhitney

/-! # True Euclidean normal-to-cylinder disk geometry

The atomic reference-disc mean is unchanged by the actual signed
coordinate exchange, including its Lebesgue measure.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def cornerPlaneSwap : E₂ ≃ᵐ E₂ :=
  (microscopicMeasureEquiv.symm.trans MeasurableEquiv.prodComm).trans microscopicMeasureEquiv

private theorem cornerPlaneSwap_preserving : MeasurePreserving cornerPlaneSwap volume volume := by
  have hs : MeasurePreserving (Prod.swap : OrbitPlane→OrbitPlane) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact microscopicMeasureEquiv_preserving.comp (hs.comp euclideanPlane_measurePreserving)

/-- The actual inward normal chart expressed in the cylinder's Euclidean coordinates. -/
def cornerNormalPlaneEquiv (upper : Bool) : E₂ ≃ᵐ E₂ :=
  (horizonAffineEquiv (cornerNormalOffset upper) 0 upper).trans cornerPlaneSwap

theorem cornerNormalPlaneEquiv_apply (upper : Bool) (z : E₂) :
    cornerNormalPlaneEquiv upper z=microscopicEuclidean (cornerNormalOrbit upper (euclideanPlane z)) := by
  change microscopicEuclidean ((euclideanPlane (horizonAffine (cornerNormalOffset upper) 0 upper z)).swap) = _
  rw [euclideanPlane_apply,cornerNormalOrbit_apply,euclideanPlane_apply]
  obtain ⟨h0,h1⟩ := horizonAffine_coords (cornerNormalOffset upper) 0 upper z
  rw [h0,h1,zero_add]
  cases upper <;> simp [cornerNormalOffset,cornerNormalSign]

theorem cornerNormalPlaneEquiv_preserving (upper : Bool) :
    MeasurePreserving (cornerNormalPlaneEquiv upper) volume volume :=
  cornerPlaneSwap_preserving.comp (horizonAffine_preserving (cornerNormalOffset upper) 0 upper)

private theorem cornerNormalPlane_coords (upper : Bool) (z : E₂) :
    (cornerNormalPlaneEquiv upper z) 0=z 1 ∧
    (cornerNormalPlaneEquiv upper z) 1=cornerNormalOffset upper+cornerNormalSign upper*z 0 := by
  rw [cornerNormalPlaneEquiv_apply,cornerNormalOrbit_apply,euclideanPlane_apply]
  exact ⟨rfl,rfl⟩

theorem cornerNormalPlaneEquiv_dist (upper : Bool) (x y : E₂) :
    dist (cornerNormalPlaneEquiv upper x) (cornerNormalPlaneEquiv upper y)=dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have H : ‖cornerNormalPlaneEquiv upper x-cornerNormalPlaneEquiv upper y‖^2=‖x-y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    obtain ⟨x0,x1⟩ := cornerNormalPlane_coords upper x
    obtain ⟨y0,y1⟩ := cornerNormalPlane_coords upper y
    rw [x0,x1,y0,y1]
    cases upper <;> simp [cornerNormalSign] <;> ring
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt H

theorem cornerNormalPlaneEquiv_preimage_ball (upper : Bool) (c : E₂) (R : ℝ) :
    cornerNormalPlaneEquiv upper ⁻¹' ball (cornerNormalPlaneEquiv upper c) R=ball c R := by
  ext z
  simp only [mem_preimage,mem_ball,cornerNormalPlaneEquiv_dist]

theorem cornerNormalPlane_diskMean (upper : Bool) (g : E₂→ℝ) (c : E₂) (R : ℝ) :
    diskMean (g∘cornerNormalPlaneEquiv upper) c R =
      diskMean g (cornerNormalPlaneEquiv upper c) R := by
  let e := cornerNormalPlaneEquiv upper
  have hm : volume (ball (e c) R)=volume (ball c R) := by
    calc
      volume (ball (e c) R) = (Measure.map e volume) (ball (e c) R) := by
        rw [(cornerNormalPlaneEquiv_preserving upper).map_eq]
      _ = volume (e ⁻¹' ball (e c) R) := Measure.map_apply e.measurable measurableSet_ball
      _ = _ := by rw [cornerNormalPlaneEquiv_preimage_ball]
  have hi : (∫ z in ball (e c) R,g z)=∫ z in ball c R,g (e z) := by
    calc
      (∫ z in ball (e c) R,g z) = ∫ z in ball (e c) R,g z ∂Measure.map e volume := by
        rw [(cornerNormalPlaneEquiv_preserving upper).map_eq]
      _ = ∫ z in e ⁻¹' ball (e c) R,g (e z) := by rw [setIntegral_map_equiv]
      _ = _ := by rw [cornerNormalPlaneEquiv_preimage_ball]
  unfold diskMean
  change (∫ z in ball c R,g (e z))/(volume.real (ball c R))=
    (∫ z in ball (e c) R,g z)/(volume.real (ball (e c) R))
  rw [hi]
  unfold Measure.real
  rw [hm]

theorem cornerNormalPlane_center (upper : Bool) (t a : ℝ) :
    cornerNormalPlaneEquiv upper (microscopicEuclidean (a,t)) =
      microscopicEuclidean (t,whitneySideHeight upper (Real.pi/2) a) := by
  rw [cornerNormalPlaneEquiv_apply,microscopicEuclidean_plane,cornerNormalOrbit_apply]
  cases upper <;> simp [cornerNormalOffset,cornerNormalSign,whitneySideHeight,sub_eq_add_neg]

theorem cornerNormal_logDensity_eq (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 : ℝ) :
    (fun z=>Real.log (cornerNormalDensity S T left north upper r0 z)) =
      logCornerLogDensityPlane S T left north r0∘cornerNormalPlaneEquiv upper := by
  funext z
  rw [Function.comp_apply,cornerNormalPlaneEquiv_apply]
  simp only [cornerNormalDensity,logCornerLogDensityPlane,microscopicEuclidean_plane]

theorem cornerNormal_reference_mean (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 t a : ℝ) :
    diskMean (fun z=>Real.log (cornerNormalDensity S T left north upper r0 z))
        (microscopicEuclidean (a,t)) (a/64) =
      whitneySideMean (logCornerLogDensityPlane S T left north r0) upper (Real.pi/2) t a := by
  rw [cornerNormal_logDensity_eq,cornerNormalPlane_diskMean,cornerNormalPlane_center]
  rfl

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
