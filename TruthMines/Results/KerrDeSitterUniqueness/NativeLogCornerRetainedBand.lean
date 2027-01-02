/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedTraceMeasure

/-! # Actual fixed translated strips for the discard tests

The test functions are the nonnegative true source and gradient
integrands, restricted to a fixed thick band in the translated
edge coordinates. The moving discs are carried to normal discs
by a genuine measure-preserving isometry.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- From the translated edge coordinates (s,y) to the actual
inward-normal coordinates (y,t_ref+s). -/
def retainedBandNormalEquiv (t_ref : ℝ) : E₂ ≃ᵐ E₂ :=
  (cornerNormalPlaneEquiv false).trans (horizonAffineEquiv 0 t_ref false)

theorem retainedBandNormalEquiv_apply (t_ref : ℝ) (z : E₂) :
    retainedBandNormalEquiv t_ref z=microscopicEuclidean (z 1,t_ref+z 0) := by
  change horizonAffine 0 t_ref false (cornerNormalPlaneEquiv false z)=_
  obtain ⟨h0,h1⟩ := horizonAffine_coords 0 t_ref false (cornerNormalPlaneEquiv false z)
  ext i
  fin_cases i
  · change (horizonAffine 0 t_ref false (cornerNormalPlaneEquiv false z)) 0=z 1
    simpa [cornerNormalPlaneEquiv_apply,cornerNormalOrbit_apply,euclideanPlane_apply,
      cornerNormalOffset,cornerNormalSign,microscopicEuclidean] using h0
  · change (horizonAffine 0 t_ref false (cornerNormalPlaneEquiv false z)) 1=t_ref+z 0
    simpa [cornerNormalPlaneEquiv_apply,cornerNormalOrbit_apply,euclideanPlane_apply,
      cornerNormalOffset,cornerNormalSign,microscopicEuclidean] using h1

theorem retainedBandNormalEquiv_continuous (t_ref : ℝ) :
    Continuous (retainedBandNormalEquiv t_ref) := by
  rw [show (retainedBandNormalEquiv t_ref : E₂→E₂)=
    microscopicEuclidean∘(fun z:E₂=>(z 1,t_ref+z 0)) from funext (retainedBandNormalEquiv_apply t_ref)]
  exact microscopicEuclidean_smooth.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) 1).prodMk
      (continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) 0)))

theorem retainedBandNormalEquiv_preserving (t_ref : ℝ) :
    MeasurePreserving (retainedBandNormalEquiv t_ref) volume volume :=
  (horizonAffine_preserving 0 t_ref false).comp (cornerNormalPlaneEquiv_preserving false)

theorem retainedBandNormalEquiv_dist (t_ref : ℝ) (z w : E₂) :
    dist (retainedBandNormalEquiv t_ref z) (retainedBandNormalEquiv t_ref w)=dist z w := by
  change dist (horizonAffine 0 t_ref false (cornerNormalPlaneEquiv false z))
    (horizonAffine 0 t_ref false (cornerNormalPlaneEquiv false w))=_
  simp only [horizonAffine,horizonAffineLinear,Bool.false_eq_true,ite_false,ContinuousLinearMap.id_apply,
    dist_eq_norm,add_sub_add_left_eq_sub]
  exact cornerNormalPlaneEquiv_dist false z w

private theorem retainedBand_center (t_ref s : ℝ) :
    retainedBandNormalEquiv t_ref (edgeCenter s)=microscopicEuclidean (0,t_ref+s) := by
  rw [retainedBandNormalEquiv_apply]
  rfl

private theorem retainedBand_preimage_ball (t_ref s R : ℝ) :
    retainedBandNormalEquiv t_ref ⁻¹' ball (microscopicEuclidean (0,t_ref+s)) R =
      ball (edgeCenter s) R := by
  rw [←retainedBand_center]
  ext z
  simp only [mem_preimage,mem_ball,retainedBandNormalEquiv_dist]

theorem retainedBand_disk_integral (t_ref s R : ℝ) (f : E₂→ℝ) :
    (∫ z in ball (edgeCenter s) R,f (retainedBandNormalEquiv t_ref z)) =
      ∫ z in ball (microscopicEuclidean (0,t_ref+s)) R,f z := by
  let e := retainedBandNormalEquiv t_ref
  symm
  calc
    (∫ z in ball (microscopicEuclidean (0,t_ref+s)) R,f z) =
        ∫ z in ball (microscopicEuclidean (0,t_ref+s)) R,f z ∂Measure.map e volume := by
      rw [(retainedBandNormalEquiv_preserving t_ref).map_eq]
    _ = ∫ z in e ⁻¹' ball (microscopicEuclidean (0,t_ref+s)) R,f (e z) := by
      rw [setIntegral_map_equiv]
    _ = _ := by rw [retainedBand_preimage_ball]

theorem retainedBand_subset {a b h h₀ : ℝ} (hh : h≤h₀) :
    edgeThickBand a b h⊆edgeThickBand a b h₀ := by
  intro z hz
  change z 0∈Icc (a-4*h) (b+4*h) ∧ z 1∈Icc (-4*h) (4*h) at hz
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

private theorem retainedBand_patch_coordinates {a b h₀ t_ref : ℝ}
    (hsmall : h₀<Real.pi/16) (ht : 0≤t_ref+a-4*h₀) {z : E₂}
    (hz : z∈edgeThickBand a b h₀) :
    0≤(retainedBandNormalEquiv t_ref z) 1 ∧ |(retainedBandNormalEquiv t_ref z) 0|<Real.pi/2 := by
  change z 0∈Icc (a-4*h₀) (b+4*h₀) ∧ z 1∈Icc (-4*h₀) (4*h₀) at hz
  rw [retainedBandNormalEquiv_apply]
  change 0≤t_ref+z 0 ∧ |z 1|<Real.pi/2
  refine ⟨by linarith [hz.1.1],?_⟩
  rw [abs_lt]
  exact ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩

/-- Nonnegative true source and gradient truncated to the fixed band. -/
def cornerRetainedBandSource (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B a b h₀ t_ref : ℝ) : E₂→ℝ :=
  (edgeThickBand a b h₀).indicator
    (fun z=>|cornerRetainedH S T left north upper r0 B (retainedBandNormalEquiv t_ref z)|)

def cornerRetainedBandGradient (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B a b h₀ t_ref : ℝ) : E₂→ℝ :=
  (edgeThickBand a b h₀).indicator
    (fun z=>gradientMagnitude (cornerRetainedW S T left north upper r0 B) (retainedBandNormalEquiv t_ref z))

theorem cornerRetainedBandSource_nonneg (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B a b h₀ t_ref : ℝ) (z : E₂) :
    0≤cornerRetainedBandSource S T left north upper r0 B a b h₀ t_ref z :=
  indicator_nonneg (fun _ _=>abs_nonneg _) _

theorem cornerRetainedBandGradient_nonneg (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    (r0 B a b h₀ t_ref : ℝ) (z : E₂) :
    0≤cornerRetainedBandGradient S T left north upper r0 B a b h₀ t_ref z :=
  indicator_nonneg (fun _ _=>norm_nonneg _) _

private theorem retainedBand_laplacian_continuousAt {f : E₂→ℝ} {z : E₂}
    (hf : ContDiffAt ℝ ∞ f z) : ContinuousAt (Laplacian.laplacian f) z := by
  have H : ContinuousAt (iteratedFDeriv ℝ 2 f) z :=
    (hf.iteratedFDeriv_right (m:=∞) (i:=2) (by simp)).continuousAt
  have E (i : Fin 2) : ContinuousAt (fun w=>iteratedFDeriv ℝ 2 f w
      ![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i]) z :=
    (ContinuousMultilinearMap.apply ℝ (fun _:Fin 2=>E₂) ℝ
      ![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i]).continuous.continuousAt.comp H
  rw [show Laplacian.laplacian f=fun w=>∑i:Fin 2,
    iteratedFDeriv ℝ 2 f w ![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i] from
    funext fun w=>congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 2) ℝ)) w]
  simpa only [Fin.sum_univ_two,Pi.add_def] using (E 0).add (E 1)

theorem cornerRetainedBand_measurable (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    {r0 B a b h₀ t_ref : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    (hB : 0≤B) (hb : ∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B)
    (hsmall : h₀<Real.pi/16) (ht : 0≤t_ref+a-4*h₀) :
    Measurable (cornerRetainedBandSource S T left north upper r0 B a b h₀ t_ref) ∧
    Measurable (cornerRetainedBandGradient S T left north upper r0 B a b h₀ t_ref) := by
  classical
  let K := edgeThickBand a b h₀
  let e := retainedBandNormalEquiv t_ref
  let W := cornerRetainedW S T left north upper r0 B
  have hs (z:E₂) (hz:z∈K) : ContDiffAt ℝ ∞ W (e z) := by
    obtain ⟨ht',hx'⟩ := retainedBand_patch_coordinates hsmall ht hz
    exact (cornerRetained_actual_patch S T left north upper hr hrx hry hB hb ht' hx').1
  have hf : ContinuousOn (fun z=>|cornerRetainedH S T left north upper r0 B (e z)|) K := by
    intro z hz
    exact (((retainedBand_laplacian_continuousAt (hs z hz)).neg.abs.comp
      (retainedBandNormalEquiv_continuous t_ref).continuousAt)).continuousWithinAt
  have hg : ContinuousOn (fun z=>gradientMagnitude W (e z)) K := by
    intro z hz
    exact ((((hs z hz).fderiv_right (m:=∞) (by simp)).continuousAt.norm.comp
      (retainedBandNormalEquiv_continuous t_ref).continuousAt)).continuousWithinAt
  have hK : MeasurableSet K := measurableSet_edgeThickBand a b h₀
  constructor
  · exact hf.measurable_piecewise continuous_zero.continuousOn hK
  · exact hg.measurable_piecewise continuous_zero.continuousOn hK

theorem cornerRetainedBand_disk_masses (S : Space) (T : GlobalTwist S) (left north upper : Bool)
    {r0 B a b h h₀ t_ref s : ℝ} (hr : 0<r0) (hrx : r0<S.μ*Real.pi) (hry : r0<Real.pi)
    (hB : 0≤B) (hb : ∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B)
    (hsmall : h₀<Real.pi/16) (ht : 0≤t_ref+a-4*h₀) (hh : h≤h₀) (hs : s∈Icc a b) :
    edgeDiskMass h (cornerRetainedBandSource S T left north upper r0 B a b h₀ t_ref) s =
      (∫ z in ball (microscopicEuclidean (0,t_ref+s)) (4*h),cornerRetainedH S T left north upper r0 B z) ∧
    edgeDiskMass h (cornerRetainedBandGradient S T left north upper r0 B a b h₀ t_ref) s =
      (∫ z in ball (microscopicEuclidean (0,t_ref+s)) (4*h),
        gradientMagnitude (cornerRetainedW S T left north upper r0 B) z) := by
  have hsub : ball (edgeCenter s) (4*h)⊆edgeThickBand a b h₀ :=
    (edgeDisk_subset_band hs).trans (retainedBand_subset hh)
  constructor
  · unfold edgeDiskMass
    rw [←retainedBand_disk_integral]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    unfold cornerRetainedBandSource
    rw [indicator_of_mem (hsub hz)]
    obtain ⟨ht',hx'⟩ := retainedBand_patch_coordinates hsmall ht (hsub hz)
    exact abs_of_nonneg (cornerRetained_actual_patch S T left north upper hr hrx hry hB hb ht' hx').2.2.2.1
  · unfold edgeDiskMass
    rw [←retainedBand_disk_integral]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    unfold cornerRetainedBandGradient
    exact indicator_of_mem (hsub hz) _

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
