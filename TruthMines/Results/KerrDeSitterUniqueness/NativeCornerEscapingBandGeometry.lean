/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedBandLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedPatch
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # The genuine retained band in the translated corner cylinder

The two changes of normal coordinates give a measure-preserving
isometry into the appropriate reflected strip. The actual (raw)
source and gradient on the retained band are precisely the normalized
source and gradient times the chosen individual normalization.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerBandCylinderEquiv (upper:Bool):E₂≃ᵐ E₂:=
  (cornerNormalPlaneEquiv false).trans (cornerNormalPlaneEquiv upper)

theorem cornerBandCylinderEquiv_coords (upper:Bool)(z:E₂):
    (cornerBandCylinderEquiv upper z) 0=z 0 ∧
    (cornerBandCylinderEquiv upper z) 1=cornerNormalOffset upper+cornerNormalSign upper*z 1:=by
  change (cornerNormalPlaneEquiv upper (cornerNormalPlaneEquiv false z)) 0=z 0 ∧
    (cornerNormalPlaneEquiv upper (cornerNormalPlaneEquiv false z)) 1=_
  rw [cornerNormalPlaneEquiv_apply,cornerNormalPlaneEquiv_apply,cornerNormalOrbit_apply,
    euclideanPlane_apply,cornerNormalOrbit_apply,euclideanPlane_apply]
  simp [cornerNormalOffset,cornerNormalSign,microscopicEuclidean]

theorem cornerBandCylinderEquiv_preserving (upper:Bool):
    MeasurePreserving (cornerBandCylinderEquiv upper) volume volume:=
  (cornerNormalPlaneEquiv_preserving upper).comp (cornerNormalPlaneEquiv_preserving false)

theorem cornerBandCylinderEquiv_isometry (upper:Bool):Isometry (cornerBandCylinderEquiv upper):=
  Isometry.of_dist_eq fun x y=>by
    change dist (cornerNormalPlaneEquiv upper (cornerNormalPlaneEquiv false x))
      (cornerNormalPlaneEquiv upper (cornerNormalPlaneEquiv false y))=dist x y
    rw [cornerNormalPlaneEquiv_dist,cornerNormalPlaneEquiv_dist]

theorem cornerBandCylinderEquiv_image_compact (upper:Bool)(a b h:ℝ):
    IsCompact (cornerBandCylinderEquiv upper '' edgeThickBand a b h):=by
  have E:edgeThickBand a b h=microscopicEuclidean '' (Icc (a-4*h) (b+4*h)×ˢ Icc (-4*h) (4*h)):=by
    ext z
    constructor
    · intro hz
      exact ⟨euclideanPlane z,hz,microscopicEuclidean_leftInv z⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  rw [E]
  exact ((isCompact_Icc.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous).image
    (cornerBandCylinderEquiv_isometry upper).continuous

theorem cornerBandCylinderEquiv_image_subset (upper:Bool){a b h:ℝ}(hh:h<Real.pi/16):
    cornerBandCylinderEquiv upper '' edgeThickBand a b h ⊆
      if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
      else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12):=by
  rintro _ ⟨z,hz,rfl⟩
  have hz':z 0∈Icc (a-4*h) (b+4*h) ∧ z 1∈Icc (-4*h) (4*h):=hz
  have H:=(cornerBandCylinderEquiv_coords upper z).2
  cases upper
  · change -(5*Real.pi/12)<(cornerBandCylinderEquiv false z) 1∧
      (cornerBandCylinderEquiv false z) 1<5*Real.pi/12
    rw [H]
    simp only [cornerNormalOffset,cornerNormalSign,Bool.false_eq_true,ite_false,one_mul,zero_add]
    exact ⟨by linarith [hz'.2.1,Real.pi_pos],by linarith [hz'.2.2,Real.pi_pos]⟩
  · change Real.pi/12<(cornerBandCylinderEquiv true z) 1∧
      (cornerBandCylinderEquiv true z) 1<11*Real.pi/12
    rw [H]
    simp only [cornerNormalOffset,cornerNormalSign,ite_true]
    exact ⟨by linarith [hz'.2.2,Real.pi_pos],by linarith [hz'.2.1,Real.pi_pos]⟩

theorem cornerBandCylinderEquiv_shift (upper:Bool)(t:ℝ)(z:E₂):
    cornerShiftEquiv t (cornerBandCylinderEquiv upper z)=
      cornerNormalOrbit upper (euclideanPlane (retainedBandNormalEquiv t z)):=by
  rw [cornerShiftEquiv_apply,(cornerBandCylinderEquiv_coords upper z).1,
    (cornerBandCylinderEquiv_coords upper z).2,retainedBandNormalEquiv_apply,
    cornerNormalOrbit_apply]
  rfl

theorem cornerBand_normalized_raw_moments (upper:Bool){M t:ℝ}(hM:0<M)
    (F:OrbitPlane→ℝ)(z:E₂)
    (hF:ContDiffAt ℝ ∞ F (cornerShiftEquiv t (cornerBandCylinderEquiv upper z))):
    let q:=cornerNormalizedPull M t F
    let w:=(F∘cornerNormalOrbit upper)∘euclideanPlane
    let x:=retainedBandNormalEquiv t z
    let y:=cornerBandCylinderEquiv upper z
    |Laplacian.laplacian w x|=M*|Laplacian.laplacian q y| ∧
      gradientMagnitude w x=M*‖planarGradient q y‖:=by
  dsimp only
  let x:=retainedBandNormalEquiv t z
  let y:=cornerBandCylinderEquiv upper z
  let q:=cornerNormalizedPull M t F
  let w:=(F∘cornerNormalOrbit upper)∘euclideanPlane
  have hx:cornerShiftEquiv t y=cornerNormalOrbit upper (euclideanPlane x):=
    cornerBandCylinderEquiv_shift upper t z
  have hFs:ContDiffAt ℝ ∞ F (cornerNormalOrbit upper (euclideanPlane x)):=hx ▸ hF
  have hL:Laplacian.laplacian w x=M*Laplacian.laplacian q y:=by
    rw [show Laplacian.laplacian w x=conformalLaplacian 1 F
      (cornerNormalOrbit upper (euclideanPlane x)) from cornerNormalPacked_laplacianAt upper hFs,
      show Laplacian.laplacian q y=conformalLaplacian 1 F (cornerShiftEquiv t y)/M from
        cornerNormalizedPull_laplacian M t hF,hx]
    field_simp [ne_of_gt hM]
  refine ⟨by rw [hL,abs_mul,abs_of_pos hM],?_⟩
  have hq:‖planarGradient q y‖^2=conformalDot 1 F F (cornerShiftEquiv t y)/M^2:=by
    rw [planarGradient_norm_fderiv]
    change (gradientMagnitude q y)^2=_
    rw [gradientMagnitude_sq_eq_gradSq,cornerNormalizedPull_gradSq M t (hF.differentiableAt (by simp))]
  have hw:gradientMagnitude w x^2=conformalDot 1 F F (cornerShiftEquiv t y):=by
    rw [hx]
    exact cornerNormalPacked_gradient_sq upper (hFs.differentiableAt (by simp))
  have H:gradientMagnitude w x^2=(M*‖planarGradient q y‖)^2:=by
    rw [hw,mul_pow,hq]
    field_simp [ne_of_gt hM]
  simpa only [Real.sqrt_sq (norm_nonneg (fderiv ℝ w x)),
    Real.sqrt_sq (mul_nonneg hM.le (norm_nonneg (planarGradient q y))),gradientMagnitude]
    using congrArg Real.sqrt H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
