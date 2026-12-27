/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.RelativeProjectivization
public import TruthMines.Core.Geometry.EtaleMotives.GradedTwistDiagram

/-! # The twisting sheaves of a relative projectivization

On a semi-separated base the affine frame opens are closed under intersection.
The twist is constructed, rather than postulated, as the limit of the direct
images of the local homogeneous-fraction sheaves. Every chart recovers its
genuine twisting sheaf. In particular this applies to any separated scheme. -/

open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule localBasis scalarRes chartGraded chart_id chart_comp)
@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousIdeal Opposite SymmetricAlgebra
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual open immersion of an affine projectivization into the global scheme. -/
abbrev chartIn (U : FramedAffine E d) := (gluing E d he).cover.f U

theorem chartOver {U V : FramedAffine E d} (h : U ≤ V) :
    Proj.map (chartGraded E d h) (framedGraded_irrelevant _ _ _) ≫ chartIn E d he V =
      chartIn E d he U :=
  colimit.w (gluing E d he).functor (homOfLE h)

/-- The image of the projective chart is exactly the full inverse image of its base open. -/
theorem chartRange (U : FramedAffine E d) :
    (chartIn E d he U).opensRange = projection E d he ⁻¹ᵁ U.val.val := by
  exact ((gluing E d he).toBase_preimage_eq_opensRange_ι U).symm.trans
    (congrArg (fun A : X.Opens ↦ projection E d he ⁻¹ᵁ A) (Scheme.Opens.opensRange_ι U.val.val))

theorem chartIrrelevant {U V : FramedAffine E d} (h : U ≤ V) :
    irrelevant (gradedPiece (sectionRing E d U) (sectionModule E d U)) ≤
      (irrelevant (gradedPiece (sectionRing E d V) (sectionModule E d V))).map (chartGraded E d h) :=
  framedGraded_irrelevant (scalarRes E d h) (localBasis E d (le_refl V)) (localBasis E d h)

variable (n : ℕ)

/-- The gluing diagram of the actual positive twists on the affine frame charts. -/
def twistDiagram : (FramedAffine E d)ᵒᵖ ⥤ (projectivization E d he).Modules :=
  ProjTwist.chartDiagram (fun U ↦ SymmetricAlgebra (sectionRing E d U) (sectionModule E d U))
    (fun U ↦ Submodule (sectionRing E d U) (SymmetricAlgebra (sectionRing E d U) (sectionModule E d U)))
    (fun U ↦ gradedPiece (sectionRing E d U) (sectionModule E d U))
    (fun h ↦ chartGraded E d h) (fun h ↦ chartIrrelevant E d h)
    (chartIn E d he) (fun h ↦ chartOver E d he h) (chart_id E d) (fun a b ↦ chart_comp E d a b) n

/-- The intrinsic degree-n relative twist as a genuine scheme module. -/
def twist : (projectivization E d he).Modules := limit (twistDiagram E d he n)

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative
