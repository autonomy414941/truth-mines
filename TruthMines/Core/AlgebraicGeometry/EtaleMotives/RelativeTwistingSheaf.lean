/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTwistDiagram
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartSheafDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # The twisting sheaves of a relative projectivization

On a semi-separated base the affine frame opens are closed under intersection.
The twist is constructed, rather than postulated, as the limit of the direct
images of the local homogeneous-fraction sheaves. Every chart recovers its
genuine twisting sheaf. In particular this applies to any separated scheme. -/

open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule chartGraded)
@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry HomogeneousIdeal Opposite SymmetricAlgebra
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

instance framedAffineSemilattice : SemilatticeInf (FramedAffine E d) where
  toPartialOrder := inferInstance
  inf U V := ⟨⟨U.val.val ⊓ V.val.val,U.val.property.inf V.val.property⟩,
    U.property.choose,inf_le_left.trans U.property.choose_spec.1,U.property.choose_spec.2⟩
  inf_le_left _ _ := (inf_le_left : _ ⊓ _ ≤ (_ : X.Opens))
  inf_le_right _ _ := (inf_le_right : _ ⊓ _ ≤ (_ : X.Opens))
  le_inf A B C h k := le_inf (show A.val.val ≤ B.val.val from h) (show A.val.val ≤ C.val.val from k)

theorem chartIn_intersection (U V : FramedAffine E d) :
    (chartIn E d he (U ⊓ V)).opensRange = (chartIn E d he U).opensRange ⊓ (chartIn E d he V).opensRange := by
  rw [chartRange,chartRange,chartRange]; rfl

theorem chartRestriction_isIsoOn (U : FramedAffine E d) (W : (projectivization E d he).Opens)
    (hW : W ≤ (chartIn E d he U).opensRange) (V : FramedAffine E d) :
    IsIso (((twistDiagram E d he n).map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).app W) := by
  let T := U ⊓ V
  let a : T ≤ V := inf_le_right
  let f := chartGraded E d a
  let hf := chartIrrelevant E d a
  have io : IsOpenImmersion (Proj.map f hf) :=
    inferInstanceAs (IsOpenImmersion ((gluing E d he).functor.map (homOfLE a)))
  have := isIso_mapPullback_fromSymmetric (sectionRing E d V) (sectionModule E d V) f hf n
  apply ProjTwist.pushedMap_isoOn f hf n (chartIn E d he V) (chartIn E d he T) (chartOver E d he a)
  have hz : (chartIn E d he V) ⁻¹ᵁ (chartIn E d he T).opensRange = (Proj.map f hf).opensRange := by
    apply SetLike.ext
    intro x
    change (∃ t, chartIn E d he T t = chartIn E d he V x) ↔ ∃ t, (Proj.map f hf) t = x
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,(chartIn E d he V).isOpenEmbedding.injective
        ((congrArg (fun m : _ ⟶ projectivization E d he ↦ m t) (chartOver E d he a)).trans ht)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t,(congrArg (fun m : _ ⟶ projectivization E d he ↦ m t) (chartOver E d he a)).symm⟩
  rw [← hz,show T = U ⊓ V from rfl,chartIn_intersection]
  exact fun x hx ↦ ⟨hW hx,⟨x,rfl⟩⟩

theorem chartProjection_isIsoOn (U : FramedAffine E d) (W : (projectivization E d he).Opens)
    (hW : W ≤ (chartIn E d he U).opensRange) :
    IsIso ((limit.π (twistDiagram E d he n) (op U)).app W) :=
  ChartDescent.isIso_limit_sections (twistDiagram E d he n) U W (chartRestriction_isIsoOn E d he n U W hW)

/-- Every degree is transported to the native twist on each projective chart. -/
def twistOnChart (U : FramedAffine E d) :
    (Scheme.Modules.pullback (chartIn E d he U)).obj (twist E d he n) ≅
      ProjTwist.moduleSheaf (gradedPiece (sectionRing E d U) (sectionModule E d U)) n :=
  ChartDescent.chartPullbackIso (twistDiagram E d he n) U (chartIn E d he U)
    (ProjTwist.moduleSheaf (gradedPiece (sectionRing E d U) (sectionModule E d U)) n) (Iso.refl _)
    (chartRestriction_isIsoOn E d he n U)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
