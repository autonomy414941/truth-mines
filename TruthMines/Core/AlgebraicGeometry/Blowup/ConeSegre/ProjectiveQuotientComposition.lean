/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.QuotientProjectiveBaseChange

/-! # Composing actual quotient embeddings of projective bundles

Their maps are compared on simultaneous affine frames for all three
locally free sheaves, not by an abstract identification of the images. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits SymmetricAlgebra
open TruthMines.Core.Geometry.EtaleMotives Projectivization
open TruthMines.Core.Algebra.SymmetricGrading
open Projectivization.Relative TopologicalSpace.Opens
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} {E F G : X.Modules} {e f g : ℕ}
variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (hg : HasLocalFrames G g)
variable (q : E ⟶ F) (t : F ⟶ G) [Epi q] [Epi t]

omit [Epi q] [Epi t] in
private theorem quotientGraded_comp (U : X.Opens) :
    (VectorTotalSpace.linearGraded (Quotient.sections t U)).comp
      (VectorTotalSpace.linearGraded (Quotient.sections q U)) =
        VectorTotalSpace.linearGraded (Quotient.sections (q ≫ t) U) := by
  apply DFunLike.ext; intro x
  change VectorTotalSpace.linearGraded _ (VectorTotalSpace.linearGraded _ x) =
    VectorTotalSpace.linearGraded _ x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => rw [VectorTotalSpace.linearGraded_scalar,VectorTotalSpace.linearGraded_scalar,VectorTotalSpace.linearGraded_scalar]
  | ι v => rw [VectorTotalSpace.linearGraded_generator,VectorTotalSpace.linearGraded_generator,VectorTotalSpace.linearGraded_generator]; rfl
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | mul _ _ ha hb => simp only [map_mul,ha,hb]

/-- The genuine projective quotient embedding is contravariantly functorial. -/
theorem projectiveQuotient_comp :
    Projectivization.Quotient.map hf hg t ≫ Projectivization.Quotient.map he hf q = Projectivization.Quotient.map he hg (q ≫ t) := by
  apply Scheme.hom_ext_of_forall
  intro z
  let x := projection G g hg z
  obtain ⟨W,hw,fr⟩ := he x
  obtain ⟨_,⟨B,rfl⟩,hx,sub⟩ := isBasis_iff_nbhd.mp (Quotient.index_basis hf hg) hw
  let T : FramedAffine E e := ⟨B.tgt.val,W,sub,fr⟩
  let A : Quotient.Index E F e f := ⟨T,B.tgt.property⟩
  let C : Quotient.Index E G e g := ⟨T,B.property⟩
  let j := chartIn G g hg B.src
  have hl : Quotient.chart hf hg t B ≫ Quotient.chart he hf q A =
      Quotient.chart he hg (q ≫ t) C := by
    change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _
    rw [←Proj.map_comp]; congr 1; exact quotientGraded_comp q t _
  refine ⟨j.opensRange,?_,?_⟩
  · rw [show j.opensRange = _ from chartRange G g hg B.src]; exact hx
  · rw [←j.isoOpensRange_inv_comp]
    simp only [Category.assoc]
    apply congrArg (j.isoOpensRange.inv ≫ ·)
    rw [show j ≫ Projectivization.Quotient.map hf hg t ≫ _ = _ from Quotient.map_on_chart_assoc hf hg t B _,
      show chartIn F f hf B.tgt ≫ Projectivization.Quotient.map he hf q = _ from Quotient.map_on_chart he hf q A,
      show j ≫ Projectivization.Quotient.map he hg (q ≫ t) = _ from Quotient.map_on_chart he hg (q ≫ t) C,
      ←Category.assoc,hl]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
