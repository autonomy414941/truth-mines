/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.RelativeProjectiveQuotient
public import TruthMines.Core.Geometry.EtaleMotives.UniversalQuotientChartSections
public import TruthMines.Core.Geometry.EtaleMotives.MarkedFrameChartPath

/-! # Local polarization of a projective quotient embedding

The isomorphism on each common affine identifies actual homogeneous
sections, via the given vector-sheaf map; arbitrary line isomorphisms on
an affine cover would not imply the same global polarization. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace (linearGraded linearGraded_surjective linearGraded_generator)
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
open Relative
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (q : E ⟶ F) [Epi q]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev graded (A : Index E F e f) := linearGraded (sections q A.tgt.val.val)
include he hf in
theorem irrelevant (A : Index E F e f) :
    HomogeneousIdeal.irrelevant (gradedPiece (sectionRing F f A.src) (sectionModule F f A.src)) ≤
      (HomogeneousIdeal.irrelevant (gradedPiece (sectionRing E e A.tgt) (sectionModule E e A.tgt))).map (graded q A) :=
  ProjectiveSpace.quotient_irrelevant _ (linearGraded_surjective _ (sections_surjective he hf q A.tgt.val))

def chartTwist (n : ℕ) (A : Index E F e f) :
    (Scheme.Modules.pullback (chart he hf q A)).obj
      (ProjTwist.moduleSheaf (gradedPiece (sectionRing E e A.tgt) (sectionModule E e A.tgt)) n) ≅
      ProjTwist.moduleSheaf (gradedPiece (sectionRing F f A.src) (sectionModule F f A.src)) n :=
  @asIso _ _ _ _ (ProjTwist.mapPullback (graded q A) (irrelevant he hf q A) n)
    (isIso_mapPullback_fromSymmetric _ _ _ (irrelevant he hf q A) n)

set_option maxHeartbeats 600000 in
theorem chartTwist_generator (A : Index E F e f) (U W) (hW : W ≤ (chart he hf q A) ⁻¹ᵁ U)
    (v : sectionModule E e A.tgt) :
    (chartTwist he hf q 1 A).hom.app W
      (pullSections (chart he hf q A) U W hW (ProjTwist.polynomialSection _ 1 (op U) (degreeOne E e A.tgt v))) =
        ProjTwist.polynomialSection _ 1 (op W) (degreeOne F f A.src (sections q A.tgt.val.val v)) := by
  let p := ProjTwist.mapPullback (graded q A) (irrelevant he hf q A) 1
  let s := ProjTwist.polynomialSection _ 1 (op U) (degreeOne E e A.tgt v)
  have hv : (graded q A).gradedAddHom 1 (degreeOne E e A.tgt v) =
      degreeOne F f A.src (sections q A.tgt.val.val v) := Subtype.ext (linearGraded_generator _ v)
  have H := ProjTwist.mapPullback_section (graded q A) (irrelevant he hf q A) 1 U (degreeOne E e A.tgt v)
  rw [hv] at H
  exact (hom_on_restricted_section p hW (pullModuleSection (chart he hf q A) _ U s)).trans
    (congrArg (fun z ↦ (ProjTwist.moduleSheaf (gradedPiece (sectionRing F f A.src)
      (sectionModule F f A.src)) 1).presheaf.map (homOfLE hW).op z) H)

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

def targetQuotient :
    (Scheme.Modules.pullback (projection F f hf)).obj E ⟶
      (Scheme.Modules.pullback (map he hf q)).obj (twist E e he 1) :=
  (Scheme.Modules.pullbackCongr (map_over he hf q).symm).hom.app E ≫
    (Scheme.Modules.pullbackComp (map he hf q) (projection E e he)).inv.app E ≫
    (Scheme.Modules.pullback (map he hf q)).map (tautologicalQuotient E e he)

def sourceQuotient :
    (Scheme.Modules.pullback (projection F f hf)).obj E ⟶ twist F f hf 1 :=
  (Scheme.Modules.pullback (projection F f hf)).map q ≫ tautologicalQuotient F f hf

instance : Epi (targetQuotient he hf q) := by
  let _ := (Scheme.Modules.pullbackPushforwardAdjunction (map he hf q)).isLeftAdjoint
  dsimp only [targetQuotient]
  infer_instance

instance : Epi (sourceQuotient hf q) := by
  let _ := (Scheme.Modules.pullbackPushforwardAdjunction (projection F f hf)).isLeftAdjoint
  dsimp only [sourceQuotient]
  infer_instance

/-- The chart isomorphism compares the two paths from a common domain. -/
def localPolarization (n : ℕ) (A : Index E F e f) :
    (Scheme.Modules.pullback (chartIn F f hf A.src)).obj
      ((Scheme.Modules.pullback (map he hf q)).obj (twist E e he n)) ≅
    (Scheme.Modules.pullback (chartIn F f hf A.src)).obj (twist F f hf n) :=
  (ChartPath.pathIso _ _ _ _ (map_on_chart he hf q A)).app (twist E e he n) ≪≫
    (Scheme.Modules.pullback (chart he hf q A)).mapIso (twistOnChart E e he n A.tgt) ≪≫
    chartTwist he hf q n A ≪≫ (twistOnChart F f hf n A.src).symm

end TruthMines.Core.Geometry.EtaleMotives.Projectivization.Quotient
