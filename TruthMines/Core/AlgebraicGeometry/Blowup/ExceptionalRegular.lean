/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TruthMines.Core.Geometry.EtaleMotives.ProjectivizationBaseChange

/-! # The exceptional divisor of a regular centre -/
@[expose] public noncomputable section
open TruthMines.Core.Geometry.EtaleMotives.NormalDeformation

open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open _root_.AlgebraicGeometry CategoryTheory
open TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The canonical quotient of the symmetric algebra of I/I²
onto the normal cone, with its intrinsic all-degree grading. -/
def symmetricToNormal : TruthMines.Core.Algebra.SymmetricGrading.gradedPiece (R ⧸ I) I.Cotangent →+*ᵍ
    normalHomogeneous I where
  __ := (normalSymmetricPresentation I).toRingHom
  map_mem := by
    intro n x hx
    rw [←normalSymmetricPresentation_homogeneous I n]
    exact ⟨x,hx,rfl⟩

def exceptionalToConormalProjective : projectivizedNormal I ⟶
    Projectivization.affineProjectivization (R ⧸ I) I.Cotangent :=
  Proj.map (symmetricToNormal I) (ProjectiveSpace.quotient_irrelevant _ (normalSymmetricPresentation_surjective I))

instance : IsClosedImmersion (exceptionalToConormalProjective I) :=
  ProjectiveSpace.isClosedImmersion_projMap _ (normalSymmetricPresentation_surjective I)

theorem exceptionalToConormalProjective_projection :
    exceptionalToConormalProjective I ≫ Projectivization.affineProjection =
      exceptionalProjection I := by
  apply ProjectiveSpace.projMap_over_scalars
  intro r; exact (normalSymmetricPresentation I).commutes r

/-- The restrictions along both closed immersions preserve the genuine
nonnegative twisting modules, not only their classes in the Picard group. -/
def reesTwistOnExceptional (n : ℕ) :
    (Scheme.Modules.pullback (exceptionalEmbedding I)).obj (ProjTwist.moduleSheaf (reesPiece I) n) ≅
      ProjTwist.moduleSheaf (normalHomogeneous I) n := by
  let f := initialFormMap I
  let hf := ProjectiveSpace.quotient_irrelevant f (initialFormMap_surjective I)
  let a (x : I) : reesPiece I 1 := ⟨parameter I x,parameter_mem I x⟩
  have hc : ⨆ i : I, Proj.basicOpen (normalHomogeneous I) (f (a i).val) = ⊤ := by
    change (⨆ i : I, (Proj.map f hf) ⁻¹ᵁ Proj.basicOpen (reesPiece I) (parameter I i)) = ⊤
    rw [←Scheme.Hom.preimage_iSup,affineCharts_cover,Scheme.Hom.preimage_top]
  exact @asIso (projectivizedNormal I).Modules _ _ _ (ProjTwist.mapPullback f hf n)
    (ProjTwist.isIso_mapPullback_of_cover f hf n a hc)

def conormalTwistOnExceptional (n : ℕ) :
    (Scheme.Modules.pullback (exceptionalToConormalProjective I)).obj
      (ProjTwist.moduleSheaf (gradedPiece (R ⧸ I) I.Cotangent) n) ≅
      ProjTwist.moduleSheaf (normalHomogeneous I) n := by
  let f := symmetricToNormal I
  let hf := ProjectiveSpace.quotient_irrelevant f (normalSymmetricPresentation_surjective I)
  exact @asIso (projectivizedNormal I).Modules _ _ _ (ProjTwist.mapPullback f hf n)
    (Projectivization.isIso_mapPullback_fromSymmetric (R ⧸ I) I.Cotangent f hf n)

variable (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs)
local notation "J" => Ideal.ofList rs

private def normalToSymmetric : normalHomogeneous J →+*ᵍ
    TruthMines.Core.Algebra.SymmetricGrading.gradedPiece (R ⧸ J) J.Cotangent where
  __ := (regularSequenceNormalBundleEquiv rs h).symm.toRingEquiv.toRingHom
  map_mem := by
    intro n x hx
    rw [←normalSymmetricPresentation_homogeneous J n] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change (regularSequenceNormalBundleEquiv rs h).symm ((regularSequenceNormalBundleEquiv rs h) y) ∈ _
    simpa only [AlgEquiv.symm_apply_apply] using hy

private theorem normal_left_inv : (normalToSymmetric rs h).comp (symmetricToNormal J) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro x; exact (regularSequenceNormalBundleEquiv rs h).symm_apply_apply x

private theorem normal_right_inv : (symmetricToNormal J).comp (normalToSymmetric rs h) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro x; exact (regularSequenceNormalBundleEquiv rs h).apply_symm_apply x

/-- For a regular-sequence centre the exceptional scheme is the
entire quotient-projectivization of the conormal module, over the
actual closed base, not only fibrewise or set-theoretically. -/
def exceptionalRegularIso : projectivizedNormal J ≅
    Projectivization.affineProjectivization (R ⧸ J) J.Cotangent where
  hom := exceptionalToConormalProjective J
  inv := Proj.map (normalToSymmetric rs h) (ProjectiveSpace.quotient_irrelevant _
    (regularSequenceNormalBundleEquiv rs h).symm.surjective)
  hom_inv_id := by simp only [exceptionalToConormalProjective,← Proj.map_comp,normal_right_inv,Proj.map_id]
  inv_hom_id := by simp only [exceptionalToConormalProjective,← Proj.map_comp,normal_left_inv,Proj.map_id]

end TruthMines.Core.AlgebraicGeometry.Blowup
