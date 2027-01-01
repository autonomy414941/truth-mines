/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivizationBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularNormalCone

/-! # The exceptional divisor of a regular centre -/
@[expose] public noncomputable section
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open _root_.AlgebraicGeometry CategoryTheory
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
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

theorem image_parameters_cover :
    ⨆ i : I, Proj.basicOpen (normalHomogeneous I) (initialFormMap I (parameter I i)) = ⊤ := by
  change (⨆ i : I, (exceptionalEmbedding I) ⁻¹ᵁ Proj.basicOpen (reesPiece I) (parameter I i)) = ⊤
  rw [←Scheme.Hom.preimage_iSup,affineCharts_cover,Scheme.Hom.preimage_top]

def quotientTwistIso {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (h : Function.Surjective f) (n : ℕ) {ι : Type u} (a : ι → 𝒜 1)
    (hc : ⨆ i, Proj.basicOpen ℬ (f (a i)) = ⊤) :=
  @asIso (Proj ℬ).Modules _ _ _ (ProjTwist.mapPullback f (ProjectiveSpace.quotient_irrelevant f h) n)
    (ProjTwist.isIso_mapPullback_of_cover f _ n a hc)

def symmetricQuotientTwistIso (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M]
    {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    (f : gradedPiece A M →+*ᵍ ℬ) (h : Function.Surjective f) (n : ℕ) :=
  @asIso (Proj ℬ).Modules _ _ _ (ProjTwist.mapPullback f (ProjectiveSpace.quotient_irrelevant f h) n)
    (Projectivization.isIso_mapPullback_fromSymmetric A M f _ n)

section
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option backward.defeqAttrib.useBackward false

/-- Restriction to the exceptional scheme identifies every nonnegative Rees twist. -/
def reesTwistOnExceptional (n : ℕ) :=
  @quotientTwistIso (reesAlgebra I) (normalRing I) (Submodule R (reesAlgebra I))
    (Submodule (R ⧸ I) (normalRing I)) _ _ _ _ _ _ (reesPiece I) (normalHomogeneous I)
    (reesGrading I) (normalGrading I) (initialFormMap I) (initialFormMap_surjective I) n I
    (fun a : I ↦ ⟨parameter I a,parameter_mem I a⟩) (image_parameters_cover I)

/-- The closed conormal embedding also preserves all the nonnegative twists. -/
def conormalTwistOnExceptional (n : ℕ) :=
  @symmetricQuotientTwistIso (R ⧸ I) I.Cotangent _ _ _ (normalRing I)
    (Submodule (R ⧸ I) (normalRing I)) _ _ _ (normalHomogeneous I) (normalGrading I)
    (symmetricToNormal I) (normalSymmetricPresentation_surjective I) n
end

variable (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs)

def regularNormalToSymmetric : normalHomogeneous (Ideal.ofList rs) →+*ᵍ
    TruthMines.Core.Algebra.SymmetricGrading.gradedPiece (R ⧸ (Ideal.ofList rs)) (Ideal.ofList rs).Cotangent where
  __ := (regularSequenceNormalBundleEquiv rs h).symm.toRingEquiv.toRingHom
  map_mem := by
    intro n x hx
    rw [←normalSymmetricPresentation_homogeneous (Ideal.ofList rs) n] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change (regularSequenceNormalBundleEquiv rs h).symm ((regularSequenceNormalBundleEquiv rs h) y) ∈ _
    rw [AlgEquiv.symm_apply_apply]
    exact hy

private theorem normal_left_inv : (regularNormalToSymmetric rs h).comp (symmetricToNormal (Ideal.ofList rs)) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro x; exact (regularSequenceNormalBundleEquiv rs h).symm_apply_apply x

private theorem normal_right_inv : (symmetricToNormal (Ideal.ofList rs)).comp (regularNormalToSymmetric rs h) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro x; exact (regularSequenceNormalBundleEquiv rs h).apply_symm_apply x

/-- For a regular-sequence centre the exceptional scheme is the
entire quotient-projectivization of the conormal module, over the
actual closed base, not only fibrewise or set-theoretically. -/
def exceptionalRegularIso : projectivizedNormal (Ideal.ofList rs) ≅
    Projectivization.affineProjectivization (R ⧸ (Ideal.ofList rs)) (Ideal.ofList rs).Cotangent where
  hom := exceptionalToConormalProjective (Ideal.ofList rs)
  inv := Proj.map (regularNormalToSymmetric rs h) (ProjectiveSpace.quotient_irrelevant _
    (regularSequenceNormalBundleEquiv rs h).symm.surjective)
  hom_inv_id := by simp only [exceptionalToConormalProjective,← Proj.map_comp,normal_right_inv,Proj.map_id]
  inv_hom_id := by simp only [exceptionalToConormalProjective,← Proj.map_comp,normal_left_inv,Proj.map_id]

end TruthMines.Core.AlgebraicGeometry.Blowup
