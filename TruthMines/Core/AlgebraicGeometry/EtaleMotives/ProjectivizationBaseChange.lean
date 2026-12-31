/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SymmetricBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineProjectivization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveScalarLocalization

/-! # Scalar extension of the affine projectivization

The maps on symmetric algebras preserve the intrinsic grading. The induced
scheme map commutes with its projection, without any frame or flatness hypothesis. -/

@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Algebra.SymmetricBaseChange
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal SymmetricAlgebra
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
local notation "V" => S ⊗[R] M
local notation "A" => SymmetricAlgebra R M
local notation "B" => SymmetricAlgebra S V
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The symmetric algebra of the scalar-extended module receives the original
algebra through a canonical degree-preserving ring map. -/
def extendGraded : gradedPiece R M →+*ᵍ gradedPiece S V where
  __ := (scalarExtensionEquiv R S M).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
  map_mem := by
    intro n a ha
    change scalarExtensionEquiv R S M (1 ⊗ₜ[R] a) ∈ (ι S V).range^n
    rw [← scalarExtensionEquiv_gradedPiece R S M n]
    exact ⟨_,Submodule.tmul_mem_baseChange_of_mem 1 ha,rfl⟩

theorem extendGraded_irrelevant :
    irrelevant (gradedPiece S V) ≤ (irrelevant (gradedPiece R M)).map (extendGraded R S M) := by
  apply (irrelevant_le _).mpr
  intro n hn b hb
  let J := ((irrelevant (gradedPiece R M)).map (extendGraded R S M)).toIdeal
  have hle : (ι S V).range^n ≤ J.restrictScalars S := by
    rw [← scalarExtensionEquiv_gradedPiece R S M n,Submodule.map_le_iff_le_comap,
      Submodule.baseChange_eq_span,Submodule.span_le]
    rintro _ ⟨a,ha,rfl⟩
    exact Ideal.mem_map_of_mem (extendGraded R S M).toRingHom
      (mem_irrelevant_of_mem (gradedPiece R M) hn ha)
  exact hle hb

/-- Scalar change on the actual symmetric-algebra scheme Proj, without choosing coordinates. -/
def extendMap : affineProjectivization S V ⟶ affineProjectivization R M :=
  Proj.map (extendGraded R S M) (extendGraded_irrelevant R S M)

@[simp] theorem extendGraded_scalar (r : R) :
    extendGraded R S M (algebraMap R A r) = algebraMap S B (algebraMap R S r) := by
  change scalarExtensionEquiv R S M (1 ⊗ₜ[R] algebraMap R A r) = _
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact (scalarExtensionEquiv R S M).commutes _

theorem extendMap_projection : extendMap R S M ≫ affineProjection (R := R) (M := M) =
    affineProjection (R := S) (M := V) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  unfold affineProjection
  rw [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply ProjectiveSpace.projMap_over_scalars
  exact extendGraded_scalar R S M

/-- Over a principal localization of the coefficient ring the affine total
symmetric algebra is the localization at the same scalar. -/
theorem symmetric_isLocalization (r : R) [IsLocalization.Away r S] :
    let := (extendGraded R S M).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap R A r) B := by
  exact (IsLocalization.isLocalization_iff_of_ringEquiv (.powers (algebraMap R A r))
    (scalarExtensionEquiv R S M).toRingEquiv).mp
    (inferInstanceAs (IsLocalization.Away (algebraMap R A r) (S ⊗[R] A)))

/-- The symmetric generators index a covering by degree-one standard opens. -/
theorem generator_cover :
    ⨆ m : M, Proj.basicOpen (gradedPiece R M) (ι R M m) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · intro m
    exact ⟨1,by simpa only [gradedPiece,pow_one] using LinearMap.mem_range_self (ι R M) m⟩
  · apply eq_top_iff.mpr
    intro z _
    induction z using SymmetricAlgebra.induction with
    | algebraMap r => exact (Algebra.adjoin _ _).algebraMap_mem (scalarZero (R := R) (M := M) r)
    | ι m => exact Algebra.subset_adjoin ⟨m,rfl⟩
    | mul x y hx hy => exact mul_mem (hx trivial) (hy trivial)
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- Standard symmetric generators trivialize every twist, hence any everywhere
defined morphism out of its graded ring pulls back the actual twisting sheaf. -/
theorem isIso_mapPullback_fromSymmetric {B' σ : Type u} [CommRing B'] [SetLike σ B']
    [AddSubgroupClass σ B'] {ℬ : ℕ → σ} [GradedRing ℬ] (f : gradedPiece R M →+*ᵍ ℬ)
    (hf : irrelevant ℬ ≤ (irrelevant (gradedPiece R M)).map f) (n : ℕ) :
    IsIso (ProjTwist.mapPullback f hf n) := by
  let b (m : M) : gradedPiece R M 1 :=
    ⟨ι R M m,by simpa only [gradedPiece,pow_one] using LinearMap.mem_range_self (ι R M) m⟩
  apply ProjTwist.isIso_mapPullback_of_cover f hf n b
  change ⨆ m : M, (Proj.map f hf) ⁻¹ᵁ Proj.basicOpen (gradedPiece R M) (ι R M m) = ⊤
  rw [← Scheme.Hom.preimage_iSup,generator_cover,Scheme.Hom.preimage_top]

/-- Scalar extension pulls back the genuine positive twisting sheaf. -/
def extendTwistIso :
    (Scheme.Modules.pullback (extendMap R S M)).obj (affineTwist (R := R) (M := M)) ≅
      affineTwist (R := S) (M := V) :=
  @asIso (affineProjectivization S V).Modules _ _ _ (ProjTwist.mapPullback _ (extendGraded_irrelevant R S M) 1)
    (isIso_mapPullback_fromSymmetric R M _ (extendGraded_irrelevant R S M) 1)

/-- On a principal affine open the relative projectivization square is Cartesian,
including rings with zero divisors and modules with no basis. -/
theorem isPullback_localization (r : R) [IsLocalization.Away r S] :
    IsPullback (affineProjection (R := S) (M := V)) (extendMap R S M)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) (affineProjection (R := R) (M := M)) := by
  let f := extendGraded R S M
  let q := scalarZero (R := R) (M := M) r
  let := f.toRingHom.toAlgebra
  have : IsLocalization.Away q.val B := symmetric_isLocalization R S M r
  have : IsOpenImmersion (extendMap R S M) := isOpenImmersion_scalarLocalizationMap f q rfl
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    IsOpenImmersion.of_isLocalization r
  apply IsOpenImmersion.isPullback _ _ _ _ (extendMap_projection R S M)
  have hr : (Spec.map (CommRingCat.ofHom (algebraMap R S))).opensRange = PrimeSpectrum.basicOpen r := by
    ext1
    exact PrimeSpectrum.localization_away_comap_range _ r
  rw [hr]
  change (Proj.toSpecZero (gradedPiece R M)) ⁻¹ᵁ ((Spec.map (CommRingCat.ofHom (scalarZero (R := R) (M := M)))) ⁻¹ᵁ PrimeSpectrum.basicOpen r) = _
  rw [SpecMap_preimage_basicOpen,toSpecZero_preimage]
  exact (scalarLocalizationMap_opensRange f q rfl).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
