/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Algebra.SymmetricGrading
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveHyperplaneRestriction

/-! # Affine projectivization of a module, its structural map and positive twist -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory SymmetricAlgebra
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization
universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

/-- The relative projectivization over an affine ring, at the level of
its source scheme, with its native symmetric algebra. -/
abbrev affineProjectivization := Proj (gradedPiece R M)
variable {R M} {ι : Type u}

attribute [local instance] MvPolynomial.gradedAlgebra

def coordinates (b : Module.Basis ι R M) : gradedPiece R M →+*ᵍ ProjectiveSpace.homogeneous R ι where
  __ := (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv.toRingHom
  map_mem := by
    intro n a ha
    change (SymmetricAlgebra.equivMvPolynomial b) a ∈ MvPolynomial.homogeneousSubmodule ι R n
    rw [← degree_in_frame b n]
    exact ⟨a,ha,rfl⟩

def vectors (b : Module.Basis ι R M) : ProjectiveSpace.homogeneous R ι →+*ᵍ gradedPiece R M where
  __ := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv.toRingHom
  map_mem := by
    intro n a ha
    change a ∈ MvPolynomial.homogeneousSubmodule ι R n at ha
    rw [← degree_in_frame b n] at ha
    obtain ⟨v,hv,rfl⟩ := ha
    simpa using hv

private theorem coordinates_vectors (b : Module.Basis ι R M) :
    (coordinates b).comp (vectors b) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro p; exact (SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply p

private theorem vectors_coordinates (b : Module.Basis ι R M) :
    (vectors b).comp (coordinates b) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro p; exact (SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply p

/-- A module frame identifies the true projective spectrum of its symmetric
algebra with polynomial projective space as a scheme, not just a set of points. -/
def frameIso (b : Module.Basis ι R M) : affineProjectivization R M ≅ ProjectiveSpace.scheme ι R where
  hom := Proj.map (vectors b) (ProjectiveSpace.quotient_irrelevant _ (SymmetricAlgebra.equivMvPolynomial b).symm.surjective)
  inv := Proj.map (coordinates b) (ProjectiveSpace.quotient_irrelevant _ (SymmetricAlgebra.equivMvPolynomial b).surjective)
  hom_inv_id := by simp only [← Proj.map_comp,vectors_coordinates,Proj.map_id]
  inv_hom_id := by simp only [← Proj.map_comp,coordinates_vectors,Proj.map_id]

/-- The structural inclusion into the degree zero piece. -/
def scalarZero : R →+* gradedPiece R M 0 where
  toFun r := ⟨algebraMap R (SymmetricAlgebra R M) r, by
    rw [gradedPiece,pow_zero,Submodule.mem_one]; exact ⟨r,rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' r t := Subtype.ext (map_mul _ _ _)
  map_add' r t := Subtype.ext (map_add _ _ _)

theorem scalarZero_bijective : Function.Bijective (scalarZero (R := R) (M := M)) := by
  constructor
  · intro a b h; exact (SymmetricAlgebra.algebraMap_leftInverse M).injective (congrArg Subtype.val h)
  · rintro ⟨v,hv⟩
    change v ∈ (SymmetricAlgebra.ι R M).range ^ 0 at hv
    rw [pow_zero,Submodule.mem_one] at hv
    obtain ⟨r,hr⟩ := hv; exact ⟨r,Subtype.ext hr⟩

/-- Structural map of the native symmetric-algebra Proj over an affine base. -/
def affineProjection : affineProjectivization R M ⟶ Spec (.of R) :=
  Proj.toSpecZero (gradedPiece R M) ≫ Spec.map (CommRingCat.ofHom (scalarZero (R := R) (M := M)))

/-- The positive twist on this actual projectivization does not use a chosen frame. -/
abbrev affineTwist := ProjTwist.moduleSheaf (gradedPiece R M) 1

/-- The frame comparison identifies the true positive line, not only the schemes. -/
def frameTwistIso (b : Module.Basis ι R M) :
    (Scheme.Modules.pullback (frameIso b).hom).obj (ProjectiveSpace.twistOne ι R) ≅
      affineTwist (R := R) (M := M) := by
  let f := vectors b
  let hf := ProjectiveSpace.quotient_irrelevant f (SymmetricAlgebra.equivMvPolynomial b).symm.surjective
  let a := ProjectiveSpace.coordinate ι R
  have hc : ⨆ i : ι, Proj.basicOpen (gradedPiece R M) (f (a i).val) = ⊤ := by
    change (⨆ i : ι, (Proj.map f hf) ⁻¹ᵁ ProjectiveSpace.openChart R i) = ⊤
    rw [← Scheme.Hom.preimage_iSup,ProjectiveSpace.cover R,Scheme.Hom.preimage_top]
  exact @asIso (affineProjectivization R M).Modules _ _ _ (ProjTwist.mapPullback f hf 1)
    (ProjTwist.isIso_mapPullback_of_cover f hf 1 a hc)

section
variable {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
  (a : R →+* 𝒜 0) (b : R →+* ℬ 0) (hs : ∀ r, f (a r).val = (b r).val)

include hs in
private theorem scalar_on_chart (z : A) (r : R) :
    HomogeneousLocalization.Away.map f z
      (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (a r)) =
    HomogeneousLocalization.fromZeroRingHom ℬ _ (b r) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (f (a r).val) _ = Localization.mk (b r).val _
  rw [hs]; congr 1; exact Subtype.ext (map_one _)

set_option backward.isDefEq.respectTransparency false in
include hs in
/-- Functoriality of the structural map to a common affine base when the
graded map identifies its chosen scalar maps into the true degree-zero rings. -/
theorem map_over_scalars :
    Proj.map f hf ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a)) =
    Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom b) := by
  apply (Proj.mapAffineOpenCover f hf).openCover.hom_ext
  intro z
  let w : A := z.2.val
  change Proj.awayι _ (f w) (f.2 z.2.property) z.1.property ≫
    Proj.map f hf ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a)) =
    Proj.awayι _ (f w) (f.2 z.2.property) z.1.property ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom b)
  rw [Proj.awayι_comp_map_assoc f hf z.1.property w z.2.property,Proj.awayι_toSpecZero_assoc,Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
  exact RingHom.ext fun r ↦ scalar_on_chart f a b hs w r
end

/-- An actual frame gives an isomorphism *over* the affine base. -/
theorem frameIso_projection (b : Module.Basis ι R M) :
    (frameIso b).hom ≫ ProjectiveSpace.projection ι R = affineProjection (R := R) (M := M) := by
  apply map_over_scalars
  intro r; exact (SymmetricAlgebra.equivMvPolynomial b).symm.commutes r

end TruthMines.Core.Geometry.EtaleMotives.Projectivization
