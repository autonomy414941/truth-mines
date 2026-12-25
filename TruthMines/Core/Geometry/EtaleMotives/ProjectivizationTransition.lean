/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectivizationBaseChange
public import TruthMines.Core.Geometry.EtaleMotives.PolynomialProjectiveBaseChange

/-! # Functorial projective coordinate transitions

Semilinear restriction maps taking a frame to a frame induce genuine Cartesian
morphisms on symmetric-algebra Proj. Their values on scalars and linear
generators characterize the map independently of the chosen frame. -/

@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal SymmetricAlgebra
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization
universe u
variable {R S M N J : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] (φ : R →+* S) (b : Module.Basis J R M) (c : Module.Basis J S N)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coordinate description of the map on the two actual symmetric algebras. -/
def framedGraded : gradedPiece R M →+*ᵍ gradedPiece S N :=
  (vectors c).comp ((ProjectiveSpace.coefficients J φ).comp (coordinates b))

@[simp] theorem framedGraded_basis (i : J) :
    framedGraded φ b c (ι R M (b i)) = ι S N (c i) := by
  change (SymmetricAlgebra.equivMvPolynomial c).symm
    (ProjectiveSpace.coefficients J φ (SymmetricAlgebra.equivMvPolynomial b (ι R M (b i)))) = _
  rw [equivMvPolynomial_ι_apply,ProjectiveSpace.coefficients_X,equivMvPolynomial_symm_X]

@[simp] theorem framedGraded_scalar (r : R) :
    framedGraded φ b c (algebraMap R _ r) = algebraMap S (SymmetricAlgebra S N) (φ r) := by
  change (SymmetricAlgebra.equivMvPolynomial c).symm
    (MvPolynomial.map φ (SymmetricAlgebra.equivMvPolynomial b (algebraMap R _ r))) = _
  rw [AlgEquiv.commutes]
  change (SymmetricAlgebra.equivMvPolynomial c).symm (MvPolynomial.map φ (MvPolynomial.C r)) = _
  rw [MvPolynomial.map_C]; exact (SymmetricAlgebra.equivMvPolynomial c).symm.commutes _

/-- In coordinates the morphism sends each generator according to the prescribed
semilinear map; in particular the calculation is independent of both bases. -/
theorem framedGraded_generator (l : M →ₛₗ[φ] N) (e : ∀ i, l (b i) = c i) (m : M) :
    framedGraded φ b c (ι R M m) = ι S N (l m) := by
  let g : M →ₛₗ[φ] SymmetricAlgebra S N :=
    { toFun m := framedGraded φ b c (ι R M m)
      map_add' x y := by simp
      map_smul' r x := by simp [Algebra.smul_def] }
  have H : g = (ι S N).comp l := b.ext fun i ↦ by simp [g,e]
  exact DFunLike.congr_fun H m

theorem framedGraded_irrelevant :
    irrelevant (gradedPiece S N) ≤ (irrelevant (gradedPiece R M)).map (framedGraded φ b c) :=
  irrelevant_le_map_comp (irrelevant_le_map_comp
    (ProjectiveSpace.quotient_irrelevant _ (SymmetricAlgebra.equivMvPolynomial b).surjective)
    (ProjectiveSpace.coefficients_irrelevant J φ))
    (ProjectiveSpace.quotient_irrelevant _ (SymmetricAlgebra.equivMvPolynomial c).symm.surjective)

/-- Actual projectivization morphism, functorial by symmetric algebra generators. -/
def framedMap : affineProjectivization S N ⟶ affineProjectivization R M :=
  Proj.map (framedGraded φ b c) (framedGraded_irrelevant φ b c)

theorem framedMap_eq : framedMap φ b c = (frameIso c).hom ≫
    ProjectiveSpace.coefficientsMap J φ ≫ (frameIso b).inv := by
  unfold framedMap framedGraded
  rw [Proj.map_comp,Proj.map_comp]
  rfl
  exact irrelevant_le_map_comp
    (ProjectiveSpace.quotient_irrelevant _ (SymmetricAlgebra.equivMvPolynomial b).surjective)
    (ProjectiveSpace.coefficients_irrelevant J φ)

theorem framedMap_cartesian [Fintype J] :
    IsPullback (framedMap φ b c) (affineProjection (R := S) (M := N))
      (affineProjection (R := R) (M := M)) (Spec.map (CommRingCat.ofHom φ)) := by
  classical
  apply (ProjectiveSpace.coefficientsCartesian (ι := J) φ).of_iso'
    (frameIso c) (frameIso b) (.refl _) (.refl _)
  · simp [framedMap_eq]
  · simpa using frameIso_projection c
  · simp [frameIso_projection]
  · simp

end TruthMines.Core.Geometry.EtaleMotives.Projectivization
