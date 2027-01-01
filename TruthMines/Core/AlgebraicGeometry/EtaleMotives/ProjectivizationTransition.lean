/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SymmetricGrading.FrameMap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivizationBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PolynomialProjectiveBaseChange

/-! # Functorial projective coordinate transitions

Semilinear restriction maps taking a frame to a frame induce genuine Cartesian
morphisms on symmetric-algebra Proj. Their values on scalars and linear
generators characterize the map independently of the chosen frame. -/

@[expose] public noncomputable section
open TruthMines.Core.Algebra.SymmetricGrading
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal SymmetricAlgebra
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {R S M N J : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] (φ : R →+* S) (b : Module.Basis J R M) (c : Module.Basis J S N)

attribute [local instance] MvPolynomial.gradedAlgebra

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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
