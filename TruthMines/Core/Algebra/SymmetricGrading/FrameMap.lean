/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SymmetricGrading.LinearMap

/-! # Graded coordinate change in symmetric algebras
Both the affine spectrum of a vector bundle and its projective spectrum use
the same restriction on scalar and linear generators. Nothing here uses
schemes, projective spectra, or twisting sheaves. -/

@[expose] public noncomputable section
open SymmetricAlgebra
namespace TruthMines.Core.Algebra.SymmetricGrading
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

section Polynomial
variable (ι : Type u) {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
/-- Change of polynomial coefficients, with its actual homogeneous grading. -/
def polynomialCoefficients : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule ι S where
  __ := MvPolynomial.map φ
  map_mem := fun {_ _} ha ↦ MvPolynomial.IsHomogeneous.map ha φ

@[simp] theorem polynomialCoefficients_X (i : ι) : polynomialCoefficients ι φ (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ _

end Polynomial

section Coordinates
variable {R M ι : Type u} [CommRing R] [AddCommGroup M] [Module R M]
def frameCoordinates (b : Module.Basis ι R M) : gradedPiece R M →+*ᵍ MvPolynomial.homogeneousSubmodule ι R where
  __ := (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv.toRingHom
  map_mem := by
    intro n a ha
    change (SymmetricAlgebra.equivMvPolynomial b) a ∈ MvPolynomial.homogeneousSubmodule ι R n
    rw [← degree_in_frame b n]
    exact ⟨a,ha,rfl⟩

def frameVectors (b : Module.Basis ι R M) : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ gradedPiece R M where
  __ := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv.toRingHom
  map_mem := by
    intro n a ha
    change a ∈ MvPolynomial.homogeneousSubmodule ι R n at ha
    rw [← degree_in_frame b n] at ha
    obtain ⟨v,hv,rfl⟩ := ha
    simpa using hv

end Coordinates

variable {R S M N J : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] (φ : R →+* S) (b : Module.Basis J R M) (c : Module.Basis J S N)
/-- Coordinate description of the map on the two actual symmetric algebras. -/
def framedGraded : gradedPiece R M →+*ᵍ gradedPiece S N :=
  (frameVectors c).comp ((polynomialCoefficients J φ).comp (frameCoordinates b))

@[simp] theorem framedGraded_basis (i : J) :
    framedGraded φ b c (ι R M (b i)) = ι S N (c i) := by
  change (SymmetricAlgebra.equivMvPolynomial c).symm
    (polynomialCoefficients J φ (SymmetricAlgebra.equivMvPolynomial b (ι R M (b i)))) = _
  rw [equivMvPolynomial_ι_apply,polynomialCoefficients_X,equivMvPolynomial_symm_X]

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

/-- The coordinate formula computes the intrinsic functor on the given semilinear map. -/
theorem linearGraded_eq_framed (l : M →ₛₗ[φ] N) (hl : ∀ j, l (b j) = c j) :
    linearGraded l = framedGraded φ b c := by
  apply gradedHom_ext <;> intro x
  · rw [linearGraded_scalar, framedGraded_scalar]
  · rw [linearGraded_generator, framedGraded_generator φ b c l hl]

end TruthMines.Core.Algebra.SymmetricGrading
