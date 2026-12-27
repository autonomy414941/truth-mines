/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SymmetricGrading
public import Mathlib.RingTheory.GradedAlgebra.RingHom

/-! # The symmetric algebra as a graded functor on semilinear maps

Scalars may change and neither module needs a basis. A map is determined on
coefficients and degree-one generators. This is the common map underlying
quotients of vector bundles, their projectivizations and affine restrictions. -/

@[expose] public noncomputable section
open SymmetricAlgebra
namespace TruthMines.Core.Algebra.SymmetricGrading
universe u
variable {R S M N : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- Change coefficients and generators by the given semilinear map.
The target is viewed as an algebra over the source ring by composition. -/
def semilinearRing (φ : R →+* S) (l : M →ₛₗ[φ] N) :
    SymmetricAlgebra R M →+* SymmetricAlgebra S N := by
  letI : Algebra R (SymmetricAlgebra S N) := ((algebraMap S _).comp φ).toAlgebra
  let v : M →ₗ[R] SymmetricAlgebra S N :=
    { toFun := fun m ↦ ι S N (l m)
      map_add' := fun a b ↦ by simp
      map_smul' := fun r m ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply, Algebra.smul_def]
        rfl }
  exact (SymmetricAlgebra.lift v).toRingHom

private theorem semilinearRing_generator (φ : R →+* S) (l : M →ₛₗ[φ] N) (m : M) :
    semilinearRing φ l (ι R M m) = ι S N (l m) := by
  unfold semilinearRing
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SymmetricAlgebra.lift_ι_apply]
  rfl

private theorem semilinearRing_scalar (φ : R →+* S) (l : M →ₛₗ[φ] N) (r : R) :
    semilinearRing φ l (algebraMap R _ r) = algebraMap S _ (φ r) := by
  unfold semilinearRing
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

/-- The degree-preserving map on symmetric algebras induced by a semilinear map. -/
def linearGraded {φ : R →+* S} (l : M →ₛₗ[φ] N) :
    gradedPiece R M →+*ᵍ gradedPiece S N where
  __ := semilinearRing φ l
  map_mem := by
    intro n x hx
    change x ∈ (ι R M).range ^ n at hx
    change semilinearRing φ l x ∈ (ι S N).range ^ n
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [semilinearRing_scalar]
      exact Submodule.algebraMap_mem _
    | add a b t ha hb ih jh =>
      rw [map_add]; exact add_mem ih jh
    | mem_mul a ha n b hb ih =>
      obtain ⟨v,rfl⟩ := ha
      rw [map_mul,semilinearRing_generator,pow_succ']
      exact Submodule.mul_mem_mul ⟨l v,rfl⟩ ih

@[simp] theorem linearGraded_generator {φ : R →+* S} (l : M →ₛₗ[φ] N) (v : M) :
    linearGraded l (ι R M v) = ι S N (l v) := semilinearRing_generator φ l v

@[simp] theorem linearGraded_scalar {φ : R →+* S} (l : M →ₛₗ[φ] N) (r : R) :
    linearGraded l (algebraMap R _ r) = algebraMap S _ (φ r) := semilinearRing_scalar φ l r

/-- Graded ring homomorphisms from a symmetric algebra agree if they agree on
scalars and degree-one vectors; the two coefficient rings need not coincide. -/
theorem gradedHom_ext {a b : gradedPiece R M →+*ᵍ gradedPiece S N}
    (h₀ : ∀ r : R, a (algebraMap R _ r) = b (algebraMap R _ r))
    (h₁ : ∀ m : M, a (ι R M m) = b (ι R M m)) : a = b := by
  apply DFunLike.ext
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact h₀ r
  | ι m => exact h₁ m
  | mul _ _ l r => simp only [map_mul, l, r]
  | add _ _ l r => simp only [map_add, l, r]

theorem linearGraded_id :
    linearGraded (LinearMap.id : M →ₗ[R] M) = GradedRingHom.id _ := by
  apply gradedHom_ext <;> intro x
  · exact linearGraded_scalar ..
  · exact linearGraded_generator ..

variable {T P : Type u} [CommRing T] [AddCommGroup P] [Module T P]
theorem linearGraded_comp {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T}
    [RingHomCompTriple φ ψ χ] (g : N →ₛₗ[ψ] P) (f : M →ₛₗ[φ] N) :
    (linearGraded g).comp (linearGraded f) = linearGraded (g.comp f : M →ₛₗ[χ] P) := by
  apply gradedHom_ext <;> intro x
  · change linearGraded g (linearGraded f (algebraMap R _ x)) = linearGraded _ _
    rw [linearGraded_scalar,linearGraded_scalar,linearGraded_scalar]
    exact congrArg (algebraMap T _) RingHomCompTriple.comp_apply
  · change linearGraded g (linearGraded f (ι R M x)) = linearGraded _ _
    rw [linearGraded_generator,linearGraded_generator,linearGraded_generator]; rfl

theorem linearGraded_surjective {L : Type u} [AddCommGroup L] [Module R L] (f : M →ₗ[R] L) (hf : Function.Surjective f) :
    Function.Surjective (linearGraded f) := by
  intro z
  induction z using SymmetricAlgebra.induction with
  | algebraMap a => exact ⟨algebraMap R _ a,linearGraded_scalar _ a⟩
  | ι x => obtain ⟨v,rfl⟩ := hf x; exact ⟨ι R M v,linearGraded_generator _ v⟩
  | mul a b ha hb => obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb; exact ⟨x*y,map_mul _ _ _⟩
  | add a b ha hb => obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb; exact ⟨x+y,map_add _ _ _⟩

end TruthMines.Core.Algebra.SymmetricGrading
