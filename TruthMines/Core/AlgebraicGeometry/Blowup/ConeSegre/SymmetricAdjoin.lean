/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Algebra.SymmetricGrading
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Adding the trivial conormal direction in projective completion

This is the symmetric algebra on M ⊕ R, with the specified extra direction
sent to the polynomial coordinate S; no choice of basis or splitting of M
is required. -/
@[expose] public noncomputable section
open Polynomial SymmetricAlgebra
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
local notation "A" => SymmetricAlgebra R M
local notation "B" => SymmetricAlgebra R (M × R)

def extendedLinear : (M × R) →ₗ[R] A[X] where
  toFun v := C (ι R M v.1) + (v.2 • (X : A[X]))
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel
  map_smul' a v := by
    change C (ι R M (a • v.1)) + (a • v.2) • (X : A[X]) =
      a • (C (ι R M v.1) + v.2 • (X : A[X]))
    simp [Algebra.smul_def, mul_add, map_mul, mul_assoc]

def adjoinForward : B →ₐ[R] A[X] := SymmetricAlgebra.lift (extendedLinear R M)
def intoAugmented : A →ₐ[R] B :=
  SymmetricAlgebra.lift ((ι R (M × R)).comp (LinearMap.inl R M R))
def adjoinBackward : A[X] →ₐ[R] B :=
  Polynomial.aevalTower (intoAugmented R M) (ι R (M × R) (0, 1))

theorem adjoinBackward_forward :
    (adjoinBackward R M).comp (adjoinForward R M) = AlgHom.id R B := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro v
  change adjoinBackward R M (adjoinForward R M (ι R (M × R) v)) = _
  rw [adjoinForward,SymmetricAlgebra.lift_ι_apply]
  obtain ⟨m,r⟩ := v
  change adjoinBackward R M (C (ι R M m) + r • (X : A[X])) = _
  rw [map_add,map_smul]
  simp only [adjoinBackward,Polynomial.aevalTower_C,Polynomial.aevalTower_X,
    intoAugmented,SymmetricAlgebra.lift_ι_apply,LinearMap.comp_apply,LinearMap.inl_apply]
  change ι R (M × R) (m,0) + r • ι R (M × R) (0,1) = _
  rw [←map_smul,←map_add]
  simp

theorem adjoinForward_backward :
    (adjoinForward R M).comp (adjoinBackward R M) = AlgHom.id R A[X] := by
  apply AlgHom.toRingHom_injective
  apply Polynomial.ringHom_ext
  · intro a
    have h : ((adjoinForward R M).comp (intoAugmented R M)) = Polynomial.CAlgHom := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro m
      change adjoinForward R M (intoAugmented R M (ι R M m)) = C (ι R M m)
      rw [intoAugmented,SymmetricAlgebra.lift_ι_apply]
      change adjoinForward R M (ι R (M × R) (m,0)) = _
      rw [adjoinForward,SymmetricAlgebra.lift_ι_apply]
      change C (ι R M m) + (0:R) • X = _
      rw [zero_smul,add_zero]
    change adjoinForward R M (adjoinBackward R M (C a)) = C a
    rw [adjoinBackward,Polynomial.aevalTower_C]
    exact DFunLike.congr_fun h a
  · change adjoinForward R M (adjoinBackward R M X) = X
    rw [adjoinBackward,Polynomial.aevalTower_X,
      adjoinForward,SymmetricAlgebra.lift_ι_apply]
    change C (ι R M 0) + (1:R) • X = X
    rw [map_zero,map_zero,one_smul,zero_add]

/-- Canonical, basis-free polynomial splitting with the actual extra variable. -/
def augmentedSymmetricEquiv : B ≃ₐ[R] A[X] :=
  AlgEquiv.ofAlgHom (adjoinForward R M) (adjoinBackward R M)
    (adjoinForward_backward R M) (adjoinBackward_forward R M)

theorem augmentedSymmetricEquiv_generator (m : M) (r : R) :
    augmentedSymmetricEquiv R M (ι R (M × R) (m,r)) = C (ι R M m) + r • X :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- The augmented generator after any change of coefficient ring. -/
theorem map_augmented_generator {D : Type u} [CommRing D] (f : A →+* D) (v : M × R) :
    (augmentedSymmetricEquiv R M (ι R (M × R) v)).map f =
      C (f (ι R M v.1)) + C (f (algebraMap R A v.2)) * Polynomial.X := by
  obtain ⟨m,r⟩ := v
  rw [augmentedSymmetricEquiv_generator,Algebra.smul_def,Polynomial.algebraMap_apply,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X]

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
