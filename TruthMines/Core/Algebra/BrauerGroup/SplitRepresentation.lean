/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.BaseChange
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The ground-field representation supplied by a splitting

A splitting over L acts on the standard L-vector space. Upon
restriction of scalars, the original algebra and the embedded copy
of L act in commuting fashion on the genuine ground-field vector
space; this is used to construct a full-degree Brauer representative.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module

namespace TruthMines.Core.Algebra.BrauerGroup

variable (K L V : Type*) [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]

/-- Restriction of scalars of an endomorphism, as an actual
algebra homomorphism. -/
def endRestrict : Module.End L V →ₐ[K] Module.End K V where
  toFun f := f.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' a := by apply LinearMap.ext; intro x; rfl

@[simp] theorem endRestrict_apply (f : Module.End L V) (x : V) : endRestrict K L V f x = f x := rfl

variable {K L} {A : Type*} [Ring A] [Algebra K A] {n : ℕ}

/-- The actual representation of A on the underlying K-vector space
of the standard module of its matrix splitting over L. -/
def splitRepresentation (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    A →ₐ[K] Module.End K (Fin n → L) :=
  (endRestrict K L _).comp (((e.trans Matrix.toLinAlgEquiv').toAlgHom.restrictScalars K).comp
    Algebra.TensorProduct.includeRight)

/-- Scalar multiplication by L gives its commuting action. -/
def splitScalars (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    L →ₐ[K] Module.End K (Fin n → L) :=
  (endRestrict K L _).comp (IsScalarTower.toAlgHom K L _)

/-- The extension-field action and the original algebra action commute;
this holds for arbitrary extensions, not only Galois ones. -/
theorem splitScalars_commute (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (l : L) (a : A) : Commute (splitScalars K L n l) (splitRepresentation e a) := by
  change Commute (endRestrict K L _ _) (endRestrict K L _ _)
  exact (show Commute (algebraMap L (Module.End L (Fin n → L)) l)
    ((e.trans Matrix.toLinAlgEquiv') (1 ⊗ₜ[K] a)) from Algebra.commutes _ _).map (endRestrict K L _)

end TruthMines.Core.Algebra.BrauerGroup
