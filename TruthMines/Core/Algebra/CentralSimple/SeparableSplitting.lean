/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.FiniteSplittingDescent
public import TruthMines.Core.Algebra.BrauerGroup.BaseChange
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Finite Galois splitting fields of central simple algebras

A finite-dimensional central simple algebra over any field splits
over a finite Galois intermediate field of its actual separable
closure, without assuming the original field perfect.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct Module IntermediateField

namespace TruthMines.Core.Algebra.CentralSimple

universe u v

/-- Matrix splitting survives a further field extension, using the
adopted matrix scalar-extension equivalence. -/
private def extendSplitting {K E N : Type u} {A : Type v}
    [Field K] [Field E] [Field N] [Ring A] [Algebra K A]
    [Algebra K E] [Algebra K N] [Algebra E N] [IsScalarTower K E N]
    {n : ℕ} (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    N ⊗[K] A ≃ₐ[N] Matrix (Fin n) (Fin n) N :=
  let ex : N ⊗[K] A ≃ₐ[N] N ⊗[E] (E ⊗[K] A) :=
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid E N N).symm
      (.refl : A ≃ₐ[K] A)).trans (Algebra.TensorProduct.assoc K E N N E A)
  ex.trans ((Algebra.TensorProduct.congr (.refl : N ≃ₐ[N] N) e).trans
    ((TruthMines.Core.Algebra.BrauerGroup.matrixBaseChangeEquiv
        (K := E) (L := N) E n).trans
      (Algebra.TensorProduct.rid E N N).mapMatrix))

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- Every finite-dimensional central simple algebra has a finite
Galois splitting field contained in the native separable closure.
The splitting is a genuine matrix algebra isomorphism after scalar
extension. -/
theorem centralSimple_exists_finiteGalois_splittingField :
    ∃ E : IntermediateField K (SeparableClosure K), FiniteDimensional K E ∧
      IsGalois K E ∧ ∃ n : ℕ, n ≠ 0 ∧
        Nonempty (E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) := by
  classical
  let L := SeparableClosure K
  let C := L ⊗[K] A
  have hC := TruthMines.Core.Algebra.BrauerGroup.centralSimple_baseChange K L A
  let : Algebra.IsCentral L C := hC.1
  let : IsSimpleRing C := hC.2.1
  let : FiniteDimensional L C := hC.2.2
  obtain ⟨n,hn,⟨e⟩⟩ := centralSimple_split_of_isSepClosed L C
  obtain ⟨E,hE,⟨eE⟩⟩ := exists_finite_split_intermediateField K A L n e
  let : FiniteDimensional K E := hE
  let N := IntermediateField.normalClosure K E L
  let : Algebra E N := (IntermediateField.inclusion (IntermediateField.le_normalClosure E)).toAlgebra
  let : IsScalarTower K E N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional K N := inferInstance
  let : IsGalois K N := inferInstance
  let eN := extendSplitting (N := N) eE
  exact ⟨N,inferInstance,inferInstance,n,hn,⟨eN⟩⟩

end TruthMines.Core.Algebra.CentralSimple
