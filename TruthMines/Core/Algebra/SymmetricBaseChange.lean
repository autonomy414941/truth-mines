/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Operations

/-! # Scalar extension of symmetric algebras

The algebra comparison is canonical for every module and scalar extension, without a
basis, flatness or finite generation assumption. -/

open TensorProduct SymmetricAlgebra
open scoped TensorProduct Pointwise
@[expose] public noncomputable section
namespace TruthMines.Core.Algebra.SymmetricBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
variable (R : Type u) (S : Type v) (M : Type w)
  [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M] [Module R M]
local notation "V" => S ⊗[R] M
local notation "A" => SymmetricAlgebra S V

local instance : Algebra R A := Algebra.compHom A (algebraMap R S)
local instance : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl

def scalarExtensionMap : S ⊗[R] SymmetricAlgebra R M →ₐ[S] A :=
  AlgHom.liftEquiv R S _ _ (SymmetricAlgebra.lift (((SymmetricAlgebra.ι S V).restrictScalars R).comp
    (TensorProduct.mk R S M 1)))

def scalarExtensionInv : A →ₐ[S] S ⊗[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι R M).baseChange S)

@[simp] theorem scalarExtensionMap_tmul_ι (s : S) (m : M) :
    scalarExtensionMap R S M (s ⊗ₜ[R] SymmetricAlgebra.ι R M m) =
      s • SymmetricAlgebra.ι S V (1 ⊗ₜ[R] m) := by
  simp [scalarExtensionMap]

@[simp] theorem scalarExtensionInv_ι_tmul (s : S) (m : M) :
    scalarExtensionInv R S M (SymmetricAlgebra.ι S V (s ⊗ₜ[R] m)) =
      s ⊗ₜ[R] SymmetricAlgebra.ι R M m := by
  simp [scalarExtensionInv]

/-- Extension of scalars commutes with the actual symmetric algebra. -/
def scalarExtensionEquiv : S ⊗[R] SymmetricAlgebra R M ≃ₐ[S] A :=
  AlgEquiv.ofAlgHom (scalarExtensionMap R S M) (scalarExtensionInv R S M) (by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul s m =>
      change scalarExtensionMap R S M (scalarExtensionInv R S M (ι S V (s ⊗ₜ[R] m))) = ι S V (s ⊗ₜ[R] m)
      rw [scalarExtensionInv_ι_tmul,scalarExtensionMap_tmul_ι,← map_smul]
      simp [TensorProduct.smul_tmul']) (by
    apply Algebra.TensorProduct.ext_ring
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m
    change scalarExtensionInv R S M (scalarExtensionMap R S M (1 ⊗ₜ[R] ι R M m)) = 1 ⊗ₜ[R] ι R M m
    simp)

@[simp] theorem scalarExtensionEquiv_tmul_ι (s : S) (m : M) :
    scalarExtensionEquiv R S M (s ⊗ₜ[R] ι R M m) = s • ι S V (1 ⊗ₜ[R] m) :=
  scalarExtensionMap_tmul_ι R S M s m

@[simp] theorem scalarExtensionEquiv_symm_ι_tmul (s : S) (m : M) :
    (scalarExtensionEquiv R S M).symm (ι S V (s ⊗ₜ[R] m)) = s ⊗ₜ[R] ι R M m :=
  scalarExtensionInv_ι_tmul R S M s m

/-- Scalar extension of submodules of an algebra respects their multiplicative powers; no
flatness is needed since scalar extension here means the image, not an injectivity assertion. -/
theorem submodule_baseChange_pow {B : Type*} [Semiring B] [Algebra R B] (p : Submodule R B) (n : ℕ) :
    (p^n).baseChange S = (p.baseChange S)^n := by
  let f : B →ₐ[R] S ⊗[R] B := Algebra.TensorProduct.includeRight
  have eq : p.baseChange S = Submodule.span S (f '' (p : Set B)) := by
    calc
      _ = (Submodule.span R (p : Set B)).baseChange S :=
        congrArg (Submodule.baseChange S) (Submodule.span_eq p).symm
      _ = _ := Submodule.baseChange_span S (p : Set B)
  rw [p.pow_eq_span_pow_set,Submodule.baseChange_span,eq,Submodule.span_pow]
  change Submodule.span S (f '' ((p : Set B)^n)) = _
  exact congrArg (Submodule.span S) (Set.image_pow f (p : Set B) n)

/-- The comparison takes base-changed degree one onto the genuine range of the universal
linear inclusion of the scalar-extended module. -/
theorem scalarExtensionEquiv_linearRange :
    ((ι R M).range.baseChange S).map (scalarExtensionEquiv R S M).toLinearMap = (ι S V).range := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,Submodule.baseChange_eq_span,Submodule.span_le]
    rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
    refine ⟨1 ⊗ₜ[R] m,?_⟩
    change ι S V (1 ⊗ₜ[R] m) = scalarExtensionEquiv R S M (1 ⊗ₜ[R] ι R M m)
    simp
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul s m =>
      refine ⟨s ⊗ₜ[R] ι R M m,Submodule.tmul_mem_baseChange_of_mem s ⟨m,rfl⟩,?_⟩
      change scalarExtensionEquiv R S M (s ⊗ₜ[R] ι R M m) = ι S V (s ⊗ₜ[R] m)
      rw [scalarExtensionEquiv_tmul_ι,← map_smul]
      simp [TensorProduct.smul_tmul']

/-- For every degree n, powers of the linear generators (the intrinsic homogeneous pieces)
are taken to the corresponding piece over the new coefficient ring. -/
theorem scalarExtensionEquiv_gradedPiece (n : ℕ) :
    (((ι R M).range^n).baseChange S).map (scalarExtensionEquiv R S M).toLinearMap =
      (ι S V).range^n := by
  rw [submodule_baseChange_pow R S]
  calc
    _ = (((ι R M).range.baseChange S).map (scalarExtensionEquiv R S M).toLinearMap)^n :=
      Submodule.map_pow _ (scalarExtensionEquiv R S M).toAlgHom n
    _ = _ := congrArg (fun p : Submodule S A ↦ p^n) (scalarExtensionEquiv_linearRange R S M)


end TruthMines.Core.Algebra.SymmetricBaseChange
