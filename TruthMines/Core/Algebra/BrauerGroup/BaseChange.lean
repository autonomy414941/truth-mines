/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.Group
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Scalar extension of the Brauer group

The native finite-dimensional central simple condition survives any
field extension. Together with compatibility of matrix stabilization and
tensor products, this gives the canonical field-extension homomorphism
of the genuine Brauer groups.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct MulOpposite Module

namespace TruthMines.Core.Algebra.BrauerGroup

section CentralSimple

variable (K L A : Type*) [Field K] [Field L] [Algebra K L]
  [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- Scalar extension to an arbitrary field preserves the actual
Azumaya enveloping representation. -/
theorem centralSimple_baseChange_mulLeftRight_surjective :
    Function.Surjective (AlgHom.mulLeftRight L (L ⊗[K] A)) := by
  classical
  let C := L ⊗[K] A
  let j := TensorProduct.isBaseChange (R := K) (S := L) (M := A)
  let P : Submodule L (Module.End L C) :=
    LinearMap.range (AlgHom.mulLeftRight L C).toLinearMap
  have hbase (f : Module.End K A) : j.endHom f ∈ P := by
    obtain ⟨r,hr⟩ := centralSimple_mulLeftRight_surjective K A f
    rw [← hr]
    clear hr f
    induction r using TensorProduct.inductionOn with
    | add r s er es => simpa only [map_add] using P.add_mem er es
    | tmul a b =>
      refine ⟨((1 : L) ⊗ₜ[K] a) ⊗ₜ[L] op ((1 : L) ⊗ₜ[K] unop b), ?_⟩
      change AlgHom.mulLeftRight L C _ = j.endHom (AlgHom.mulLeftRight K A (a ⊗ₜ[K] b))
      apply j.algHom_ext
      intro x
      rw [IsBaseChange.endHom_comp_apply]
      change AlgHom.mulLeftRight L (L ⊗[K] A) _ ((1 : L) ⊗ₜ[K] x) = _
      rw [AlgHom.mulLeftRight_apply, unop_op, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp
  intro f
  have hf : f ∈ P := by
    refine j.end.inductionOn f hbase (fun l x hx => P.smul_mem l hx) ?_
    exact fun x y hx hy => P.add_mem hx hy
  exact hf

/-- A central simple algebra remains central simple after arbitrary
field extension, without any finite-degree assumption. -/
theorem centralSimple_baseChange :
    Algebra.IsCentral L (L ⊗[K] A) ∧ IsSimpleRing (L ⊗[K] A) ∧
      FiniteDimensional L (L ⊗[K] A) := by
  let C := L ⊗[K] A
  have hs := centralSimple_baseChange_mulLeftRight_surjective K L A
  have hd : Module.finrank L (C ⊗[L] Cᵐᵒᵖ) =
      Module.finrank L (Module.End L C) := by
    rw [Module.finrank_tensorProduct,Module.finrank_linearMap,
      ← (MulOpposite.opLinearEquiv L (M := C)).finrank_eq]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (AlgHom.mulLeftRight L C).toLinearMap)).2 hs
  let : Nontrivial C := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    K L A (FaithfulSMul.algebraMap_injective K A)
  let : FaithfulSMul L C := inferInstance
  let : IsAzumaya L C := { bij := ⟨hi,hs⟩ }
  exact (azumaya_iff_centralSimple L C).1 inferInstance

end CentralSimple

universe u
variable {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L]

/-- Scalar extension of the native finite dimensional central simple algebra. -/
def baseChangeCSA (A : CSA.{u,u} K) : CSA.{u,u} L where
  toAlgCat := AlgCat.of L (L ⊗[K] A)
  isCentral := (centralSimple_baseChange K L A).1
  isSimple := (centralSimple_baseChange K L A).2.1
  fin_dim := (centralSimple_baseChange K L A).2.2

/-- Matrix stabilization commutes with scalar extension. -/
def matrixBaseChangeEquiv (A : Type u) [Ring A] [Algebra K A] (n : ℕ) :
    L ⊗[K] Matrix (Fin n) (Fin n) A ≃ₐ[L] Matrix (Fin n) (Fin n) (L ⊗[K] A) := by
  let e₁ : L ⊗[K] Matrix (Fin n) (Fin n) A ≃ₐ[L]
      (L ⊗[K] A) ⊗[K] Matrix (Fin n) (Fin n) K :=
    (Algebra.TensorProduct.congr (.refl : L ≃ₐ[L] L)
      (matrixEquivTensor (Fin n) K A)).trans
        (Algebra.TensorProduct.assoc K K L L A (Matrix (Fin n) (Fin n) K)).symm
  let e₂ := (matrixEquivTensor (Fin n) K (L ⊗[K] A)).symm
  refine e₁.trans (AlgEquiv.ofRingEquiv (f := e₂.toRingEquiv) ?_)
  intro l
  change e₂ ((l ⊗ₜ[K] (1 : A)) ⊗ₜ[K] (1 : Matrix (Fin n) (Fin n) K)) = _
  rw [matrixEquivTensor_apply_symm]
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.algebraMap_eq_diagonal]
  ext i j
  change ((l ⊗ₜ[K] (1 : A)) • (1 : Matrix (Fin n) (Fin n) (L ⊗[K] A))) i j =
    Matrix.diagonal (fun _ : Fin n => l ⊗ₜ[K] (1 : A)) i j
  by_cases h : i = j
  · subst j
    simp [Matrix.smul_apply]
  · simp [Matrix.smul_apply, h]

/-- The actual tensor product of two scalar extensions is the scalar
extension of the tensor product. -/
def tensorBaseChangeEquiv (A B : CSA.{u,u} K) :
    (baseChangeCSA (L := L) A ⊗[L] baseChangeCSA (L := L) B) ≃ₐ[L]
       baseChangeCSA (L := L) (tensorCSA A B) :=
  (Algebra.TensorProduct.tensorTensorTensorComm K K L L L A L B).trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.lid L L)
      (.refl : (A ⊗[K] B) ≃ₐ[K] (A ⊗[K] B)))

theorem baseChangeCSA_respects {A B : CSA.{u,u} K} (h : IsBrauerEquivalent A B) :
    IsBrauerEquivalent (baseChangeCSA (L := L) A) (baseChangeCSA (L := L) B) := by
  obtain ⟨m,n,hm,hn,⟨e⟩⟩ := h
  exact ⟨m,n,hm,hn,⟨(matrixBaseChangeEquiv (K := K) (L := L) A m).symm.trans
    ((Algebra.TensorProduct.congr (.refl : L ≃ₐ[L] L) e).trans
      (matrixBaseChangeEquiv (K := K) (L := L) B n))⟩⟩

/-- The natural homomorphism of Brauer groups of an arbitrary field
extension, induced by scalar extension of representatives. -/
def brauerBaseChange : _root_.BrauerGroup.{u,u} K →* _root_.BrauerGroup.{u,u} L where
  toFun := Quotient.map (baseChangeCSA (L := L)) (fun _ _ h => baseChangeCSA_respects h)
  map_one' := by
    change (Quotient.mk _ (baseChangeCSA (L := L) (fieldCSA K)) :
      _root_.BrauerGroup.{u,u} L) = Quotient.mk _ (fieldCSA L)
    exact Quotient.sound (brauerEquivalent_of_algEquiv (Algebra.TensorProduct.rid K L L))
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro A B
    apply Quotient.sound
    exact brauerEquivalent_of_algEquiv (tensorBaseChangeEquiv (L := L) A B).symm

@[simp]
theorem brauerBaseChange_class (A : CSA.{u,u} K) :
    brauerBaseChange (K := K) (L := L) (Quotient.mk _ A) =
      Quotient.mk _ (baseChangeCSA (L := L) A) := rfl

@[simp]
theorem brauerBaseChange_id : (brauerBaseChange (K := K) (L := K)) =
    MonoidHom.id (_root_.BrauerGroup.{u,u} K) := by
  ext x
  refine Quotient.inductionOn x ?_
  intro A
  exact Quotient.sound (brauerEquivalent_of_algEquiv (Algebra.TensorProduct.lid K A))

theorem brauerBaseChange_comp [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    (brauerBaseChange (K := L) (L := M)).comp (brauerBaseChange (K := K) (L := L)) =
      brauerBaseChange (K := K) (L := M) := by
  ext x
  refine Quotient.inductionOn x ?_
  intro A
  let e : (M ⊗[L] (L ⊗[K] A)) ≃ₐ[M] M ⊗[K] A :=
    (Algebra.TensorProduct.assoc K L M M L A).symm.trans
      (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid L M M) (.refl : A ≃ₐ[K] A))
  exact Quotient.sound (brauerEquivalent_of_algEquiv e)

/-- The native Brauer group of an algebraically closed field is trivial. -/
theorem brauerGroup_subsingleton_of_isAlgClosed [IsAlgClosed K] :
    Subsingleton (_root_.BrauerGroup.{u,u} K) := by
  have hs (x : _root_.BrauerGroup.{u,u} K) : x = 1 := by
    refine Quotient.inductionOn x ?_
    intro A
    obtain ⟨n,hn,⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K A
    apply Quotient.sound
    let e1 : Matrix (Fin 1) (Fin 1) A ≃ₐ[K] A :=
      AlgEquiv.ofLinearEquiv Matrix.uniqueLinearEquiv
        (by change (1 : Matrix (Fin 1) (Fin 1) A) 0 0 = 1; simp)
        (by
          intro X Y
          change (X * Y) 0 0 = X 0 0 * Y 0 0
          rw [Matrix.mul_apply,Fin.sum_univ_one])
    exact ⟨1,n,one_ne_zero,hn.out,⟨e1.trans e⟩⟩
  exact ⟨fun x y => (hs x).trans (hs y).symm⟩

/-- Every finite central simple algebra has square dimension over its
center, by scalar extension to the algebraic closure. -/
theorem centralSimple_finrank_square (A : CSA.{u,u} K) :
    ∃ n : ℕ, n ≠ 0 ∧ Module.finrank K A = n ^ 2 := by
  let B := baseChangeCSA (L := AlgebraicClosure K) A
  obtain ⟨n,hn,⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed (AlgebraicClosure K) B
  refine ⟨n,hn.out,?_⟩
  have he := e.toLinearEquiv.finrank_eq
  change Module.finrank (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] A) = _ at he
  rw [Module.finrank_baseChange, Module.finrank_matrix] at he
  simpa [pow_two] using he

end TruthMines.Core.Algebra.BrauerGroup
