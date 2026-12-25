/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.AzumayaTensor
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Data.Quot

/-!
# The Brauer group of a field

The genuine Mathlib Brauer quotient of finite-dimensional central simple
algebras has its canonical commutative group structure: tensor product,
the base field, and the opposite algebra. The operations descend through
the existing matrix-stabilization relation.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct MulOpposite

namespace TruthMines.Core.Algebra.BrauerGroup

universe u

variable {K : Type u} [Field K]

theorem central_opposite (A : Type u) [Ring A] [Algebra K A] [Algebra.IsCentral K A] :
    Algebra.IsCentral K Aᵐᵒᵖ where
  out := by
    intro x hx
    have hy : unop x ∈ Subalgebra.center K A := by
      apply (Subalgebra.mem_center_iff).2
      intro y
      exact (congrArg unop ((Subalgebra.mem_center_iff).1 hx (op y))).symm
    have hb : unop x ∈ (⊥ : Subalgebra K A) := Algebra.IsCentral.out hy
    change unop x ∈ Set.range (algebraMap K A) at hb
    obtain ⟨r,hr⟩ := hb
    change x ∈ Set.range (algebraMap K Aᵐᵒᵖ)
    refine ⟨r,unop_injective ?_⟩
    exact hr

/-- The field itself as a central simple algebra. -/
def fieldCSA (K : Type u) [Field K] : CSA.{u,u} K where
  toAlgCat := AlgCat.of K K
  isCentral := inferInstance
  isSimple := inferInstance
  fin_dim := inferInstance

/-- The genuine tensor product of two native central simple algebras. -/
def tensorCSA (A B : CSA.{u,u} K) : CSA.{u,u} K where
  toAlgCat := AlgCat.of K (A ⊗[K] B)
  isCentral := (centralSimple_tensorProduct K A B).1
  isSimple := (centralSimple_tensorProduct K A B).2.1
  fin_dim := (centralSimple_tensorProduct K A B).2.2

/-- The genuine opposite of a native central simple algebra. -/
def oppositeCSA (A : CSA.{u,u} K) : CSA.{u,u} K where
  toAlgCat := AlgCat.of K Aᵐᵒᵖ
  isCentral := central_opposite A
  isSimple := inferInstance
  fin_dim := inferInstance

theorem brauerEquivalent_of_algEquiv {A B : CSA.{u,u} K} (e : A ≃ₐ[K] B) :
    IsBrauerEquivalent A B :=
  ⟨1,1,one_ne_zero,one_ne_zero,⟨e.mapMatrix⟩⟩

/-- Matrix stabilization of tensor products, via the native Kronecker
algebra equivalence. -/
def matrixTensorCSAEquiv (A B : CSA.{u,u} K) (m n : ℕ) :
    Matrix (Fin m) (Fin m) A ⊗[K] Matrix (Fin n) (Fin n) B
      ≃ₐ[K] Matrix (Fin (m*n)) (Fin (m*n)) (tensorCSA A B) :=
  (Matrix.kroneckerTMulAlgEquiv (Fin m) (Fin n) K K A B).trans
    (Matrix.reindexAlgEquiv K (A ⊗[K] B) finProdFinEquiv)

theorem tensorCSA_respects {A A' B B' : CSA.{u,u} K}
    (hA : IsBrauerEquivalent A A') (hB : IsBrauerEquivalent B B') :
    IsBrauerEquivalent (tensorCSA A B) (tensorCSA A' B') := by
  obtain ⟨m,m',hm,hm',⟨eA⟩⟩ := hA
  obtain ⟨n,n',hn,hn',⟨eB⟩⟩ := hB
  exact ⟨m*n,m'*n',mul_ne_zero hm hn,mul_ne_zero hm' hn',
    ⟨(matrixTensorCSAEquiv A B m n).symm.trans
      ((Algebra.TensorProduct.congr eA eB).trans (matrixTensorCSAEquiv A' B' m' n'))⟩⟩

theorem oppositeCSA_respects {A B : CSA.{u,u} K} (h : IsBrauerEquivalent A B) :
    IsBrauerEquivalent (oppositeCSA A) (oppositeCSA B) := by
  obtain ⟨m,n,hm,hn,⟨e⟩⟩ := h
  exact ⟨m,n,hm,hn,⟨AlgEquiv.mopMatrix.trans (e.op.trans AlgEquiv.mopMatrix.symm)⟩⟩

/-- The opposite algebra is the inverse class, via the native
enveloping map onto endomorphisms. -/
theorem oppositeTensorCSA_equivalent_field (A : CSA.{u,u} K) :
    IsBrauerEquivalent (tensorCSA (oppositeCSA A) A) (fieldCSA K) := by
  let d := Module.finrank K A
  have hd : d ≠ 0 := ne_of_gt (Module.finrank_pos (R := K) (M := A))
  let e : (Aᵐᵒᵖ ⊗[K] A) ≃ₐ[K] Matrix (Fin d) (Fin d) K :=
    (Algebra.TensorProduct.comm K Aᵐᵒᵖ A).trans
      ((AlgEquiv.ofBijective (AlgHom.mulLeftRight K A)
        (centralSimple_mulLeftRight_bijective K A)).trans
        (LinearMap.toMatrixAlgEquiv (Module.finBasis K A)))
  let e1 : Matrix (Fin 1) (Fin 1) (Aᵐᵒᵖ ⊗[K] A) ≃ₐ[K] (Aᵐᵒᵖ ⊗[K] A) :=
    AlgEquiv.ofLinearEquiv Matrix.uniqueLinearEquiv
      (by change (1 : Matrix (Fin 1) (Fin 1) (Aᵐᵒᵖ ⊗[K] A)) 0 0 = 1; simp)
      (by
        intro M N
        change (M*N) 0 0 = M 0 0 * N 0 0
        rw [Matrix.mul_apply,Fin.sum_univ_one])
  exact ⟨1,d,one_ne_zero,hd,⟨e1.trans e⟩⟩

/-- The class of the field in the genuine Mathlib Brauer quotient. -/
def brauerOne (K : Type u) [Field K] : _root_.BrauerGroup.{u,u} K :=
  Quotient.mk _ (fieldCSA K)

/-- Tensor product descends to the native Brauer quotient. -/
def brauerMul : _root_.BrauerGroup.{u,u} K → _root_.BrauerGroup.{u,u} K →
    _root_.BrauerGroup.{u,u} K :=
  Quotient.map₂ tensorCSA (fun _ _ h₁ _ _ h₂ => tensorCSA_respects h₁ h₂)

/-- The opposite algebra descends to the native Brauer quotient. -/
def brauerInv : _root_.BrauerGroup.{u,u} K → _root_.BrauerGroup.{u,u} K :=
  Quotient.map oppositeCSA (fun _ _ h => oppositeCSA_respects h)

/-- The actual Mathlib Brauer quotient is a commutative group under
tensor product, with the field as unit and opposite as inverse. -/
instance brauerCommGroup : CommGroup (_root_.BrauerGroup.{u,u} K) where
  one := brauerOne K
  mul := brauerMul
  inv := brauerInv
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro A B C
    apply Quotient.sound
    exact brauerEquivalent_of_algEquiv (Algebra.TensorProduct.assoc K K K A B C)
  one_mul x := by
    refine Quotient.inductionOn x ?_
    intro A
    apply Quotient.sound
    exact brauerEquivalent_of_algEquiv (Algebra.TensorProduct.lid K A)
  mul_one x := by
    refine Quotient.inductionOn x ?_
    intro A
    apply Quotient.sound
    exact brauerEquivalent_of_algEquiv (Algebra.TensorProduct.rid K K A)
  inv_mul_cancel x := by
    refine Quotient.inductionOn x ?_
    intro A
    exact Quotient.sound (oppositeTensorCSA_equivalent_field A)
  mul_comm x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro A B
    apply Quotient.sound
    exact brauerEquivalent_of_algEquiv (Algebra.TensorProduct.comm K A B)

@[simp]
theorem brauerClass_field : (Quotient.mk _ (fieldCSA K) : _root_.BrauerGroup.{u,u} K) = 1 := rfl

@[simp]
theorem brauerClass_tensor (A B : CSA.{u,u} K) :
    (Quotient.mk _ (tensorCSA A B) : _root_.BrauerGroup.{u,u} K) =
      (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K) * Quotient.mk _ B := rfl

@[simp]
theorem brauerClass_opposite (A : CSA.{u,u} K) :
    (Quotient.mk _ (oppositeCSA A) : _root_.BrauerGroup.{u,u} K) =
      (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K)⁻¹ := rfl

end TruthMines.Core.Algebra.BrauerGroup
