/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Splitting by an embedded field of full degree

An embedded field whose degree is the degree of a finite central
simple algebra splits it. The actual right action of the embedded
field on the algebra gives a vector space over that field; the left
regular representation after scalar extension is a full endomorphism
algebra by simplicity and equality of dimensions.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct Module

namespace TruthMines.Core.Algebra.BrauerGroup

variable {K L A : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]

/-- A genuine embedded field of full degree is a splitting field,
without a separability assumption on the field extension. -/
theorem split_of_embedded_full_degree (j : L →ₐ[K] A)
    (hdeg : Module.finrank K A = Module.finrank K L ^ 2) :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) := by
  let jop : L →ₐ[K] Aᵐᵒᵖ := j.toOpposite (fun x y => (Commute.all x y).map j)
  let : Module L A := Module.compHom A jop.toRingHom
  have hsmul (l : L) (x : A) : l • x = x*j l := rfl
  let : IsScalarTower K L A := ⟨fun k l x => by
    rw [hsmul,hsmul,map_smul,mul_smul_comm]⟩
  let : FiniteDimensional L A := Module.Finite.of_restrictScalars_finite K L A
  let g : A →ₐ[K] Module.End L A := {
    toFun a := {
      toFun x := a*x
      map_add' := mul_add a
      map_smul' := by intro l x; rw [hsmul,hsmul,mul_assoc,RingHom.id_apply] }
    map_one' := by apply LinearMap.ext; exact one_mul
    map_mul' := by intro a b; apply LinearMap.ext; exact mul_assoc a b
    map_zero' := by apply LinearMap.ext; exact zero_mul
    map_add' := by intro a b; apply LinearMap.ext; exact add_mul a b
    commutes' k := by
      apply LinearMap.ext; intro x
      change algebraMap K A k * x = k • x
      exact (Algebra.smul_def k x).symm }
  let f : L ⊗[K] A →ₐ[L] Module.End L A :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) g (fun l a => Algebra.commutes l (g a))
  let : IsSimpleRing (L ⊗[K] A) := (centralSimple_baseChange K L A).2.1
  let d := Module.finrank K L
  have hd : d ≠ 0 := ne_of_gt (Module.finrank_pos (R := K) (M := L))
  have hdim : Module.finrank L A = d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
    rw [Module.finrank_mul_finrank K L A,hdeg,pow_two]
  have heq : Module.finrank L (L ⊗[K] A) = Module.finrank L (Module.End L A) := by
    rw [Module.finrank_baseChange,Module.finrank_linearMap,hdim,hdeg,pow_two]
  let e : L ⊗[K] A ≃ₐ[L] Module.End L A := AlgEquiv.ofBijective f
    ⟨f.toRingHom.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) heq).1 f.toRingHom.injective⟩
  exact ⟨Module.finrank L A,ne_of_gt (Module.finrank_pos (R := L) (M := A)),
    ⟨e.trans (LinearMap.toMatrixAlgEquiv (Module.finBasis L A))⟩⟩

end TruthMines.Core.Algebra.BrauerGroup
