module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorKoszul
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Data.Fintype.BigOperators

/-!
# The diagonal Koszul differential on scalar-extended exterior powers

Every term is the scalar extension of a canonical exterior power.
The contraction identities ensure square zero over an arbitrary
commutative ring, including characteristic two.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

universe u v w

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B] (I : Type w)

/-- The ordinary exterior terms of the Koszul resolution, with extended scalars. -/
abbrev Term (n : ℕ) := B ⊗[A] (⋀[A]^n (I → A))

variable {A B I} [Fintype I]

/-- The Koszul differential of the family `x`. -/
def differential (x : I → B) (n : ℕ) : Term A B I (n + 1) →ₗ[B] Term A B I n :=
  ∑ i, x i • AlgebraTensorModule.lTensor B B (contract (LinearMap.proj i) n)

@[simp] theorem differential_tmul (x : I → B) (n : ℕ) (p : B)
    (z : ⋀[A]^(n + 1) (I → A)) :
    differential x n (p ⊗ₜ[A] z) =
      ∑ i, (x i * p) ⊗ₜ[A] contract (LinearMap.proj i) n z := by
  simp [differential, LinearMap.sum_apply, TensorProduct.smul_tmul', smul_eq_mul]

theorem differential_sq (x : I → B) (n : ℕ) (z : Term A B I (n + 2)) :
    differential x n (differential x (n + 1) z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul p w =>
    simp only [differential_tmul, map_sum]
    rw [← Fintype.sum_prod_type']
    let f : I × I → Term A B I n := fun q =>
      (x q.2 * (x q.1 * p)) ⊗ₜ[A]
        contract (LinearMap.proj q.2) n (contract (LinearMap.proj q.1) (n + 1) w)
    change ∑ q, f q = 0
    refine Finset.sum_ninvolution (f := f) Prod.swap ?_ ?_ (fun _ => Finset.mem_univ _) ?_
    · rintro ⟨i, j⟩
      change (x j * (x i * p)) ⊗ₜ[A]
          contract (LinearMap.proj j) n (contract (LinearMap.proj i) (n + 1) w) +
        (x i * (x j * p)) ⊗ₜ[A]
          contract (LinearMap.proj i) n (contract (LinearMap.proj j) (n + 1) w) = 0
      rw [contract_contract_swap (A := A) (V := I → A)
          (LinearMap.proj j) (LinearMap.proj i) n w,
        TensorProduct.tmul_neg, mul_left_comm (x j) (x i), neg_add_cancel]
    · rintro ⟨i, j⟩ h hswap
      have hji : j = i := congrArg Prod.fst hswap
      subst j
      exact h (by simp [f, contract_contract])
    · rintro ⟨i, j⟩
      rfl

/-- Compatibility of the differential with coefficient-ring equivalence.
This is applied to carry the actual diagonal differences to polynomial
variables, without changing the exterior degree. -/
theorem differential_congr {C : Type*} [CommRing C] [Algebra A C]
    (e : B ≃ₐ[A] C) (x : I → B) (n : ℕ) (z : Term A B I (n + 1)) :
    TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A _) (differential x n z) =
      differential (fun i => e (x i)) n
        (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A _) z) := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => simp [hp, hq]
  | tmul p w => simp

end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
