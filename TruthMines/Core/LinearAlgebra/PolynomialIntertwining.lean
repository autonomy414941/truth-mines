/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Polynomial evaluation and linear intertwiners -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Polynomial actions respect a linear map intertwining the two
endomorphisms. -/
theorem map_aeval_apply_of_intertwines
    {W : Type*} [AddCommMonoid W] [Module R W]
    (A : Module.End R V) (B : Module.End R W) (f : V →ₗ[R] W)
    (h : ∀ x, f (A x) = B (f x)) (p : Polynomial R) (x : V) :
    f (Polynomial.aeval A p x) = Polynomial.aeval B p (f x) := by
  have hpow (n : ℕ) : f ((A ^ n) x) = (B ^ n) (f x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, hpow]

end TruthMines.Core.LinearAlgebra
