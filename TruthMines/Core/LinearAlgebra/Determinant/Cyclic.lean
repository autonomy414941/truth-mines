-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math, commit 0a7d702ba, NumberTheory/ABC/Zero/Wronskian.
-- Generalized to a free module with an abstract operation on its dual.
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Consecutive rows of a cyclic system over a domain

An annihilator of the first rows propagates to every row when the dual
admits an operation implementing the shift on the zero set. This form
allows arbitrary connections in a moving basis.
-/

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.Determinant

open Matrix Module Finset

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] {n : ℕ}

theorem cyclic_det_ne_zero (b : Basis (Fin n) R M) (v : ℕ → M)
    (hgen : ∀ f : M →ₗ[R] R, (∀ i, f (v i) = 0) → f = 0)
    (hshift : ∀ f : M →ₗ[R] R, ∃ d : M →ₗ[R] R,
      ∀ i, f (v i) = 0 → d (v i) = f (v (i + 1))) :
    (Matrix.of fun (i j : Fin n) => b.repr (v i.val) j).det ≠ 0 := by
  classical
  let A := Matrix.of fun (i j : Fin n) => b.repr (v i.val) j
  have pair (f : M →ₗ[R] R) (i : Fin n) :
      (A *ᵥ fun j => f (b j)) i = f (v i.val) := by
    conv => rhs; rw [← b.sum_repr (v i.val), map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  intro hz
  obtain ⟨y,hy,hyA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  obtain ⟨k,hk,hmax⟩ := exists_max_image (univ.filter fun i => y i ≠ 0)
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [mem_filter, mem_univ, true_and] at hk hmax
  let ann (f : M →ₗ[R] R) := ∀ i : ℕ, i ≤ k.val → f (v i) = 0
  have dep (f : M →ₗ[R] R) (h : ∀ i : ℕ, i < k.val → f (v i) = 0) : ann f := by
    have e : y ⬝ᵥ (A *ᵥ fun j => f (b j)) = 0 := by
      rw [dotProduct_mulVec, show y ᵥ* A = 0 from hyA, zero_dotProduct]
    simp only [dotProduct, pair] at e
    rw [sum_eq_single k] at e
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp e).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases he : y i = 0
      · rw [he, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i he) (by omega)), mul_zero]
    · simp
  have all (i : ℕ) (f : M →ₗ[R] R) (hf : ann f) : f (v i) = 0 := by
    induction i generalizing f with
    | zero => exact hf 0 (Nat.zero_le _)
    | succ i ih =>
      obtain ⟨d,hd⟩ := hshift f
      have ha : ann d := dep d fun j hj => (hd j (hf _ hj.le)).trans (hf _ hj)
      exact (hd i (ih f hf)).symm.trans (ih d ha)
  obtain ⟨x,hx,hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let f := b.constr R x
  have h : ann f := by
    intro i hi
    let j : Fin n := ⟨i, lt_of_le_of_lt hi k.isLt⟩
    rw [← show _ = f (v i) from pair f j]
    simpa only [f, Basis.constr_basis, Pi.zero_apply] using (show (A *ᵥ x) j = 0 from congrFun hAx j)
  exact hx ((b.constr R).map_eq_zero_iff.mp (hgen f fun i => all i f h))

end TruthMines.Core.LinearAlgebra.Determinant
