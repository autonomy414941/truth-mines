-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math, commit 0a7d702ba.
-- Extracted the formal initial-value problem from PeriodBounds/MarkedSystems/
-- FormalFlags/TransportLaws, narrowed imports and updated the namespace for Lean 4.35.
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Positivity

/-! # The initial-value problem for a formal matrix differential equation -/

noncomputable section

namespace TruthMines.Core.Algebra.PowerSeries.LinearSystem

open _root_.PowerSeries Matrix

lemma solve_seq {α : Type*} [Nonempty α] (f : ℕ → (ℕ → α) → α)
    (causal : ∀ i x y, (∀ j < i, x j = y j) → f i x = f i y) :
    ∃! x, ∀ i, x i = f i x := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let step i (x : ∀ j, j < i → α) := f i fun j => if h : j < i then x j h else a
  let x := @Nat.strongRec (fun _ => α) step
  have hx i : x i = f i x := by
    conv => lhs; rw [show x = @Nat.strongRec (fun _ => α) step from rfl, Nat.strongRec_eq]
    exact causal _ _ _ fun j h => dite_eq_left h
  refine ⟨x,hx,fun y hy => funext fun i => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih => exact (hy i).trans ((causal _ _ _ ih).trans (hx i).symm)

variable {m n R : Type*} [CommRing R]

def row : Matrix m n R⟦X⟧ ≃ (ℕ → Matrix m n R) where
  toFun T k := T.map (coeff k)
  invFun x := of fun i j => PowerSeries.mk fun k => x k i j
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

lemma zero (T : Matrix m n R⟦X⟧) : row T 0 = T.map constantCoeff := by
  ext; exact congrFun coeff_zero_eq_constantCoeff _

variable [Algebra ℚ R]

lemma succ (T Y : Matrix m n R⟦X⟧) (k : ℕ) :
    row T (k + 1) = (k + 1 : ℚ)⁻¹ • row Y k ↔ row (T.map (derivative (R := R))) k = row Y k := by
  have d : row (T.map (derivative (R := R))) k = (k + 1 : ℚ) • row T (k + 1) := by
    ext
    simp [row, coeff_derivative, Algebra.smul_def, mul_comm]
  rw [d, eq_inv_smul_iff₀ (by positivity)]

public lemma solve [Fintype n] (B : Matrix n n R⟦X⟧) (U : Matrix m n R) :
    ∃! T : Matrix m n R⟦X⟧, T.map constantCoeff = U ∧ T.map (derivative (R := R)) = T * B := by
  let f : ℕ → (ℕ → Matrix m n R) → Matrix m n R
    | 0, _ => U
    | k+1, x => (k + 1 : ℚ)⁻¹ • row (row.symm x * B) k
  refine (row.existsUnique_congr ?_).mpr (solve_seq f ?_)
  · intro T
    rw [← zero, ← row.injective.eq_iff (a := T.map (derivative (R := R)))]
    have s (k) : row T (k + 1) = f (k + 1) (row T) ↔
        row (T.map (derivative (R := R))) k = row (T * B) k := by
      simp only [f, Equiv.symm_apply_apply, succ]
    constructor
    · rintro ⟨h₀,h⟩ (_|k)
      · exact h₀
      · exact (s k).mpr (congrFun h k)
    · exact fun h => ⟨h 0, funext fun k => (s k).mp (h (k+1))⟩
  · rintro (_|k) x y h
    · rfl
    · dsimp only [f]
      congr 1
      ext
      simp only [row,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,Matrix.map_apply,mul_apply,map_sum,
        coeff_mul,of_apply,coeff_mk]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p hp => ?_
      simp at hp
      rw [h p.1 (by omega)]

end TruthMines.Core.Algebra.PowerSeries.LinearSystem
