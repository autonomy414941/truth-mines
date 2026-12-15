-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba) for TruthMines.Core.
-- Modified to accept a matrix of finite jets in place of exact derivatives.
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Determinants with prescribed leading Wronskian coefficients -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Algebra.Polynomial.WronskianOrders

open _root_.Polynomial

/-- Factoring prescribed powers from the columns keeps track of the first
possible coefficient of a determinant. -/
lemma det_factor_column_orders {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K[X]) (d : ι → ℕ)
    (hd : ∀ i j, X ^ d j ∣ A i j) :
    ∃ B : Matrix ι ι K[X],
      A.det = X ^ (∑ j, d j) * B.det ∧
      (∀ i j, (B i j).coeff 0 = (A i j).coeff (d j)) := by
  classical
  choose B hB using hd
  refine ⟨Matrix.of B, ?_, ?_⟩
  · have hA : A = Matrix.of (fun i j => X ^ d j * (Matrix.of B) i j) := by
      apply Matrix.ext
      intro i j
      exact hB i j
    rw [hA, Matrix.det_mul_row, ← Finset.prod_pow_eq_pow_sum]
  · intro i j
    simp only [Matrix.of_apply]
    rw [hB i j, coeff_X_pow_mul']
    simp

/-- Nonvanishing only uses the first nonzero term in each scaled column.
The rows may agree with the successive derivatives to finite precision. -/
lemma det_ne_zero_of_jets {K : Type*} [Field K] [CharZero K] {h : ℕ}
    (M : Matrix (Fin h) (Fin h) K[X]) (d : Fin h → ℕ) (hd : Function.Injective d)
    (c : Fin h → K) (hc : ∀ j, c j ≠ 0)
    (hl : ∀ i j : Fin h, X ^ d j ∣ X ^ i.val * M i j)
    (he : ∀ i j : Fin h, (X ^ i.val * M i j).coeff (d j) = (d j).descFactorial i.val * c j) :
    M.det ≠ 0 := by
  let A : Matrix (Fin h) (Fin h) K[X] := Matrix.of fun i j => X ^ i.val * M i j
  obtain ⟨B, hdet, hB⟩ := det_factor_column_orders A d hl
  have hfall : Matrix.det (Matrix.of fun i j : Fin h =>
      ((d j).descFactorial i.val : K)) ≠ 0 := by
    let p : Fin h → K[X] := fun j => descPochhammer K j.val
    have hp := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun j : Fin h => ((d j) : K)) p
      (fun j => by simp [p]) (fun j => monic_descPochhammer K j.val)
    have he : (Matrix.of fun i j : Fin h =>
        ((d j).descFactorial i.val : K)) =
        (Matrix.of fun i j : Fin h => (p j).eval ((d i) : K)).transpose := by
      ext i j
      simp [p, descPochhammer_eval_eq_descFactorial]
    rw [he, Matrix.det_transpose, ← hp, Matrix.det_vandermonde_ne_zero_iff]
    exact (Nat.cast_injective (R := K)).comp hd
  have hBc : B.det.coeff 0 ≠ 0 := by
    have hmap : B.map (evalRingHom (0 : K)) =
        Matrix.of (fun i j : Fin h => c j *
          ((d j).descFactorial i.val : K)) := by
      ext i j
      change eval (0 : K) (B i j) = _
      rw [← coeff_zero_eq_eval_zero, hB i j]
      exact (he i j).trans (mul_comm _ _)
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom (0 : K)) B.det ≠ 0
    rw [RingHom.map_det]
    change (B.map (evalRingHom (0 : K))).det ≠ 0
    rw [hmap]
    have hscale := Matrix.det_mul_row (fun j => c j)
      (Matrix.of fun i j : Fin h => ((d j).descFactorial i.val : K))
    simp only [Matrix.of_apply] at hscale
    rw [hscale]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hc j) hfall
  have hB0 : B.det ≠ 0 := by intro hz; simp [hz] at hBc
  have hA0 : A.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hB0
  intro hz
  have hscale : A.det = (∏ i : Fin h, (X : K[X]) ^ i.val) * M.det :=
    Matrix.det_mul_column _ _
  rw [hscale, hz, mul_zero] at hA0
  exact hA0 rfl

end TruthMines.Core.Algebra.Polynomial.WronskianOrders
