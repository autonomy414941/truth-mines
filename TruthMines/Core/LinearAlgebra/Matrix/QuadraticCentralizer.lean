/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.TraceTwo
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit quadratic centralizers of two-by-two matrices

The unit-entry cyclic-vector case gives explicit trace and determinant and
centralizer coordinates over any commutative ring. Its finite-field norm
calculation uses the existing commuting Frobenius and adjugate identities.
This consolidates the already-proved unit-norm and general-norm CM arguments.
-/

public section

namespace TruthMines.Core.LinearAlgebra.QuadraticCentralizer

/-- The two-column determinant scales by the determinant of the multiplying matrix. -/
theorem det_mulVec_pair {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (w₁ w₀ : Fin 2 → R) :
    (M.mulVec w₁ 0) * (M.mulVec w₀ 1) - (M.mulVec w₁ 1) * (M.mulVec w₀ 0) =
      M.det * (w₁ 0 * w₀ 1 - w₁ 1 * w₀ 0) := by
  simp only [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Determinant `(c • 1 + d • J).det = c² + t c d + q d²` whenever `J.trace = t` and `J.det = q`. -/
theorem det_smul_one_add_smul_of_trace_det {R : Type*} [CommRing R] {t q : R}
    {J : Matrix (Fin 2) (Fin 2) R} (htr : J.trace = t) (hdet : J.det = q) (c d : R) :
    (c • (1 : Matrix (Fin 2) (Fin 2) R) + d • J).det =
      c ^ 2 + t * c * d + q * d ^ 2 := by
  have htr' : J 0 0 + J 1 1 = t := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hdet' : J 0 0 * J 1 1 - J 0 1 * J 1 0 = q := by simpa [Matrix.det_fin_two] using hdet
  have h01 : ((1 : Matrix (Fin 2) (Fin 2) R) 0 1) = 0 := Matrix.one_apply_ne (by decide)
  have h10 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := Matrix.one_apply_ne (by decide)
  have h00 : ((1 : Matrix (Fin 2) (Fin 2) R) 0 0) = 1 := Matrix.one_apply_eq 0
  have h11 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 1) = 1 := Matrix.one_apply_eq 1
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    h00, h11, h01, h10, mul_one, mul_zero, zero_add]
  linear_combination c * d * htr' + d ^ 2 * hdet'

/-- If `J * J = t • J - q • 1` and `J 1 0` is invertible in `R`, then `J.trace = t` and
`J.det = q`. -/
theorem trace_det_of_quadratic_relation {R : Type*} [CommRing R] {t q : R}
    {J : Matrix (Fin 2) (Fin 2) R} (hJ : J * J = t • J - q • 1)
    (u : Rˣ) (hu : (u : R) = J 1 0) :
    J.trace = t ∧ J.det = q := by
  have hCH : J * J + J.det • 1 = J.trace • J := by
    calc
      J * J + J.det • 1 = (J + J.adjugate) * J := by
        rw [Matrix.add_mul, Matrix.adjugate_mul]
      _ = J.trace • J := by
        rw [TruthMines.Core.LinearAlgebra.TraceTwo.cayley, Matrix.smul_mul, Matrix.one_mul]
  have hch : J.trace • J - J.det • 1 = t • J - q • 1 :=
    (eq_sub_of_add_eq hCH).symm.trans hJ
  have h10 := congrFun (congrFun hch 1) 0
  have hone10 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := Matrix.one_apply_ne (by decide)
  simp only [Matrix.sub_apply, Matrix.smul_apply, hone10,
    smul_eq_mul, mul_zero, sub_zero, ← hu] at h10
  have htr : J.trace = t := by
    calc J.trace = (J.trace * (u : R)) * (↑u⁻¹ : R) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (t * (u : R)) * (↑u⁻¹ : R) := by rw [h10]
      _ = t := by rw [mul_assoc, Units.mul_inv, mul_one]
  have h00 := congrFun (congrFun hch 0) 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, htr] at h00
  exact ⟨htr, by linear_combination -h00⟩

/-- Centralizer decomposition: if `J 1 0` is a unit `(u : R)` and `M * J = J * M`, then
`M = c • 1 + d • J` explicitly with `d = M 1 0 * u⁻¹` and `c = M 0 0 - d * J 0 0`. -/
theorem eq_smul_one_add_smul_of_unit_entry {R : Type*} [CommRing R]
    {J M : Matrix (Fin 2) (Fin 2) R} (u : Rˣ) (hu : (u : R) = J 1 0)
    (hcomm : M * J = J * M) :
    let d : R := M 1 0 * (↑u⁻¹ : R)
    let c : R := M 0 0 - d * J 0 0
    M = c • 1 + d • J := by
  intro d c
  let N : Matrix (Fin 2) (Fin 2) R := M - (c • 1 + d • J)
  have hN00 : N 0 0 = 0 := by
    dsimp [N, c]; simp [Matrix.one_apply_eq]
  have hN10 : N 1 0 = 0 := by
    have hone10 : ((1 : Matrix (Fin 2) (Fin 2) R) 1 0) = 0 := Matrix.one_apply_ne (by decide)
    change M 1 0 - (c * (1 : Matrix (Fin 2) (Fin 2) R) 1 0 + d * J 1 0) = 0
    dsimp [d]
    rw [hone10, mul_zero, zero_add, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
  have hN_comm : N * J = J * N := by
    dsimp [N]
    rw [Matrix.sub_mul, Matrix.mul_sub, hcomm, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  have hN01 : N 0 1 = 0 := by
    have h := congrFun (congrFun hN_comm 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hN00, hN10, zero_mul, mul_zero,
      zero_add, add_zero, ← hu] at h
    calc N 0 1 = (N 0 1 * (u : R)) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h, zero_mul]
  have hN11 : N 1 1 = 0 := by
    have h := congrFun (congrFun hN_comm 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hN00, hN10, zero_mul, mul_zero,
      zero_add, add_zero, ← hu] at h
    calc N 1 1 = (N 1 1 * (u : R)) * (↑u⁻¹ : R) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h, zero_mul]
  have hN0 : N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hN00
    · exact hN01
    · exact hN10
    · exact hN11
  exact sub_eq_zero.mp hN0

/-- The degree-two finite-field norm is the determinant when Frobenius sends
the quadratic generator to its trace-conjugate. -/
theorem pow_card_succ_eq_det_smul_one {p : ℕ} [Fact p.Prime]
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJpow : J ^ p = J.trace • 1 - J) (c d : ZMod p) :
    (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + d • J) ^ (p + 1) =
      (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + d • J).det • 1 := by
  have hcomm : Commute (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) (d • J) := by
    change (c • 1) * (d • J) = (d • J) * (c • 1)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_comm]
  have hpow : (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + d • J) ^ p =
      (c + J.trace * d) • 1 - d • J := by
    rw [add_pow_char_of_commute p hcomm, _root_.smul_pow, _root_.smul_pow,
      one_pow, ZMod.pow_card, ZMod.pow_card, hJpow]
    ext i j
    by_cases hij : i = j
    · simp [hij]
      ring
    · simp [hij]
  have hadj : (c + J.trace * d) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - d • J =
      (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + d • J).adjugate := by
    rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring
  rw [pow_succ, hpow, hadj, Matrix.adjugate_mul]

end TruthMines.Core.LinearAlgebra.QuadraticCentralizer
