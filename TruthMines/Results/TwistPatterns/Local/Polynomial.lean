-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Prescription/TwistPoly.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Local.Moments

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped PowerSeries ComplexConjugate

namespace TruthMines.Results.TwistPatterns.LocalTheory

def twistPoly (d : ℕ) (ε z : ℂ) : ℂ[X] :=
  1 - C z * X + C ε * X ^ (d - 1) * (X - C (conj z))


theorem twistPoly_eq {d : ℕ} (hd : 1 ≤ d) (ε z : ℂ) :
    twistPoly d ε z = 1 - C z * X ^ 1 + C ε * X ^ d - C (ε * conj z) * X ^ (d - 1) := by
  have h : X ^ d = X ^ (d - 1) * (X : ℂ[X]) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [twistPoly, h, C_mul, pow_one]
  ring

theorem twistPoly_coeff {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) (k : ℕ) :
    (twistPoly d ε z).coeff k =
      (if k = 0 then 1 else 0) - (if k = 1 then z else 0) + (if k = d then ε else 0) -
        (if k = d - 1 then ε * conj z else 0) := by
  rw [twistPoly_eq (by omega)]
  simp only [coeff_sub, coeff_add, coeff_one, coeff_C_mul_X_pow]

theorem twistPoly_coeff_zero {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) :
    (twistPoly d ε z).coeff 0 = 1 := by
  rw [twistPoly_coeff hd]
  simp only [ite_true, show (0 : ℕ) ≠ 1 by decide, ite_false, show (0 : ℕ) ≠ d by omega,
    show (0 : ℕ) ≠ d - 1 by omega]
  ring

theorem twistPoly_coeff_top {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) :
    (twistPoly d ε z).coeff d = ε := by
  rw [twistPoly_coeff hd]
  simp only [show d ≠ 0 by omega, ite_true, ite_false, show d ≠ 1 by omega,
    show d ≠ d - 1 by omega]
  ring

theorem twistPoly_coeff_eq_zero {d : ℕ} (hd : 3 ≤ d) (ε z : ℂ) {k : ℕ} (hk : d < k) :
    (twistPoly d ε z).coeff k = 0 := by
  rw [twistPoly_coeff hd]
  simp only [show k ≠ 0 by omega, ite_false, show k ≠ 1 by omega, show k ≠ d by omega,
    show k ≠ d - 1 by omega]
  ring

theorem natDegree_twistPoly {d : ℕ} (hd : 3 ≤ d) {ε : ℂ} (hε : ε ≠ 0) (z : ℂ) :
    (twistPoly d ε z).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact twistPoly_coeff_eq_zero hd ε z (by exact_mod_cast hk)
  · rw [twistPoly_coeff_top hd]
    exact hε

theorem twistPoly_conj (d : ℕ) (ε z : ℂ) :
    (twistPoly d ε z).map (starRingEnd ℂ) = twistPoly d (conj ε) (conj z) := by
  simp [twistPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow]

end TruthMines.Results.TwistPatterns.LocalTheory
