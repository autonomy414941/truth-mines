/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RecurrenceSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric majorants of recurrence solutions

A right half-plane for the local zeta series follows after factoring its
finitely many coordinate recurrence solutions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Finset

variable {k : Type*} [NormedField k]

/-- All solutions have exponential bounds with the same growth rate
depending only on the recurrence law. -/
theorem exists_uniform_recurrence_growth (E : LinearRecurrence k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : ℕ → k), E.IsSolution u →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖u n‖ ≤ C * B ^ n := by
  let B : ℝ := 1 + ∑ j : Fin E.order, ‖E.coeffs j‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun j _ => norm_nonneg _)
  have hBsum : (∑ j : Fin E.order, ‖E.coeffs j‖) ≤ B :=
    le_add_of_nonneg_left zero_le_one
  refine ⟨B, hB, fun u hu => ?_⟩
  let C : ℝ := ∑ j : Fin E.order, ‖u j.val‖
  have hC : 0 ≤ C := sum_nonneg fun j _ => norm_nonneg _
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hd : E.order = 0
  · have hun : u n = 0 := by simpa [hd] using hu n
    rw [hun, norm_zero]
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans hB) _)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < E.order
    · have hnC : ‖u n‖ ≤ C := single_le_sum
        (fun j _ => norm_nonneg (u j.val)) (mem_univ (⟨n, hn⟩ : Fin E.order))
      exact hnC.trans (le_mul_of_one_le_right hC (one_le_pow₀ hB))
    · let m := n - E.order
      have hm : m + E.order = n := Nat.sub_add_cancel (Nat.le_of_not_gt hn)
      have hn0 : 1 ≤ n := by omega
      have hrec := hu m
      rw [hm] at hrec
      calc
        ‖u n‖ = ‖∑ j : Fin E.order, E.coeffs j * u (m + j.val)‖ := congrArg norm hrec
        _ ≤ ∑ j : Fin E.order, ‖E.coeffs j‖ * ‖u (m + j.val)‖ := by
          simpa only [norm_mul] using (norm_sum_le univ (fun j : Fin E.order => E.coeffs j * u (m + j.val)))
        _ ≤ ∑ j : Fin E.order, ‖E.coeffs j‖ * (C * B ^ (n - 1)) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hjn : m + j.val < n := (Nat.add_lt_add_left j.isLt m).trans_eq hm
          apply (ih _ hjn).trans
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hC
        _ = (∑ j : Fin E.order, ‖E.coeffs j‖) * (C * B ^ (n - 1)) := (sum_mul ..).symm
        _ ≤ B * (C * B ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right hBsum (mul_nonneg hC (pow_nonneg (zero_le_one.trans hB) _))
        _ = C * B ^ n := by
          rw [mul_left_comm, ← pow_succ']
          congr 2
          omega

/-- Every genuine solution has an absolutely convergent power series in
one common disk, independent of the initial values. -/
theorem exists_uniform_recurrence_disk (E : LinearRecurrence k) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ (u : ℕ → k), E.IsSolution u →
      ∀ z : k, ‖z‖ < radius → Summable (fun n => ‖u n * z ^ n‖) := by
  obtain ⟨B, hB, h⟩ := exists_uniform_recurrence_growth E
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨B⁻¹, inv_pos.mpr hBpos, fun u hu z hz => ?_⟩
  obtain ⟨C, hC, hbound⟩ := h u hu
  have hgeom : B * ‖z‖ < 1 := by
    calc
      _ < B * B⁻¹ := mul_lt_mul_of_pos_left hz hBpos
      _ = 1 := mul_inv_cancel₀ hBpos.ne'
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (mul_nonneg hBpos.le (norm_nonneg z)) hgeom).mul_left C)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg z) _)


section Complete

private theorem polynomial_hasSum_coeff_mul_pow (P : Polynomial k) (z : k) :
    HasSum (fun n => P.coeff n * z ^ n) (P.eval z) := by
  rw [Polynomial.eval_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hi), zero_mul]

private theorem polynomial_summable_norm_coeff_mul_pow (P : Polynomial k) (z : k) :
    Summable (fun n => ‖P.coeff n * z ^ n‖) :=
  (hasSum_sum_of_ne_finset_zero (s := range (P.natDegree + 1)) fun i hi => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hi), zero_mul, norm_zero]).summable

variable [CompleteSpace k]

/-- The formal identity for a monic tail recurrence agrees with the
actual convergent sum on a disk fixed by the operator polynomial alone. -/
theorem exists_disk_sequence_tail_rational (P : Polynomial k) (hP : P.Monic) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ (u : ℕ → k) (N : ℕ),
      (∀ n, N ≤ n → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) n = 0) →
      ∃ Q : Polynomial k, P.reverse.coeff 0 = 1 ∧ ∀ z : k, ‖z‖ < radius →
        Summable (fun n => ‖u n * z ^ n‖) ∧
          P.reverse.eval z * (∑' n : ℕ, u n * z ^ n) = Q.eval z := by
  obtain ⟨r, hr, hsmall⟩ := exists_uniform_recurrence_disk (recurrenceOfShiftPolynomial P)
  refine ⟨r, hr, fun u N hu => ?_⟩
  obtain ⟨hconst, Q, hQ⟩ := reverse_mul_sequenceSeries_isPolynomial P hP u N hu
  refine ⟨Q, hconst, fun z hz => ?_⟩
  have htail := hsmall _ (recurrenceOfShiftPolynomial_tail P hP u N hu) z hz
  have hs : Summable (fun n : ℕ => ‖u n * z ^ n‖) := by
    apply (summable_nat_add_iff N).mp
    refine (htail.mul_right (‖z‖ ^ N)).congr fun n => ?_
    simp only [norm_mul, norm_pow, Nat.add_comm N n, pow_add, mul_assoc]
  refine ⟨hs, ?_⟩
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (polynomial_summable_norm_coeff_mul_pow P.reverse z) hs
  rw [(polynomial_hasSum_coeff_mul_pow P.reverse z).tsum_eq] at hprod
  calc
    _ = ∑' n : ℕ, ∑ ij ∈ antidiagonal n,
        (P.reverse.coeff ij.1 * z ^ ij.1) * (u ij.2 * z ^ ij.2) := hprod
    _ = ∑' n : ℕ, Q.coeff n * z ^ n := by
      apply tsum_congr
      intro n
      have hcoeff := congrArg (PowerSeries.coeff n) hQ
      rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hcoeff
      rw [← hcoeff, sum_mul]
      refine sum_congr rfl fun ij hij => ?_
      have hij' := mem_antidiagonal.mp hij
      rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, ← hij', pow_add]
      ring
    _ = _ := (polynomial_hasSum_coeff_mul_pow Q z).tsum_eq

end Complete

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
