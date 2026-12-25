/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RecurrenceProducts
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# The exact denominator of a recurrence tail

A monic shift relation on a tail clears the true formal power series
with the reversed polynomial. Its constant coefficient is one.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Finset Polynomial

variable {k : Type*} [Field k]

private theorem sequenceShift_pow_apply (u : ℕ → k) (j n : ℕ) :
    (((sequenceShiftAlg k).toLinearMap ^ j) u) n = u (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (((sequenceShiftAlg k).toLinearMap ^ j) u) (n + 1) = _
    rw [ih]
    congr 1
    omega

/-- The actual polynomial in the shift, evaluated at a sequence coordinate. -/
theorem aeval_sequenceShift_apply (P : Polynomial k) (u : ℕ → k) (n : ℕ) :
    (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) n =
      ∑ j ∈ range (P.natDegree + 1), P.coeff j * u (n + j) := by
  conv_lhs => rw [P.as_sum_range]
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, Polynomial.aeval_monomial,
    Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    Module.End.one_apply, Pi.smul_apply, smul_eq_mul, sequenceShift_pow_apply]

/-- The Mathlib recurrence associated with a monic polynomial in the shift. -/
def recurrenceOfShiftPolynomial (P : Polynomial k) : LinearRecurrence k :=
  ⟨P.natDegree, fun i => -P.coeff i.val⟩

/-- A tail satisfying the operator identity is a solution to the usual
recurrence starting at the chosen threshold. -/
theorem recurrenceOfShiftPolynomial_tail (P : Polynomial k) (hP : P.Monic)
    (u : ℕ → k) (N : ℕ)
    (h : ∀ n, N ≤ n → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) n = 0) :
    (recurrenceOfShiftPolynomial P).IsSolution (fun n => u (N + n)) := by
  intro n
  have hn := h (N + n) (by omega)
  rw [aeval_sequenceShift_apply, sum_range_succ, coeff_natDegree, hP, one_mul] at hn
  have he : u (N + n + P.natDegree) =
      -(∑ j ∈ range P.natDegree, P.coeff j * u (N + n + j)) := by
    exact eq_neg_of_add_eq_zero_right hn
  change u (N + (n + P.natDegree)) =
    ∑ j : Fin P.natDegree, -P.coeff j.val * u (N + (n + j.val))
  simp only [← Nat.add_assoc, neg_mul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => P.coeff j * u (N + n + j)) P.natDegree]
  exact he

/-- A coefficient of the denominator times the full series is the
original shift relation at the translated index. -/
theorem coeff_reverse_mul_sequenceSeries_of_le
    (P : Polynomial k) (u : ℕ → k) {m : ℕ} (hm : P.natDegree ≤ m) :
    PowerSeries.coeff m ((P.reverse : PowerSeries k) * PowerSeries.mk u) =
      (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) (m - P.natDegree) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    aeval_sequenceShift_apply]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  calc
    (∑ i ∈ range (m + 1), P.reverse.coeff i * u (m - i)) =
        ∑ i ∈ range (P.natDegree + 1), P.reverse.coeff i * u (m - i) := by
      symm
      refine sum_subset (range_mono (Nat.succ_le_succ hm)) (fun i _ h => ?_)
      have hd : P.natDegree < i := by
        simp only [mem_range, not_lt] at h
        omega
      rw [coeff_eq_zero_of_natDegree_lt (P.reverse_natDegree_le.trans_lt hd), zero_mul]
    _ = ∑ i ∈ range (P.natDegree + 1),
        P.reverse.coeff (P.natDegree - i) * u (m - (P.natDegree - i)) := by
      simpa only [Nat.add_sub_cancel] using
        (sum_range_reflect (fun i => P.reverse.coeff i * u (m - i)) (P.natDegree + 1)).symm
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have hi : i ≤ P.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [coeff_reverse, revAt_le (Nat.sub_le _ _)]
      have h₁ : P.natDegree - (P.natDegree - i) = i := by omega
      have h₂ : m - (P.natDegree - i) = m - P.natDegree + i := by omega
      rw [h₁, h₂]

/-- One monic polynomial annihilating the tail furnishes a denominator
with constant coefficient one and a finite polynomial numerator. -/
theorem reverse_mul_sequenceSeries_isPolynomial (P : Polynomial k) (hP : P.Monic)
    (u : ℕ → k) (N : ℕ)
    (h : ∀ n, N ≤ n → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) n = 0) :
    P.reverse.coeff 0 = 1 ∧ ∃ Q : Polynomial k,
      (P.reverse : PowerSeries k) * PowerSeries.mk u = (Q : PowerSeries k) := by
  refine ⟨(coeff_zero_reverse P).trans hP, ?_⟩
  let S := (P.reverse : PowerSeries k) * PowerSeries.mk u
  refine ⟨PowerSeries.trunc (N + P.natDegree) S, PowerSeries.ext fun m => ?_⟩
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases hm : m < N + P.natDegree
  · simp [hm, S]
  · rw [ite_eq_right hm]
    rw [coeff_reverse_mul_sequenceSeries_of_le P u (by omega)]
    exact h _ (by omega)



/-- The usual recurrence implies precisely its monic operator relation. -/
theorem aeval_zero_of_recurrenceOfShiftPolynomial (P : Polynomial k) (hP : P.Monic)
    (u : ℕ → k) (hu : (recurrenceOfShiftPolynomial P).IsSolution u) :
    Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u = 0 := by
  funext n
  have hn := hu n
  change u (n + P.natDegree) =
    ∑ j : Fin P.natDegree, -P.coeff j.val * u (n + j.val) at hn
  simp only [neg_mul, Finset.sum_neg_distrib] at hn
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => P.coeff j * u (n + j)) P.natDegree] at hn
  rw [aeval_sequenceShift_apply, sum_range_succ, coeff_natDegree, hP, one_mul, hn]
  simp

/-- Shifting a tail relation to the origin does not change its reversed
denominator. -/
theorem aeval_zero_shifted_of_tail (P : Polynomial k) (u : ℕ → k) (N : ℕ)
    (h : ∀ m, N ≤ m → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) m = 0) :
    Polynomial.aeval (sequenceShiftAlg k).toLinearMap (X ^ N * P) u = 0 := by
  funext n
  rw [map_mul, map_pow, aeval_X, Module.End.mul_apply, sequenceShift_pow_apply]
  exact h _ (by omega)

/-- Conversely the absorbed tail relation annihilates every indicated
coordinate in the actual unshifted sequence. -/
theorem tail_aeval_zero_of_aeval_shifted (P : Polynomial k) (u : ℕ → k) (N : ℕ)
    (h : Polynomial.aeval (sequenceShiftAlg k).toLinearMap (X ^ N * P) u = 0) :
    ∀ m, N ≤ m → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) m = 0 := by
  intro m hm
  have h0 := congrFun h (m - N)
  rw [map_mul, map_pow, aeval_X, Module.End.mul_apply, sequenceShift_pow_apply,
    Nat.sub_add_cancel hm] at h0
  exact h0

/-- Products of two tails have a common monic recurrence depending only
on the respective original recurrence polynomials. -/
theorem exists_monic_for_pointwise_tail_product (P Q : Polynomial k) (hP : P.Monic) (hQ : Q.Monic) :
    ∃ R : Polynomial k, R.Monic ∧ ∀ (u v : ℕ → k) (N : ℕ),
      (∀ m, N ≤ m → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap P u) m = 0) →
      (∀ m, N ≤ m → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap Q v) m = 0) →
      ∀ m, N ≤ m → (Polynomial.aeval (sequenceShiftAlg k).toLinearMap R (u * v)) m = 0 := by
  obtain ⟨R, hR, hp⟩ := exists_monic_for_pointwise_product
    (recurrenceOfShiftPolynomial P) (recurrenceOfShiftPolynomial Q)
  refine ⟨R, hR, fun u v N hu hv m hm => ?_⟩
  have h := congrFun (hp _ _
    (recurrenceOfShiftPolynomial_tail P hP u N hu)
    (recurrenceOfShiftPolynomial_tail Q hQ v N hv)) (m - N)
  rw [aeval_sequenceShift_apply] at h ⊢
  change _ = (0 : k) at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  have he : N + (m - N + j) = m + j := by omega
  simp only [Pi.mul_apply, he]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
