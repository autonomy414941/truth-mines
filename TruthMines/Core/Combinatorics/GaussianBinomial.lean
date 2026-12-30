-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! # Gaussian binomial coefficients

The complete homogeneous specialization on a finite tuple antidiagonal,
its Pascal recurrence, and the usual upper/lower-index polynomial form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Combinatorics.GaussianBinomial

open scoped BigOperators
open Polynomial

variable {R : Type*} [CommSemiring R]

/-- The rectangular-index Gaussian coefficient `[e + m choose m]_x` evaluated at `x`,
the complete homogeneous sum on `1,x,...,x^m`. For upper/lower indices use
`gaussianBinomialPoly` (including the zero convention outside the triangle). -/
def qBinom (e m : ℕ) (x : R) : R :=
  ∑ d ∈ Finset.finAntidiagonal (m + 1) e,
    x ^ (∑ i : Fin (m + 1), (i : ℕ) * d i)

@[simp]
theorem qBinom_zero_left (m : ℕ) (x : R) : qBinom 0 m x = 1 := by
  rw [qBinom]
  have hset : Finset.finAntidiagonal (m + 1) 0 = {fun _ => 0} := by
    ext d
    rw [Finset.mem_finAntidiagonal, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    constructor
    · intro h
      funext i
      exact h i (Finset.mem_univ i)
    · rintro rfl _ _
      rfl
  rw [hset, Finset.sum_singleton]
  simp

@[simp]
theorem qBinom_zero_right (e : ℕ) (x : R) : qBinom e 0 x = 1 := by
  rw [qBinom]
  have hset : Finset.finAntidiagonal 1 e = {fun _ => e} := by
    ext d
    rw [Finset.mem_finAntidiagonal, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa only [hi] using h
    · rintro rfl
      rfl
  rw [hset, Finset.sum_singleton, Fin.sum_univ_one]
  simp

/-- Weighted complete homogeneous symmetric sum `∑_{d_0 + ⋯ + d_m = e} ∏_{i=0}^m (w i)^{d_i}`. -/
private def completeHomogeneousSum {m : ℕ} (w : Fin (m + 1) → R) (e : ℕ) : R :=
  ∑ d ∈ Finset.finAntidiagonal (m + 1) e, ∏ i : Fin (m + 1), (w i) ^ (d i)

private lemma qBinom_eq_completeHomogeneousSum (e m : ℕ) (x : R) :
    qBinom e m x = completeHomogeneousSum (fun i : Fin (m + 1) => x ^ (i : ℕ)) e := by
  rw [qBinom, completeHomogeneousSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← pow_mul]
  rw [← Finset.prod_pow_eq_pow_sum]

/-- Fundamental Pascal recurrence for complete homogeneous symmetric sums by splitting
`d (Fin.last (m + 1)) = 0` versus `d (Fin.last (m + 1)) ≥ 1`. -/
private theorem completeHomogeneousSum_succ_succ {m : ℕ} (w : Fin (m + 2) → R) (e : ℕ) :
    completeHomogeneousSum w (e + 1) =
      completeHomogeneousSum (fun i : Fin (m + 1) => w i.castSucc) (e + 1) +
        w (Fin.last (m + 1)) * completeHomogeneousSum w e := by
  unfold completeHomogeneousSum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.finAntidiagonal (m + 2) (e + 1))
    (fun d => d (Fin.last (m + 1)) = 0)]
  congr 1
  · refine Finset.sum_bij (fun d _ => fun i : Fin (m + 1) => d i.castSucc) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_finAntidiagonal] at hd
      rw [Finset.mem_finAntidiagonal]
      have hsum := Fin.sum_univ_castSucc d
      rw [hd.2, add_zero] at hsum
      exact hsum.symm.trans hd.1
    · intro d₁ hd₁ d₂ hd₂ hEq
      rw [Finset.mem_filter] at hd₁ hd₂
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hEq j) i
      exact hd₁.2.trans hd₂.2.symm
    · intro d' hd'
      rw [Finset.mem_finAntidiagonal] at hd'
      let d : Fin (m + 2) → ℕ := Fin.snoc d' 0
      refine ⟨d, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_finAntidiagonal]
        refine ⟨?_, Fin.snoc_last _ _⟩
        rw [Fin.sum_univ_castSucc]
        simp [d, hd']
      · funext j
        simp [d]
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Fin.prod_univ_castSucc, hd.2, pow_zero, mul_one]
  · rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun d _ => Fin.snoc (fun i : Fin (m + 1) => d i.castSucc) (d (Fin.last (m + 1)) - 1))
      ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_finAntidiagonal] at hd
      have hpos : 1 ≤ d (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd.2
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hdSum : (∑ i, d i) = e + 1 := hd.1
      rw [Fin.sum_univ_castSucc] at hdSum
      omega
    · intro d₁ hd₁ d₂ hd₂ hEq
      rw [Finset.mem_filter] at hd₁ hd₂
      have hpos₁ : 1 ≤ d₁ (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd₁.2
      have hpos₂ : 1 ≤ d₂ (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd₂.2
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hlast := congrFun hEq (Fin.last (m + 1))
        simp only [Fin.snoc_last] at hlast
        omega
      · have hj := congrFun hEq j.castSucc
        simpa [Fin.snoc_castSucc] using hj
    · intro d' hd'
      rw [Finset.mem_finAntidiagonal] at hd'
      let d : Fin (m + 2) → ℕ :=
        Fin.snoc (fun i : Fin (m + 1) => d' i.castSucc) (d' (Fin.last (m + 1)) + 1)
      refine ⟨d, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_finAntidiagonal]
        refine ⟨?_, by simp [d]⟩
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.snoc_castSucc, Fin.snoc_last]
        have hsum := Fin.sum_univ_castSucc d'
        omega
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [d, Fin.snoc_last, Nat.add_sub_cancel]
        · simp only [d, Fin.snoc_castSucc]
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hpos : 1 ≤ d (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd.2
      conv_lhs => rw [Fin.prod_univ_castSucc]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      have hprod_eq :
          (∏ i : Fin (m + 1),
            w i.castSucc ^
              (Fin.snoc (α := fun _ => ℕ) (fun j : Fin (m + 1) => d j.castSucc)
                (d (Fin.last (m + 1)) - 1) i.castSucc)) =
          ∏ i : Fin (m + 1), w i.castSucc ^ d i.castSucc :=
        Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
      rw [hprod_eq, Fin.snoc_last]
      have hpow : w (Fin.last (m + 1)) ^ d (Fin.last (m + 1)) =
          w (Fin.last (m + 1)) * w (Fin.last (m + 1)) ^ (d (Fin.last (m + 1)) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow]
      ring

/-- Pascal's `q`-binomial recurrence. -/
theorem qBinom_succ_succ (e m : ℕ) (x : R) :
    qBinom (e + 1) (m + 1) x =
      qBinom (e + 1) m x + x ^ (m + 1) * qBinom e (m + 1) x := by
  rw [qBinom_eq_completeHomogeneousSum, qBinom_eq_completeHomogeneousSum,
    qBinom_eq_completeHomogeneousSum]
  simpa using completeHomogeneousSum_succ_succ (fun i : Fin (m + 2) => x ^ (i : ℕ)) e

/-- The constant term of every Gaussian rectangle polynomial is one. -/
@[simp]
theorem qBinom_eval_zero (e m : ℕ) : qBinom e m (0 : R) = 1 := by
  induction m generalizing e with
  | zero => exact qBinom_zero_right _ _
  | succ m ih =>
    cases e with
    | zero => exact qBinom_zero_left _ _
    | succ e =>
      rw [qBinom_succ_succ, zero_pow (Nat.succ_ne_zero _), zero_mul, add_zero, ih]

/-- The rectangular-index polynomial `[e + m choose m]_X`, with coefficients in a
commutative semiring. The upper/lower-index form is `gaussianBinomialPoly`. -/
def qBinomPoly (R : Type*) [CommSemiring R] (e m : ℕ) : R[X] :=
  qBinom e m (X : R[X])

@[simp]
theorem eval_qBinomPoly (e m : ℕ) (x : R) :
    (qBinomPoly R e m).eval x = qBinom e m x := by
  simp only [qBinomPoly, qBinom, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]

@[simp]
theorem qBinomPoly_zero_left (m : ℕ) : qBinomPoly R 0 m = 1 :=
  qBinom_zero_left _ _

@[simp]
theorem qBinomPoly_zero_right (e : ℕ) : qBinomPoly R e 0 = 1 :=
  qBinom_zero_right _ _

theorem qBinomPoly_succ_succ (e m : ℕ) :
    qBinomPoly R (e + 1) (m + 1) =
      qBinomPoly R (e + 1) m + (X : R[X]) ^ (m + 1) * qBinomPoly R e (m + 1) :=
  qBinom_succ_succ _ _ _

/-- The usual upper/lower-index Gaussian polynomial `[n choose k]_X`,
zero outside the range `k ≤ n`. -/
def gaussianBinomialPoly (R : Type*) [CommSemiring R] (n k : ℕ) : R[X] :=
  if k ≤ n then qBinomPoly R (n - k) k else 0

@[simp]
theorem gaussianBinomialPoly_zero_right (n : ℕ) :
    gaussianBinomialPoly R n 0 = 1 := by
  simp [gaussianBinomialPoly]

theorem gaussianBinomialPoly_of_gt {n k : ℕ} (h : n < k) :
    gaussianBinomialPoly R n k = 0 := by
  simp [gaussianBinomialPoly, Nat.not_le.mpr h]

@[simp]
theorem gaussianBinomialPoly_self (n : ℕ) :
    gaussianBinomialPoly R n n = 1 := by
  simp [gaussianBinomialPoly]

/-- The standard Gaussian Pascal recurrence, valid also outside the triangular range. -/
theorem gaussianBinomialPoly_succ_succ (n k : ℕ) :
    gaussianBinomialPoly R (n + 1) (k + 1) =
      (X : R[X]) ^ (k + 1) * gaussianBinomialPoly R n (k + 1) +
        gaussianBinomialPoly R n k := by
  by_cases h : k + 1 ≤ n
  · have h₁ : k + 1 ≤ n + 1 := by omega
    have hk : k ≤ n := by omega
    simp only [gaussianBinomialPoly, ite_eq_left h₁, ite_eq_left h, ite_eq_left hk]
    rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega,
      show n - k = (n - (k + 1)) + 1 by omega, qBinomPoly_succ_succ, add_comm]
  · by_cases hk : k ≤ n
    · have hn : n = k := by omega
      subst n
      rw [gaussianBinomialPoly_self, gaussianBinomialPoly_of_gt (Nat.lt_succ_self k),
        gaussianBinomialPoly_self, mul_zero, zero_add]
    · have h₁ : n + 1 < k + 1 := by omega
      rw [gaussianBinomialPoly_of_gt h₁, gaussianBinomialPoly_of_gt (by omega : n < k + 1),
        gaussianBinomialPoly_of_gt (by omega : n < k), mul_zero, add_zero]

end TruthMines.Core.Combinatorics.GaussianBinomial
