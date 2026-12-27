-- SPDX-License-Identifier: MIT
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaussian q-binomial identities

Finite simplex evaluations and Pascal recurrence, together with the coefficient shift
used to pass from unrestricted to reduced ideal-counting series.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial
open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Arith

/-! ### 1. Simplex Finset Bijections & Pascal's `q`-Binomial Recurrence -/

/-- The finite index set of `(m + 1)`-tuples of natural numbers summing to `e`. -/
def simplexFinset (e m : ℕ) : Finset (Fin (m + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (e + 1)).filter
    fun d => (∑ i : Fin (m + 1), d i) = e

lemma qBinom_eq_sum_simplex (e m : ℕ) (x : ℂ) :
    qBinom e m x = ∑ d ∈ simplexFinset e m, x ^ (∑ i : Fin (m + 1), (i : ℕ) * d i) :=
  rfl

lemma mem_simplexFinset_iff {e m : ℕ} {d : Fin (m + 1) → ℕ} :
    d ∈ simplexFinset e m ↔ (∑ i : Fin (m + 1), d i) = e := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hle : d i ≤ ∑ j : Fin (m + 1), d j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

@[simp]
theorem qBinom_zero_left (m : ℕ) (x : ℂ) : qBinom 0 m x = 1 := by
  rw [qBinom_eq_sum_simplex]
  have hset : simplexFinset 0 m = {fun _ => 0} := by
    ext d
    rw [mem_simplexFinset_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    constructor
    · intro h
      funext i
      exact h i (Finset.mem_univ i)
    · rintro rfl _ _
      rfl
  rw [hset, Finset.sum_singleton]
  simp

@[simp]
theorem qBinom_zero_right (e : ℕ) (x : ℂ) : qBinom e 0 x = 1 := by
  rw [qBinom_eq_sum_simplex]
  have hset : simplexFinset e 0 = {fun _ => e} := by
    ext d
    rw [mem_simplexFinset_iff, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro h
      funext i
      fin_cases i
      exact h
    · rintro rfl
      rfl
  rw [hset, Finset.sum_singleton, Fin.sum_univ_one]
  simp

/-- Weighted complete homogeneous symmetric sum `∑_{d_0 + ⋯ + d_m = e} ∏_{i=0}^m (w i)^{d_i}`. -/
def completeHomogeneousSum {m : ℕ} (w : Fin (m + 1) → ℂ) (e : ℕ) : ℂ :=
  ∑ d ∈ simplexFinset e m, ∏ i : Fin (m + 1), (w i) ^ (d i)

lemma qBinom_eq_completeHomogeneousSum (e m : ℕ) (x : ℂ) :
    qBinom e m x = completeHomogeneousSum (fun i : Fin (m + 1) => x ^ (i : ℕ)) e := by
  rw [qBinom_eq_sum_simplex, completeHomogeneousSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← pow_mul]
  rw [← Finset.prod_pow_eq_pow_sum]

/-- Fundamental Pascal recurrence for complete homogeneous symmetric sums by splitting
`d (Fin.last (m + 1)) = 0` versus `d (Fin.last (m + 1)) ≥ 1`. -/
theorem completeHomogeneousSum_succ_succ {m : ℕ} (w : Fin (m + 2) → ℂ) (e : ℕ) :
    completeHomogeneousSum w (e + 1) =
      completeHomogeneousSum (fun i : Fin (m + 1) => w i.castSucc) (e + 1) +
        w (Fin.last (m + 1)) * completeHomogeneousSum w e := by
  classical
  unfold completeHomogeneousSum
  rw [← Finset.sum_filter_add_sum_filter_not (simplexFinset (e + 1) (m + 1))
    (fun d => d (Fin.last (m + 1)) = 0)]
  congr 1
  · refine Finset.sum_bij (fun d _ => fun i : Fin (m + 1) => d i.castSucc) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, mem_simplexFinset_iff] at hd
      rw [mem_simplexFinset_iff]
      have hsum := Fin.sum_univ_castSucc d
      rw [hd.2, add_zero] at hsum
      exact hsum.symm.trans hd.1
    · intro d₁ hd₁ d₂ hd₂ hEq
      rw [Finset.mem_filter] at hd₁ hd₂
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hEq j) i
      exact hd₁.2.trans hd₂.2.symm
    · intro d' hd'
      rw [mem_simplexFinset_iff] at hd'
      let d : Fin (m + 2) → ℕ := Fin.snoc d' 0
      refine ⟨d, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_simplexFinset_iff]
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
      rw [Finset.mem_filter, mem_simplexFinset_iff] at hd
      have hpos : 1 ≤ d (Fin.last (m + 1)) := Nat.pos_of_ne_zero hd.2
      rw [mem_simplexFinset_iff, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hsum := Fin.sum_univ_castSucc d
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
      rw [mem_simplexFinset_iff] at hd'
      let d : Fin (m + 2) → ℕ :=
        Fin.snoc (fun i : Fin (m + 1) => d' i.castSucc) (d' (Fin.last (m + 1)) + 1)
      refine ⟨d, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_simplexFinset_iff]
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
theorem qBinom_succ_succ (e m : ℕ) (x : ℂ) :
    qBinom (e + 1) (m + 1) x =
      qBinom (e + 1) m x + x ^ (m + 1) * qBinom e (m + 1) x := by
  rw [qBinom_eq_completeHomogeneousSum, qBinom_eq_completeHomogeneousSum,
    qBinom_eq_completeHomogeneousSum]
  simpa using completeHomogeneousSum_succ_succ (fun i : Fin (m + 2) => x ^ (i : ℕ)) e

/-! ### 2. Power-series coefficient shift -/

lemma powerSeries_one_sub_C_mul_X_mul_mk (α : ℂ) (f : ℕ → ℂ) :
    ((1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ) * PowerSeries.mk f) =
      PowerSeries.mk (fun k => match k with
        | 0 => f 0
        | e + 1 => f (e + 1) - α * f e) := by
  ext k
  cases k with
  | zero =>
    simp [sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ e =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
