/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Prefix

/-!
# Choosing logarithmic indices with a uniform error

The upper and lower bounds use different integers, each within an
absolute constant of the logarithm to base q. The auxiliary square
bounds are uniform over all alphabets.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {q n k : ℕ}

/-- Alphabet logarithm, with real value. -/
def alphabetLog (q n : ℕ) : ℝ := Real.log n / Real.log q

lemma log_bounds (hq : 2 ≤ q) {i : ℕ} (hi : q^i ≤ n) :
    (i:ℝ) ≤ alphabetLog q n := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  rw [alphabetLog, le_div_iff₀ (Real.log_pos hq'), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hi)

lemma log_bounds' (hq : 2 ≤ q) (hn : 1 ≤ n) {i : ℕ} (hi : n ≤ q^i) :
    alphabetLog q n ≤ (i:ℝ) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  rw [alphabetLog, div_le_iff₀ (Real.log_pos hq'), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hi)

private lemma square_vs_power (hk : 10 ≤ k) :
    2*(k+11)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

lemma upper_index (hq : 2 ≤ q) (hn : 1024 ≤ n) :
    ∃ k : ℕ, (k:ℝ) ≤ alphabetLog q n + 1 ∧ 2*(k+10)^2 ≤ n ∧
      (1/(q:ℝ))^k ≤ 1/n := by
  let k := Nat.clog q n
  have hk : 1 ≤ k := Nat.clog_pos hq (by omega)
  have hlo : q^(k-1) < n := Nat.pow_pred_clog_lt_self hq (by omega)
  have hhi : n ≤ q^k := Nat.le_pow_clog hq _
  refine ⟨k,?_,?_,?_⟩
  · have := log_bounds hq hlo.le
    rw [Nat.cast_sub hk, Nat.cast_one] at this
    linarith
  · by_cases hs : k ≤ 10
    · nlinarith
    · have h := (square_vs_power (k := k-1) (by omega)).trans
        ((Nat.pow_le_pow_left hq (k-1)).trans hlo.le)
      rwa [show k-1+11 = k+10 by omega] at h
  · rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hhi)

lemma lower_index (hq : 2 ≤ q) (hn : 1024 ≤ n) :
    ∃ k : ℕ, alphabetLog q n ≤ (k:ℝ)+3 ∧ 5*(k+1)+1 ≤ n ∧
      4*q^k ≤ n ∧ n ≤ 4*q^(k+1) := by
  let k := Nat.log q (n/4)
  have hlo : 4*q^k ≤ n := by
    have := Nat.pow_log_le_self q (show n/4 ≠ 0 by omega)
    unfold k
    omega
  have hhi : n ≤ 4*q^(k+1) := by
    have : n/4 < q^(k+1) := Nat.lt_pow_succ_log_self hq (n/4)
    omega
  refine ⟨k,?_,?_,hlo,hhi⟩
  · have hh : n ≤ q^(k+3) := by
      rw [show k+3=k+1+2 by omega, pow_add, mul_comm]
      exact hhi.trans (Nat.mul_le_mul_right _ (by nlinarith))
    simpa using log_bounds' hq (by omega : 1 ≤ n) hh
  · by_cases hs : k < 10
    · omega
    · have hh := (square_vs_power (k := k) (by omega)).trans (Nat.pow_le_pow_left hq _)
      nlinarith

end

end TruthMines.NonOverlappingCodes.SecondOrder
