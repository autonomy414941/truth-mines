-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers
public import TruthMines.Core.NumberTheory.Transcendence.Shared.IntegerSiegel
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Rational integer constraints and linearly growing Siegel systems

The existing finite rational matrix reduction to the native integer Siegel bound.
The row and column counts may grow linearly, with a uniform exponential bound.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared.RationalConstraints

open Finset TruthMines.Core.NumberTheory.Transcendence.Shared
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers

private lemma count_bound {u v : ℕ} (hu : u < v) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℕ, 0 < t →
      (4 * ((↑(v*t) : ℝ) * (C^t * B^t)) + 1) ^ (u*t) < (B^t) ^ (v*t) := by
  let F : ℝ := (4*v+1) * 2 * C
  have hc : 0 < C := by linarith
  have hv : 1 ≤ 4*(v : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hf : 1 < F := by unfold F; nlinarith
  let B := F^(u+1)
  have hb : 1 ≤ B := one_le_pow₀ hf.le
  refine ⟨B, hb, fun t ht => ?_⟩
  have ht' : (t : ℝ) ≤ 2^t := by exact_mod_cast t.lt_two_pow_self.le
  have hp : (4 * ((↑(v*t) : ℝ) * (C^t * B^t)) + 1) ≤ (F*B)^t := by
    have hu' : 1 ≤ (t : ℝ) * (C^t * B^t) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast ht)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hb))
    calc
      _ ≤ (4*(v : ℝ)+1) * (t : ℝ) * C^t * B^t := by push_cast; linarith
      _ ≤ (4*(v : ℝ)+1)^t * 2^t * C^t * B^t := by
        gcongr
        exact le_self_pow₀ hv ht.ne'
      _ = (F*B)^t := by simp only [F, mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hp _).trans_lt ?_
  unfold B
  rw [← pow_succ', ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  apply pow_lt_pow_right₀ hf
  have hu' : (u+1+1)*u < (u+1)*v := by nlinarith
  calc
    _ = (u+1+1)*u*(t*t) := by ring
    _ < (u+1)*v*(t*t) := Nat.mul_lt_mul_of_pos_right hu' (by positivity)
    _ = _ := by ring

/-- Fixed linear slack in the number of columns allows exponential size,
uniformly in t, even though the row and column counts grow with t. -/
lemma small_solution {u v : ℕ} (hu : u < v) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℕ, 0 < t →
      ∀ (I J : Type) [Fintype I] [Fintype J], Fintype.card I = u*t → Fintype.card J = v*t →
      ∀ a : I → J → ℚ, (∀ i j, a i j ∈ integers) → (∀ i j, ‖a i j‖ ≤ C^t) →
      ∃ x : J → ℤ, x ≠ 0 ∧ (∀ j, ‖(x j : ℚ)‖ ≤ B^t) ∧ (∀ i, ∑ j, a i j * x j = 0) := by
  obtain ⟨B, hb, hB⟩ := count_bound hu hC
  refine ⟨B, hb, ?_⟩
  intro t ht I J _ _ hi hj a ha hc
  choose z hz using fun i j => Subring.mem_bot.mp (ha i j)
  have hz' (i j) : |(z i j : ℝ)| ≤ C^t := by
    have he := hc i j
    rwa [← hz, Int.norm_cast_rat, Int.norm_eq_abs] at he
  have hcp : 0 ≤ C := zero_le_one.trans hC
  have hbp : 0 ≤ B := zero_le_one.trans hb
  obtain ⟨x, hx, hx', hzx⟩ := integer_siegel z (by positivity) (B := B^t) (by positivity) hz'
    (by rw [hi, hj]; exact hB t ht)
  refine ⟨x, hx, fun j => ?_, fun i => ?_⟩
  · rw [Int.norm_cast_rat, Int.norm_eq_abs]
    exact hx' j
  · simp_rw [← hz]
    exact_mod_cast hzx i

end TruthMines.Core.NumberTheory.Transcendence.Shared.RationalConstraints
