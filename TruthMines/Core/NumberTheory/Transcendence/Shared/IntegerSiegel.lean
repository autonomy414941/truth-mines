-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba) for TruthMines.Core.
-- Modified to count one real coordinate for each integral constraint.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A pigeonhole bound for homogeneous integer systems -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared

open Finset

variable {I J : Type*}

private lemma exists_close [Fintype I] [Fintype J] (f : I → J → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ i j, |f i j| ≤ A)
    (hc : (4*A+1) ^ Fintype.card J < (Fintype.card I : ℝ)) :
    ∃ x y, x ≠ y ∧ ∀ j, |f x j - f y j| < 1 := by
  classical
  let n := ⌊4*A⌋₊ + 1
  let bucket (u : ℝ) (h : |u| ≤ A) : Fin n :=
    ⟨⌊2*(u+A)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [le_abs_self u]))⟩
  have close (u v hu hv) (h : bucket u hu = bucket v hv) : |u-v| < 1/2 := by
    obtain ⟨u1,u2⟩ := abs_le.mp hu
    obtain ⟨v1,v2⟩ := abs_le.mp hv
    have u3 := Nat.floor_le (show 0 ≤ 2*(u+A) by linarith)
    have v3 := Nat.floor_le (show 0 ≤ 2*(v+A) by linarith)
    have u4 := Nat.lt_floor_add_one (2*(u+A))
    have v4 := Nat.lt_floor_add_one (2*(v+A))
    rw [show ⌊2*(u+A)⌋₊ = ⌊2*(v+A)⌋₊ from congrArg Fin.val h] at u3 u4
    rw [abs_lt]
    constructor <;> linarith
  let b i j := bucket _ (hf i j)
  have hbc : Fintype.card (J → Fin n) < Fintype.card I := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.cast_lt (α := ℝ), Nat.cast_pow]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ _) hc
    unfold n
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt b hbc
  refine ⟨x, y, hne, fun j => ?_⟩
  linarith [close _ _ (hf x j) (hf y j) (congrFun hxy j)]

/-- A nonzero integer vector of prescribed size annihilating the rows.
The exponent on the left counts each row once. -/
lemma integer_siegel [Fintype I] [Fintype J] (a : I → J → ℤ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i j, |(a i j : ℝ)| ≤ A)
    (hc : (4 * (Fintype.card J * (A * B)) + 1) ^ Fintype.card I <
      B ^ Fintype.card J) :
    ∃ x : J → ℤ, x ≠ 0 ∧ (∀ j, |(x j : ℝ)| ≤ B) ∧ (∀ i, ∑ j, a i j * x j = 0) := by
  classical
  let n := ⌊B⌋₊ + 1
  have hb (u : Fin n) : (u.val : ℝ) ≤ B :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ u.isLt)).trans (Nat.floor_le hB)
  let f (x : J → Fin n) (r : I) : ℝ := ∑ j, (a r j : ℝ) * (x j).val
  have hf x r : |f x r| ≤ Fintype.card J * (A * B) := by
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (ha _ _) (hb _) (by positivity) hA
  obtain ⟨x, y, hne, hxy⟩ := exists_close f (by positivity) hf (by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact hc.trans_le (pow_le_pow_left₀ hB
      (by simpa [n] using (Nat.lt_floor_add_one B).le) _))
  refine ⟨fun j => (x j).val - (y j).val, ?_, ?_, fun i => ?_⟩
  · intro h
    exact hne (funext fun j => Fin.ext (by simpa [sub_eq_zero] using congrFun h j))
  · intro j
    push_cast
    rw [abs_le]
    constructor <;> linarith [hb (x j), hb (y j)]
  · apply Int.abs_lt_one_iff.mp
    rw [← Int.cast_lt (R := ℝ), Int.cast_abs]
    push_cast
    simp only [mul_sub, sum_sub_distrib]
    exact hxy i

end TruthMines.Core.NumberTheory.Transcendence.Shared
