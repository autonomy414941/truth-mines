module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

/-- The positive quadratic weights of the deformed window with ℓ edges. -/
noncomputable def weight (ℓ j : ℕ) : ℝ := ((j : ℝ) + 1) * ((ℓ : ℝ) - j)

theorem weight_pos {ℓ j : ℕ} (h : j < ℓ) : 0 < weight ℓ j :=
  mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast h))

private noncomputable def moment (p ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ℓ, ((j : ℝ) + 1) ^ p

private theorem moment_one (ℓ : ℕ) : moment 1 ℓ = (ℓ : ℝ) * (ℓ + 1) / 2 := by
  induction ℓ with
  | zero => norm_num [moment]
  | succ ℓ ih =>
    simp only [moment] at ih
    rw [moment, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem moment_two (ℓ : ℕ) :
    moment 2 ℓ = (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) / 6 := by
  induction ℓ with
  | zero => norm_num [moment]
  | succ ℓ ih =>
    simp only [moment] at ih
    rw [moment, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem moment_three (ℓ : ℕ) : moment 3 ℓ = ((ℓ : ℝ) * (ℓ + 1) / 2) ^ 2 := by
  induction ℓ with
  | zero => norm_num [moment]
  | succ ℓ ih =>
    simp only [moment] at ih
    rw [moment, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem moment_four (ℓ : ℕ) :
    moment 4 ℓ = (ℓ : ℝ) * (ℓ + 1) * (2 * ℓ + 1) * (3 * (ℓ : ℝ) ^ 2 + 3 * ℓ - 1) / 30 := by
  induction ℓ with
  | zero => norm_num [moment]
  | succ ℓ ih =>
    simp only [moment] at ih
    rw [moment, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem weight_sum (ℓ : ℕ) :
    (∑ j ∈ Finset.range ℓ, weight ℓ j) = (ℓ : ℝ) * (ℓ + 1) * (ℓ + 2) / 6 := by
  calc
    _ = ∑ j ∈ Finset.range ℓ, (((ℓ : ℝ) + 1) * ((j : ℝ) + 1) - ((j : ℝ) + 1) ^ 2) :=
      Finset.sum_congr rfl fun j _ => by dsimp only [weight]; ring
    _ = ((ℓ : ℝ) + 1) * moment 1 ℓ - moment 2 ℓ := by
      simp only [moment, pow_one, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [moment_one, moment_two]; ring

theorem weight_square_sum (ℓ : ℕ) :
    (∑ j ∈ Finset.range ℓ, weight ℓ j ^ 2) =
      (ℓ : ℝ) * (ℓ + 1) * (ℓ + 2) * ((ℓ : ℝ) ^ 2 + 2 * ℓ + 2) / 30 := by
  calc
    _ = ∑ j ∈ Finset.range ℓ, (((ℓ : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 -
        2 * ((ℓ : ℝ) + 1) * ((j : ℝ) + 1) ^ 3 + ((j : ℝ) + 1) ^ 4) :=
      Finset.sum_congr rfl fun j _ => by dsimp only [weight]; ring
    _ = ((ℓ : ℝ) + 1) ^ 2 * moment 2 ℓ -
        2 * ((ℓ : ℝ) + 1) * moment 3 ℓ + moment 4 ℓ := by
      simp only [moment, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [moment_two, moment_three, moment_four]; ring

/-- The coefficient contributed by two window edges at the given distance. -/
noncomputable def overlap (ℓ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (ℓ - k), weight ℓ j * weight ℓ (j + k)

theorem overlap_zero (ℓ : ℕ) : overlap ℓ 0 = ∑ j ∈ Finset.range ℓ, weight ℓ j ^ 2 := by
  simp only [overlap, Nat.sub_zero, Nat.add_zero, pow_two]

theorem overlap_nonneg (ℓ k : ℕ) : 0 ≤ overlap ℓ k := by
  apply Finset.sum_nonneg
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact mul_nonneg (weight_pos (by omega)).le (weight_pos (by omega)).le

theorem overlap_closed {ℓ k : ℕ} (hk : k ≤ ℓ) :
    let m : ℝ := (ℓ - k : ℕ)
    overlap ℓ k = m * (m + 1) * (m + 2) *
      (m ^ 2 + 2 * m + 2 + 5 * k * (ℓ + 1)) / 30 := by
  let m : ℕ := ℓ - k
  have hCast : (ℓ : ℝ) = (m : ℝ) + k := by exact_mod_cast (Nat.sub_add_cancel hk).symm
  change (∑ j ∈ Finset.range m, weight ℓ j * weight ℓ (j + k)) = _
  calc
    _ = ∑ j ∈ Finset.range m, (weight m j ^ 2 + (k : ℝ) * (ℓ + 1) * weight m j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [weight, Nat.cast_add]
      rw [hCast]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, weight_square_sum, weight_sum, m]
      ring

theorem overlap_succ_le (ℓ k : ℕ) : overlap ℓ (k + 1) ≤ overlap ℓ k := by
  by_cases hk : k < ℓ
  · have hsub : ℓ - (k + 1) = ℓ - k - 1 := by omega
    have hz : (1 : ℕ) ≤ ℓ - k := by omega
    let m : ℝ := (ℓ - k : ℕ)
    have hCast : (ℓ : ℝ) = m + k := by
      change (ℓ : ℝ) = ((ℓ - k : ℕ) : ℝ) + k
      exact_mod_cast (Nat.sub_add_cancel hk.le).symm
    have hdiff : ((ℓ - (k + 1) : ℕ) : ℝ) = m - 1 := by
      rw [hsub, Nat.cast_sub hz, Nat.cast_one]
    have hEq : overlap ℓ k - overlap ℓ (k + 1) =
        m * (m + 1) * (2 * m * k + m + 3 * (k : ℝ) ^ 2 + 4 * k + 2) / 6 := by
      rw [overlap_closed hk.le, overlap_closed (Nat.succ_le_of_lt hk)]
      rw [hdiff]
      change m * (m + 1) * (m + 2) * (m ^ 2 + 2 * m + 2 + 5 * k * (ℓ + 1)) / 30 -
        (m - 1) * (m - 1 + 1) * (m - 1 + 2) *
          ((m - 1) ^ 2 + 2 * (m - 1) + 2 + 5 * ((k + 1 : ℕ) : ℝ) * (ℓ + 1)) / 30 = _
      push_cast
      rw [hCast]
      ring
    apply sub_nonneg.mp
    rw [hEq]
    have hm : 0 ≤ m := by dsimp only [m]; positivity
    positivity
  · simp [overlap, Nat.sub_eq_zero_of_le (by omega : ℓ ≤ k), Nat.sub_eq_zero_of_le (by omega : ℓ ≤ k + 1)]

theorem overlap_le_one (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) : overlap ℓ k ≤ overlap ℓ 1 :=
  (antitone_nat_of_succ_le (overlap_succ_le ℓ)) hk

theorem overlap_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    overlap ℓ 1 = (ℓ : ℝ) * (ℓ + 1) * (ℓ + 2) * ((ℓ : ℝ) - 1) * (ℓ + 3) / 30 := by
  rw [overlap_closed hℓ]
  push_cast [Nat.cast_sub hℓ]
  ring

theorem overlap_zero_sub_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    overlap ℓ 0 - overlap ℓ 1 = ∑ j ∈ Finset.range ℓ, weight ℓ j := by
  rw [overlap_zero, overlap_one hℓ, weight_square_sum, weight_sum]
  ring

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
