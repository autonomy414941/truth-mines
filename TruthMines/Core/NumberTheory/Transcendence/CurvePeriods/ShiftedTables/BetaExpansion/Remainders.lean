module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Blocks
public import TruthMines.Core.NumberTheory.Arith.Place.LocalBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalized remainders

At places where the ratio does not contract we use the prefix ending
at i. At contracting places we use a much longer prefix, with a small
error left over even after division by the weight at i.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

open Core.NumberTheory Arith Core.Combinatorics.Words Finset
open scoped Classical

variable {K : Type} [Field K] {α Z : K} {f : ℤ → K} {d : ℕ → ℤ}

/-- Remaining value, normalized so the next letter has weight one. -/
def remainder (α : K) (f : ℤ → K) (d : ℕ → ℤ) (Z : K) (i : ℕ) :=
  (Z - chunk α f d 0 i) / α ^ i

theorem remainder_split (ha : α ≠ 0) (f : ℤ → K) (d : ℕ → ℤ) (Z : K) (i m : ℕ) :
    remainder α f d Z i =
      (Z - chunk α f d 0 (i+m)) / α ^ i + chunk α f d i m := by
  rw [remainder, chunk_add, zero_add]
  field_simp
  ring

theorem remainder_add (ha : α ≠ 0) (f : ℤ → K) (d : ℕ → ℤ) (Z : K) (i m : ℕ) :
    remainder α f d Z i = chunk α f d i m + α^m * remainder α f d Z (i+m) := by
  rw [remainder_split ha f d Z i m, remainder, pow_add]
  field_simp
  ring

variable [NumberField K] {v : Place K} {D : ℝ} {i m : ℕ}

theorem noncontracting (hv : 1 ≤ v.abv α) (hz : v.abv Z ≤ D)
    (hd : ∀ k, v.abv (f (d k)) ≤ D) (i : ℕ) :
    v.abv (remainder α f d Z i) ≤ if v.IsInf then (i+1 : ℝ) * D else D := by
  have hp := one_le_pow₀ hv (n := i)
  have hpos := zero_lt_one.trans_le hp
  have h₀ : v.abv (Z / α ^ i) ≤ D := by
    rw [map_div₀,map_pow,div_le_iff₀ hpos]
    exact hz.trans (le_mul_of_one_le_right ((v.abv.nonneg _).trans hz) hp)
  have h₁ (j : ℕ) (hj : j ∈ range i) : v.abv (-(α^j * f (d j) / α^i)) ≤ D := by
    rw [v.abv.map_neg,map_div₀,map_mul,map_pow,map_pow,div_le_iff₀ hpos,mul_comm D]
    exact mul_le_mul (pow_le_pow_right₀ hv (mem_range.mp hj).le) (hd j)
      (v.abv.nonneg _) hpos.le
  rw [remainder, sub_div, sub_eq_add_neg, chunk, sum_div, ← sum_neg_distrib]
  simp only [zero_add]
  simpa only [card_range] using v.sum_with_constant_le h₀ h₁

theorem contracting (ha : α ≠ 0) (hv : v.abv α < 1) (hD : 1 ≤ D)
    (hd : ∀ k, v.abv (f (d k)) ≤ D) (hi : i ≤ m)
    (h : v.abv (Z - chunk α f d 0 m) ≤ v.abv α ^ i) :
    v.abv (remainder α f d Z i) ≤ if v.IsInf then ((m-i : ℕ) + 1 : ℝ) * D else D := by
  have h₀ : v.abv ((Z - chunk α f d 0 m) / α ^ i) ≤ D := by
    rw [map_div₀,map_pow]
    exact ((div_le_one (pow_pos (v.abv.pos ha) _)).mpr h).trans hD
  have h₁ (j : ℕ) (_hj : j ∈ range (m-i)) : v.abv (α ^ j * f (d (i+j))) ≤ D := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _)
      (by rw [map_pow]; exact pow_le_one₀ (v.abv.nonneg _) hv.le)).trans (hd _)
  rw [remainder_split ha f d Z i (m-i), Nat.add_sub_of_le hi]
  simpa only [card_range,chunk] using v.sum_with_constant_le h₀ h₁

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
