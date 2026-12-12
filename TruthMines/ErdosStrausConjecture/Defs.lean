import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Erdős–Straus and Sierpiński Conjectures

This module defines the cleared-denominator Egyptian fraction predicates
`HasEgyptianThreeRep` and `HasEgyptianTwoRep`, the Erdős–Straus (`k = 4`)
and Sierpiński (`k = 5`) instances `ErdosStrausAt` and `SierpinskiAt`,
Mordell's six exceptional residue classes modulo `840`, and the Type I / Type II
witness predicates for prime denominators.
-/

namespace TruthMines.ErdosStrausConjecture

/-- Cleared-denominator representation `k / n = 1 / x + 1 / y + 1 / z` with `x, y, z > 0`. -/
def HasEgyptianThreeRep (k n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ k * x * y * z = n * (y * z + x * z + x * y)

/-- Cleared-denominator representation `a / b = 1 / y + 1 / z` with `y, z > 0`. -/
def HasEgyptianTwoRep (a b : ℕ) : Prop :=
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ a * y * z = b * (y + z)

/-- The Erdős–Straus predicate at `n`: `4 / n = 1 / x + 1 / y + 1 / z`. -/
def ErdosStrausAt (n : ℕ) : Prop :=
  HasEgyptianThreeRep 4 n

/-- The Sierpiński predicate at `n`: `5 / n = 1 / x + 1 / y + 1 / z`. -/
def SierpinskiAt (n : ℕ) : Prop :=
  HasEgyptianThreeRep 5 n

/-- The six quadratic-residue classes coprime to `840` in `[0, 840)`:
`{1, 121, 169, 289, 361, 529}`. -/
def IsMordellExceptionalModEightForty (r : ℕ) : Prop :=
  r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529

/-- Ordered Type I witness for prime `p`: `p ∤ y` (so `p` divides only `z`). -/
def TypeOneWitness (p x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = p * (y * z + x * z + x * y) ∧ ¬ p ∣ y

/-- Ordered Type II witness for prime `p`: `p ∣ y` (so `p` divides both `y` and `z`). -/
def TypeTwoWitness (p x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = p * (y * z + x * z + x * y) ∧ p ∣ y

theorem hasEgyptianThreeRep_iff_rat {k n : ℕ} (hn : 0 < n) :
    HasEgyptianThreeRep k n ↔
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        (k : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    have hq : ((k * x * y * z : ℕ) : ℚ) = ((n * (y * z + x * z + x * y) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    field_simp [hn', hx', hy', hz']
    linear_combination hq
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    have hq : (k : ℚ) * (x : ℚ) * (y : ℚ) * (z : ℚ) =
        (n : ℚ) * ((y : ℚ) * (z : ℚ) + (x : ℚ) * (z : ℚ) + (x : ℚ) * (y : ℚ)) := by
      field_simp [hn', hx', hy', hz'] at h
      linear_combination h
    exact_mod_cast hq

theorem hasEgyptianTwoRep_iff_rat {a b : ℕ} (hb : 0 < b) :
    HasEgyptianTwoRep a b ↔
      ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
        (a : ℚ) / (b : ℚ) = 1 / (y : ℚ) + 1 / (z : ℚ) := by
  constructor
  · rintro ⟨y, z, hy, hz, h⟩
    refine ⟨y, z, hy, hz, ?_⟩
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    have hq : ((a * y * z : ℕ) : ℚ) = ((b * (y + z) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    field_simp [hb', hy', hz']
    linear_combination hq
  · rintro ⟨y, z, hy, hz, h⟩
    refine ⟨y, z, hy, hz, ?_⟩
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    have hq : (a : ℚ) * (y : ℚ) * (z : ℚ) = (b : ℚ) * ((y : ℚ) + (z : ℚ)) := by
      field_simp [hb', hy', hz'] at h
      linear_combination h
    exact_mod_cast hq

/-- Scaling invariance: a representation for `n` lifts to any positive multiple `m * n`. -/
theorem hasEgyptianThreeRep_mul_left {k n m : ℕ} (hm : 0 < m)
    (h : HasEgyptianThreeRep k n) : HasEgyptianThreeRep k (m * n) := by
  rcases h with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨m * x, m * y, m * z, Nat.mul_pos hm hx, Nat.mul_pos hm hy, Nat.mul_pos hm hz, ?_⟩
  have h1 : k * (m * x) * (m * y) * (m * z) = m ^ 3 * (k * x * y * z) := by ring
  have h2 : (m * n) * (m * y * (m * z) + m * x * (m * z) + m * x * (m * y)) =
      m ^ 3 * (n * (y * z + x * z + x * y)) := by ring
  rw [h1, h2, heq]

/-- Divisor lifting: if `d ∣ n` with `0 < n` and `HasEgyptianThreeRep k d`, then `HasEgyptianThreeRep k n`. -/
theorem hasEgyptianThreeRep_of_dvd {k d n : ℕ} (hn : 0 < n) (hdn : d ∣ n)
    (h : HasEgyptianThreeRep k d) : HasEgyptianThreeRep k n := by
  rcases hdn with ⟨m, rfl⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hn
    · exact hm
  rw [Nat.mul_comm]
  exact hasEgyptianThreeRep_mul_left hm h

/-- Divisor lifting specialized to `ErdosStrausAt`. -/
theorem erdosStrausAt_of_dvd {d n : ℕ} (hn : 0 < n) (hdn : d ∣ n)
    (h : ErdosStrausAt d) : ErdosStrausAt n :=
  hasEgyptianThreeRep_of_dvd hn hdn h

/-- Small base cases for `ErdosStrausAt`. -/
theorem erdosStrausAt_two : ErdosStrausAt 2 :=
  ⟨1, 2, 2, by omega, by omega, by omega, by norm_num⟩

theorem erdosStrausAt_three : ErdosStrausAt 3 :=
  ⟨1, 6, 6, by omega, by omega, by omega, by norm_num⟩

theorem erdosStrausAt_five : ErdosStrausAt 5 :=
  ⟨2, 4, 20, by omega, by omega, by omega, by norm_num⟩

theorem erdosStrausAt_seven : ErdosStrausAt 7 :=
  ⟨2, 15, 210, by omega, by omega, by omega, by norm_num⟩

/-- Base cases for `SierpinskiAt`. -/
theorem sierpinskiAt_two : SierpinskiAt 2 :=
  ⟨1, 1, 2, by omega, by omega, by omega, by norm_num⟩

theorem sierpinskiAt_three : SierpinskiAt 3 :=
  ⟨1, 2, 6, by omega, by omega, by omega, by norm_num⟩

end TruthMines.ErdosStrausConjecture
