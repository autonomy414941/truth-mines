module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Retaining the spherical factor on the two-sheet prism

A vertex of half-degree s with a rung of multiplicity l can pay
for each increment beyond max(1,l). These gains also pay for a
reduction of the horizontal weight at large rung degree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismTilt

open Finset

def sphere (s : ℕ) : ℝ := 2^s / (Nat.factorial (s+1) : ℝ)

def extra (s l : ℕ) : ℕ := s - max 1 l

@[simp] theorem sphere_zero : sphere 0 = 1 := by norm_num [sphere]

@[simp] theorem sphere_one : sphere 1 = 1 := by norm_num [sphere, Nat.factorial]

theorem sphere_pos (s : ℕ) : 0 < sphere s := by
  unfold sphere
  positivity

theorem recurrence (s : ℕ) : ((s : ℝ)+2)*sphere (s+1) = 2*sphere s := by
  unfold sphere
  rw [Nat.factorial_succ (s+1), pow_succ]
  push_cast
  field_simp
  ring

variable {a y : ℝ}

theorem step (s : ℕ) (hs : 1 ≤ s) (ha : 0 ≤ a) (hy : 2*a ≤ 3*y) :
    sphere (s+1)*a ≤ sphere s*y := by
  have hh : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have h := mul_le_mul_of_nonneg_right hh (mul_nonneg (sphere_pos (s+1)).le ha)
  linarith only [h, mul_le_mul_of_nonneg_left hy (sphere_pos s).le,
    congrArg (fun z : ℝ => z*a) (recurrence s)]

theorem many (l k : ℕ) (hl : 1 ≤ l) (ha : 0 ≤ a) (hy : 2*a ≤ 3*y) :
    sphere (l+k)*a^k ≤ sphere l*y^k := by
  have hp : 0 ≤ y := by linarith only [ha, hy]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (sphere (l+k+1)*a)*a^k := by
        rw [pow_succ a, mul_comm (a^k), ← mul_assoc]
        rfl
      _ ≤ (sphere (l+k)*y)*a^k := by
        exact mul_le_mul_of_nonneg_right (step (l+k) (by omega) ha hy) (pow_nonneg ha k)
      _ = (sphere (l+k)*a^k)*y := by ring
      _ ≤ _ := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih hp

theorem vertex (s l : ℕ) (hl : l ≤ s) (ha : 0 ≤ a) (hy : 2*a ≤ 3*y) :
    sphere s * a^(extra s l) ≤ sphere l * y^(extra s l) := by
  by_cases hs : s = 0
  · have he : l = 0 := by omega
    simp [he, hs, extra]
  have h := many (max 1 l) (extra s l) (by omega) ha hy
  have e : max 1 l + extra s l = s := by unfold extra; omega
  have m : sphere (max 1 l) = sphere l := by
    by_cases h : l = 0
    · simp [h]
    · rw [max_eq_right (by omega)]
  rwa [e,m] at h

theorem rung (l : ℕ) : sphere l ≤ (2/3:ℝ)^(l-1) := by
  have h := vertex l 0 (Nat.zero_le _) (a := 1) (y := 2/3) (by norm_num) (by norm_num)
  simpa [extra] using h

variable {I : Type*} [Fintype I]

theorem sheet (s l : I → ℕ) (hl : ∀ i, l i ≤ s i) (ha : 0 ≤ a) (hy : 2*a ≤ 3*y) :
    (∏ i, sphere (s i)) * a^(∑ i, extra (s i) (l i)) ≤
    (∏ i, sphere (l i)) * y^(∑ i, extra (s i) (l i)) := by
  simp only [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (sphere_pos _).le (pow_nonneg ha _))
    (fun i _ => vertex _ _ (hl i) ha hy)

theorem rungs (l : I → ℕ) :
    (∏ i, sphere (l i)) ≤ (2/3:ℝ)^(∑ i, (l i - 1)) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => (sphere_pos _).le) (fun i _ => rung (l i))

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismTilt
