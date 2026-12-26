module

public import TruthMines.Results.SixTermProgressions.Norm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability within a strip

A linear combination of fourth and second differences of the squared
norm controls the first two steps in each individual quadratic row.
This avoids extrapolating polynomials to a growing interval.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.SixTermProgressions
open SevenTermProgressions

def precision (d : ℕ) : ℤ := 10^20 * ((d : ℤ)+1)

def mass (d : ℕ) (g : ℕ → Seq) (i : ℕ) := ∑ j ∈ range d, (g j i)^2

variable {p L : ℤ} {d j : ℕ} {g : ℕ → Seq}

theorem mass_bound (h : ∀ j < d, 0 ≤ g j 0 ∧ g j 0 < 12*p) :
    0 ≤ mass d g 0 ∧ mass d g 0 ≤ d*(12*p)^2 := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  have H := sum_le_sum (s := range d) (f := fun j => (g j 0)^2) (g := fun _ => (12*p)^2)
    fun j hj => pow_le_pow_left₀ (h j (mem_range.mp hj)).1 (h j (mem_range.mp hj)).2.le 2
  simpa [mass] using H

private def steps (a : Seq) : ℤ := (a 0 - a 1)^2 + (a 2 - a 1)^2

private theorem indiv (a : Seq) (L : ℤ) :
    L * steps a ≤ L^2 * (6*(d2 a 0)^2) + L*d2 (fun i => (a i)^2) 0 + (a 1)^2 := by
  norm_num [steps, d2]
  linarith only [sq_nonneg (L*(a 0-2*a 1+a 2)+a 1), sq_nonneg (L*(a 0-2*a 1+a 2))]

variable {n : ℕ}

private theorem global (h : ∀ r < d, QuadAt n (g r)) (hj : j < d) (hl : 0 ≤ L) :
    L * steps (g j) ≤ L^2 * d4 (mass d g) 0 + L*d2 (mass d g) 0 + mass d g 1 := by
  have hs := single_le_sum (s := range d) (f := fun r => L * steps (g r))
    (fun r _ => mul_nonneg hl (by unfold steps; positivity)) (mem_range.mpr hj)
  apply (hs.trans (sum_le_sum (fun r _ => indiv (g r) L))).trans_eq
  unfold mass
  rw [fourth_sum h]
  simp only [d2, sum_add_distrib, sum_sub_distrib, ← mul_sum]

private theorem close {x y : ℤ} (hp : 0 < p) (e : 10^16 * (x-y)^2 ≤ p^2) :
    -(p:ℤ) ≤ 100000000*(x-y) ∧ 100000000*(x-y) ≤ p := by
  constructor <;> nlinarith

theorem stable (hp : 0 < p) (h : ∀ r < d, QuadAt n (g r)) (hj : j < d)
    (hb : ∀ i < n+5, ∀ r < d, 0 ≤ g r i ∧ g r i < 12*p)
    (v : ℤ) (hv : ∀ i < n+5, precision d ^ 2 * mass d g i / p^2 = v) :
    ∀ i < min (n+5) 6, -(p:ℤ) < 160000*(g j i - g j 0) ∧ 160000*(g j i - g j 0) < p := by
  let L := precision d
  have hL : 1 ≤ L := by unfold L precision; norm_num; omega
  have hr (i : ℕ) (hi : i < n+5) :
      0 ≤ L^2 * mass d g i - p^2*v ∧ L^2 * mass d g i - p^2*v < p^2 := by
    have e := Int.emod_add_mul_ediv (L^2 * mass d g i) (p^2)
    change L^2 * mass d g i % p^2 + p^2*(precision d ^ 2 * mass d g i / p^2) = _ at e
    rw [hv i hi] at e
    have a := Int.emod_nonneg (L^2 * mass d g i) (by positivity : p^2 ≠ 0)
    have b := Int.emod_lt_of_pos (L^2 * mass d g i) (by positivity : 0 < p^2)
    omega
  have a : L^2 * d4 (mass d g) 0 ≤ 8*p^2 := by
    norm_num [d4]
    linarith only [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
      hr 4 (by omega)]
  have b : L*d2 (mass d g) 0 ≤ 2*p^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < L by omega)
    norm_num [d2]
    linarith only [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega),
      mul_le_mul_of_nonneg_right hL (sq_nonneg p)]
  have c : mass d g 1 ≤ d*(12*p)^2 :=
    (mass_bound (g := fun r _ => g r 1) (hb 1 (by omega))).2
  have H := (global h hj (show 0 ≤ L by omega)).trans (add_le_add (add_le_add a b) c)
  have he : 10^16 * steps (g j) ≤ p^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (d : ℤ)+1 by positivity)
    unfold L precision at H
    linarith only [H, sq_nonneg p, mul_nonneg (Int.natCast_nonneg d) (sq_nonneg p)]
  unfold steps at he
  have ha := close (x := g j 0) (y := g j 1) hp (by linarith only [he, sq_nonneg (g j 2-g j 1)])
  have hc := close (x := g j 2) (y := g j 1) hp (by linarith only [he, sq_nonneg (g j 0-g j 1)])
  have h₀ := h j hj 0 (by omega)
  have h₁ := h j hj 1 (by omega)
  norm_num [d3] at h₀ h₁
  intro i hi
  have hh : i < 6 := by omega
  interval_cases i
  all_goals first | omega | (have h₂ := h j hj 2 (by omega); norm_num [d3] at h₂; omega)

end TruthMines.Results.SixTermProgressions
