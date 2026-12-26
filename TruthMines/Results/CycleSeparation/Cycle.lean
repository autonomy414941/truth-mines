module

public import TruthMines.Results.CycleSeparation.Wave
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Lovász's cycle bound and its quantitative gap -/

@[expose] public noncomputable section

open Finset SimpleGraph Real
open scoped Classical
open TruthMines.Core.Combinatorics
namespace TruthMines.Results.CycleSeparation

open TruthMines.Results.CircularTheta

namespace Wave

variable {n : ℕ}

private theorem first_half (hn : 1 < n) {j : ℤ} (hj : 0 ≤ j) (hj' : 2*j < n) :
    -cos (π/n) ≤ W n j := by
  have pn : (0 : ℝ) < n := by positivity
  have le : 2*(j : ℝ)+1 ≤ n := by exact_mod_cast (show 2*j+1 ≤ (n:ℤ) by omega)
  rw [← cos_pi_sub,W_alt]
  apply cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · exact sub_le_self _ (by positivity)
  · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ pn]
    linarith [mul_le_mul_of_nonneg_left le pi_pos.le]

private theorem weights (hn : 1 < n) (odd : n%2 = 1) (j : Fin n × Bool) :
    0 ≤ weight n (cos (π/n)) j := by
  unfold weight
  rw [add_comm, ← neg_le_iff_add_nonneg]
  by_cases h : 2 * (j.1.val : ℤ) < n
  · exact first_half hn (by omega) h
  have e : (n : ℤ)-j.1.val ≡ -(j.1.val : ℤ) [ZMOD n] := by
    simp [sub_eq_add_neg]
  have s := first_half hn (j := (n : ℤ) - j.1.val) (by omega) (by omega)
  rwa [W_congr (by omega) e,W_neg] at s

theorem cycle_bound (hn : 2 < n) (odd : n%2 = 1) :
    shannonCapacity (cycleGraph n) ≤ n*cos (π/n) / (cos (π/n)+1) := by
  let c := cos (π/n)
  let zero : Fin n := ⟨0,by omega⟩
  have nn : (2 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := by
    rw [show (0 : ℝ) = cos (π/2) by rw [cos_pi_div_two]]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (div_lt_div_of_pos_left pi_pos (by norm_num) nn)
  have f : ∀ x : Fin n, feature (zero,false) x = 1 := by simp [feature,zero]
  have z : weight n c (zero,false) = c+1 := by simp [weight,zero]
  have hn' : 1 < n := by omega
  have h := orthogonal_bound (weight n c) feature (zero,false) (weights hn' odd)
    (by rw [z]; positivity) f (K := n*c) (by positivity) (diagonal hn' c) (away hn' c)
  rw [z] at h
  exact h

private theorem cos_cost {x : ℝ} (px : 0 ≤ x) (sx : x ≤ 1/10) :
    49/100 * x^2 ≤ 1 - cos x := by
  have h := cos_bound (x := x) (by rw [abs_of_nonneg px]; linarith)
  rw [abs_of_nonneg px] at h
  have h' := (abs_le.mp h).2
  have sq := pow_le_pow_left₀ px sx 2
  nlinarith [mul_le_mul_of_nonneg_right sq (sq_nonneg x)]

theorem cycle_gap (hn : 100 ≤ n) (odd : n%2 = 1) :
    shannonCapacity (cycleGraph n) < (n : ℝ)/2 - 23/20/n := by
  have pn : (0 : ℝ) < n := by positivity
  have large : (100 : ℝ) ≤ n := by exact_mod_cast hn
  let c := cos (π/n)
  have px : 0 ≤ π/n := by positivity
  have sx : π/n ≤ 1/10 := (div_le_iff₀ pn).mpr (by linarith [pi_lt_four])
  have hc : 0 < c := by
    change 0 < cos (π/n)
    rw [← cos_pi_div_two]
    exact cos_lt_cos_of_nonneg_of_le_pi px (by linarith [pi_pos]) (by linarith [pi_gt_d2])
  have u := cos_cost px sx
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at u
  have gap : 23/5 < (1-c) * (n:ℝ)^2 :=
    lt_of_lt_of_le (by nlinarith [pi_gt_d2]) u
  apply lt_of_le_of_lt (cycle_bound (by omega) odd)
  change n*c / (c+1) < _
  rw [lt_sub_iff_add_lt]
  have le : c ≤ 1 := cos_le_one _
  have pc : 0 < c+1 := by positivity
  field_simp
  nlinarith

end Wave

end TruthMines.Results.CycleSeparation
