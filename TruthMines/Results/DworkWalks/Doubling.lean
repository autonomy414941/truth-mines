module

public import TruthMines.Results.DworkWalks.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Splitting a doubled multiplier and bounding three squares. -/

public section

namespace TruthMines.Results.DworkWalks

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem shift_identity (hp : p ≠ 2) (x : ZMod p) :
    (2 * x).val + p / 2 = x.val + (x + shift p).val := by
  have hh := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hx := x.val_lt
  rw [two_mul, ZMod.val_add, ZMod.val_add, shift, ZMod.val_natCast_of_lt (by omega)]
  by_cases h : x.val + x.val < p
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : x.val + p / 2 < p), add_assoc]
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x.val + x.val),
      Nat.mod_eq_of_lt (by omega : x.val + x.val - p < p),
      Nat.mod_eq_sub_mod (by omega : p ≤ x.val + p / 2),
      Nat.mod_eq_of_lt (by omega : x.val + p / 2 - p < p)]
    omega

theorem double_walk (hp : p ≠ 2) (D : ZMod p → ℤ) (hD : (∑ i, D i) = 0)
    (u b : ZMod p) :
    walk D (2 * u) (2 * b) = walk D u b + walk D u (b + shift p) := by
  unfold walk transform
  have hz : (∑ i, D i * ((p / 2 : ℕ) : ℤ)) = 0 := by rw [← sum_mul, hD, zero_mul]
  calc
    _ = (∑ i, D i * (((2 * u * i + 2 * b).val : ℤ) + ((p / 2 : ℕ) : ℤ))) := by
      simp only [mul_add, sum_add_distrib, hz, add_zero]
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_add, mul_assoc, ← mul_add, ← add_assoc (u*i)]
      apply congrArg (D i * ·)
      simpa only [Nat.cast_add] using
        congrArg (fun n : ℕ => (n : ℤ)) (shift_identity hp (u * i + b))

theorem two_squares {x y t : ℤ} (hx : |x| ≤ t) (hy : |y| ≤ t)
    (hs : |x + y| ≤ t) :
    x ^ 2 + y ^ 2 + (x + y) ^ 2 ≤ 2 * t ^ 2 := by
  rcases abs_le.mp hx with ⟨hxl,hxr⟩
  rcases abs_le.mp hy with ⟨hyl,hyr⟩
  rcases abs_le.mp hs with ⟨hsl,hsr⟩
  have xx : x ^ 2 ≤ t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxr) (show 0 ≤ t + x by omega)]
  have yy : y ^ 2 ≤ t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyr) (show 0 ≤ t + y by omega)]
  have zz : (x + y) ^ 2 ≤ t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (show 0 ≤ t + (x+y) by omega)]
  rcases le_total 0 x with ax|ax <;> rcases le_total 0 y with ay|ay
  · nlinarith [mul_nonneg ax ay]
  · rcases le_total 0 (x+y) with az|az
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ay az]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ax az]
  · rcases le_total 0 (x+y) with az|az
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ax az]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ay az]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos ax ay]

end TruthMines.Results.DworkWalks
