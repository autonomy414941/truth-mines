module

public import TruthMines.Results.ManyAdder.Factorial
public import TruthMines.Results.ManyAdder.Binomial
public import Mathlib.Analysis.MeanInequalities

/-!
# From generating polynomial domination to fractional power sums
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

variable {h : ℕ} {a p : ℝ}

/-- The tangent to the power sum at an interior binomial law is a positive
test of the generating polynomial. -/
private theorem test_bin (c : Count h → ℝ)
    (hc : ∀ x y, 0 < x → 0 < y → 0 ≤ ∑ k, c k * term k x y)
    (hu : a < 1) (hp : 0 < p) (hq : p < 1) :
    0 ≤ ∑ k, c k * bin p k ^ (a - 1) := by
  let d := 1 - a
  have hd : 0 < d := sub_pos.mpr hu
  have hf := Moment.factorial (fun k : Count h ↦ k.val) hd
  have hg := Moment.factorial (fun k : Count h ↦ h - k.val) hd
  let u := p ^ (a - 1)
  let v := (1 - p) ^ (a - 1)
  have hv : 0 < v := rpow_pos_of_pos (sub_pos.mpr hq) _
  have hx : 0 < u := rpow_pos_of_pos hp _
  have hpos : 0 ≤ ∑ k, c k * term k u v * (k.val.factorial : ℝ) ^ d *
      ((h - k.val).factorial : ℝ) ^ d := by
    apply hg
    intro y hy
    simp only [mul_right_comm _ ((_ : ℝ) ^ d) (y ^ _)]
    apply hf
    intro x hxx
    have he (k : Count h) : c k * term k u v * y ^ (h - k.val) * x ^ k.val =
        c k * term k (u*x) (v*y) := by
      rw [← term_mul]
      unfold term
      ring
    simp only [he]
    exact hc _ _ (mul_pos hx hxx) (mul_pos hv hy)
  have hn : (0:ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  have hid (k : Count h) : (h.factorial : ℝ) ^ d * bin p k ^ (a - 1) =
      term k u v * (k.val.factorial : ℝ) ^ d * ((h - k.val).factorial : ℝ) ^ d := by
    have he : (h.factorial:ℝ) = ways k * k.val.factorial * (h - k.val).factorial := by
      unfold ways
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ k.isLt)).symm
    have hr : term k p (1 - p) ^ (a - 1) = term k u v := by
      simp only [term, u, v, mul_rpow (pow_nonneg hp.le _)
        (pow_nonneg (sub_nonneg.mpr hq.le) _), ← rpow_natCast_mul hp.le,
        ← rpow_natCast_mul (sub_nonneg.mpr hq.le), mul_comm (_ : ℝ) (a - 1),
        rpow_mul_natCast hp.le, rpow_mul_natCast (sub_nonneg.mpr hq.le)]
    rw [bin, mul_rpow (ways_pos _).le (term_pos _ hp (sub_pos.mpr hq)).le, hr, he,
      mul_rpow (mul_nonneg (ways_pos k).le (by positivity)) (by positivity),
      mul_rpow (ways_pos k).le (by positivity)]
    have hc' : ways k ^ d * ways k ^ (a-1) = 1 := by
      rw [← rpow_add (ways_pos _), show d + (a - 1) = 0 by unfold d; ring, rpow_zero]
    linear_combination term k u v * (k.val.factorial : ℝ) ^ d *
      ((h - k.val).factorial : ℝ) ^ d * hc'
  apply nonneg_of_mul_nonneg_right _ (rpow_pos_of_pos hn d)
  rw [mul_sum]
  simp only [mul_left_comm _ (c _), hid, ← mul_assoc]
  exact hpos

theorem power_tangent {x y : ℝ} (ha : 0 < a) (hu : a < 1) (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ a + a * ((y - x) * y ^ (a - 1)) ≤ y ^ a := by
  have h := Real.geom_mean_le_arith_mean2_weighted ha.le (sub_pos.mpr hu).le
    hx hy.le (by ring)
  have hh := mul_le_mul_of_nonneg_right h (rpow_nonneg hy.le (a - 1))
  rw [mul_assoc, ← rpow_add hy, show 1 - a + (a - 1) = 0 by ring, rpow_zero, mul_one] at hh
  have hk : y * y ^ (a - 1) = y ^ a := by
    calc
      _ = y ^ (1:ℝ) * y ^ (a - 1) := by rw [rpow_one]
      _ = y ^ a := by rw [← rpow_add hy]; ring_nf
  linarith

theorem compare_powers {z : Count h → ℝ} (hz : ∀ k, 0 ≤ z k)
    (hb : ∀ x y, 0 < x → 0 < y → ∑ k, z k * term k x y ≤ (p*x + (1-p)*y) ^ h)
    (ha : 0 < a) (hu : a < 1) (hp : 0 < p) (hq : p < 1) :
    ∑ k, z k ^ a ≤ binPowers h a p := by
  have hc := test_bin (fun k ↦ bin p k - z k) (fun x y hx hy ↦ by
    simp only [sub_mul, sum_sub_distrib]
    rw [eval_bin]
    exact sub_nonneg.mpr (hb _ _ hx hy)) hu hp hq
  have ht := sum_le_sum (s := univ) (fun k _ ↦ power_tangent ha hu (hz k) (bin_pos k hp hq))
  rw [sum_add_distrib, ← mul_sum] at ht
  exact (le_add_of_nonneg_right (mul_nonneg ha.le hc)).trans ht

end TruthMines.Results.ManyAdder
