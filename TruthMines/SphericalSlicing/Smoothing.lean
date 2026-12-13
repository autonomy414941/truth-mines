module

public import TruthMines.SphericalSlicing.NormalShift

/-!
# One gain per difference

Split a Gaussian of variance k into k independent unit Gaussians.
Each difference consumes one convolution factor. The resulting estimate
only needs boundedness of the input.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

variable {f : ℝ → ℝ} {a B h : ℝ}

private lemma first (ha : 0 < a) (hh : 0 ≤ h) (hm : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (t : ℝ) : |blur 1 a f t - blur 1 a f (t+h)| ≤ 2 * (h/a) * B := by
  have H := shift_bound (div_nonneg hh ha.le) (f := fun z => f (t+a*z))
    (hm.comp (by fun_prop)) (B := B) (fun _ => hb _)
  have he (z : ℝ) : t+a*(z+h/a) = t+h+a*z := by
    rw [mul_add, mul_div_cancel₀ _ ha.ne']
    ring
  simpa only [he, blur] using H

lemma smooth_delta (ha : 0 < a) (hh : 0 ≤ h) (hm : Measurable f)
    (hb : ∀ t, |f t| ≤ B) (k : ℕ) (t : ℝ) :
    |delta k h (blur k a f) t| ≤ (2 * (h/a))^k * B := by
  induction k generalizing t with
  | zero =>
    rw [delta, pow_zero, one_mul]
    exact blur_bound _ _ hb _
  | succ k ih =>
    rw [Nat.cast_succ, add_comm (k:NNReal) 1, blur_succ _ _ hm hb]
    have hm' := blur_measurable (k:NNReal) a hm
    have H := first ha hh (delta_measurable hm' k h) ih t
    rw [pow_succ', mul_assoc]
    simpa only [delta, delta_blur 1 a hm' (blur_bound _ _ hb)] using H

lemma smooth_far {r : ℝ} (hr : 0 < r) (hh : 0 ≤ h) (hm : Measurable f)
    (hb : ∀ t, |f t| ≤ B) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    |delta k h (blur 1 r f) t| ≤ (2 * √(k:ℝ) * (h/r))^k * B := by
  let a := r / √(k:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have H := smooth_delta ha hh hm hb k t
  have he : blur (k:NNReal) a f = blur 1 r f := by
    funext y
    rw [blur_scale a hm, show a * √(k:ℝ) = r from div_mul_cancel₀ r (by positivity)]
  rw [he, show 2 * (h/a) = 2 * √(k:ℝ) * (h/r) by unfold a; field_simp] at H
  exact H

def cap (n : ℕ) (ε r : ℝ) := ((1+(r/ε)^2)^n)⁻¹

lemma cap_nonneg (n : ℕ) (ε r : ℝ) : 0 ≤ cap n ε r := by unfold cap; positivity

lemma cap_le_one (n : ℕ) (ε r : ℝ) : cap n ε r ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))

def capCost (n : ℕ) := (8 * (2*(n:ℝ)+1))^n

lemma capCost_pos (n : ℕ) : 0 < capCost n := by unfold capCost; positivity

lemma smooth_cap {ε r : ℝ} (he : 0 < ε) (hr : 0 ≤ r) (hh : 0 ≤ h) (hh' : h ≤ ε)
    (hm : Measurable f) (hb : ∀ t, |f t| ≤ B) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    |delta (2*n) h (blur 1 r f) t| ≤ capCost n * cap n ε r * B := by
  have hB := (abs_nonneg _).trans (hb 0)
  rw [capCost, cap, ← div_eq_mul_inv, ← div_pow]
  rcases le_total r ε with hl|hl
  · refine (delta_bound (blur_bound 1 r hb) _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ hB
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    have hu := pow_le_pow_left₀ (div_nonneg hr he.le) ((div_le_one he).mpr hl) 2
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  · have hr' := he.trans_le hl
    refine (smooth_far hr' hh hm hb (k := 2*n) (by omega) t).trans ?_
    apply mul_le_mul_of_nonneg_right _ hB
    rw [pow_mul]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity), mul_pow, mul_pow, sq_sqrt (by positivity)]
    have h1 := pow_le_pow_left₀ (div_nonneg hh hr) ((div_le_one hr').mpr (hh'.trans hl)) 2
    have h2 := pow_le_pow_left₀ (div_nonneg hh he.le) ((div_le_one he).mpr hh') 2
    have heq : (h/r)^2 * (r/ε)^2 = (h/ε)^2 := by rw [← mul_pow]; field_simp
    have hu : (h/r)^2 * (1+(r/ε)^2) ≤ 2 := by rw [mul_add, heq]; linarith
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

end TruthMines.SphericalSlicing.Sharp
