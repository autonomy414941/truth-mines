module

public import TruthMines.Results.IntegerAdder.Alphabet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Comparison weights on the output alphabet

The two extremes and the center carry weights 1/√2, 1/√2, √2.
One modification scales the extremes and the center separately.
The other changes the relative odds of the extremes and will be
used inside rectangles.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

variable {m : ℕ}

def r := log 2 / 2
def k := 1 - r
def volume (m : ℕ) := 2 * ((m : ℝ) + √2)

theorem volume_pos (m : ℕ) : 0 < volume m := by unfold volume; positivity

theorem exp_r : exp r = √2 := by
  rw [← Real.sqrt_sq (exp_pos r).le, sq, ← exp_add, show r + r = log 2 by unfold r; ring,
    exp_log (by norm_num : (0 : ℝ) < 2)]

theorem exp_neg_r : exp (-r) = √2 / 2 := by
  rw [exp_neg,exp_r]
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc,Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem three (f : Output m → ℝ)
    (h : ∀ c, c ≠ lo m → c ≠ hi m → c ≠ mid m → f c = 0)
    (u : ℝ) (hu : exp (f (lo m)) + exp (f (hi m)) + exp (f (mid m)) ≤ u) :
    ∑ c, exp (f c) ≤ 2 * (m : ℝ) + u := by
  have e (c : Output m) : exp (f c) = 1 + (exp (f (lo m))-1) * point (lo m) c +
      (exp (f (hi m))-1) * point (hi m) c + (exp (f (mid m))-1) * point (mid m) c := by
    have hl := ends_ne m
    have hm := lo_ne m
    have hn := hi_ne m
    by_cases h₁ : c = lo m
    · simp [h₁,point,hl,hm]
    by_cases h₂ : c = hi m
    · simp [h₂,point,Ne.symm hl,hn]
    by_cases h₃ : c = mid m
    · simp [h₃,point,Ne.symm hm,Ne.symm hn]
    simp [point,h₁,h₂,h₃,h c h₁ h₂ h₃]
  rw [sum_congr rfl (fun c (_ : c ∈ univ) ↦ e c)]
  simp only [sum_add_distrib,← mul_sum]
  simp [point,Output]
  linarith

def plain (h j : ℝ) (c : Output m) :=
  (log h - r) * edge c + (log j + r) * center c

theorem sum_plain {h j : ℝ} (hh : 0 < h) (hj : 0 < j) :
    ∑ c : Output m, exp (plain h j c) ≤ 2 * (m : ℝ) + √2 * (h+j) := by
  apply three
  · intro c ha hb hc
    simp [plain,edge,center,point,ha,hb,hc]
  have hl := ends_ne m
  have hm := lo_ne m
  have hn := hi_ne m
  simp [plain,edge,center,point,hl,hm,hn,Ne.symm hl,Ne.symm hm,Ne.symm hn,
    sub_eq_add_neg,exp_add,exp_log hh,exp_log hj,exp_r,exp_neg_r]
  linarith

def localScore (d : ℝ) (c : Output m) :=
  r * (center c - edge c) + 2 * d * skew c - d^2 * (edge c + center c)

private theorem exp_estimate (d : ℝ) :
    exp (-r + 2*d - d^2) + exp (-r - 2*d - d^2) + exp (r - d^2) ≤ 2 * √2 := by
  have he : exp (-r + 2*d - d^2) + exp (-r - 2*d - d^2) + exp (r - d^2) =
      2 * √2 * (cosh d)^2 / exp (d^2) := by
    rw [show -r + 2*d - d^2 = (-r + (d+d)) - d^2 by ring,
      show -r - 2*d - d^2 = (-r + (-d + -d)) - d^2 by ring,
      exp_sub, exp_sub, exp_sub, exp_add, exp_add, exp_add, exp_add, exp_r,exp_neg_r,cosh_eq]
    have hm : exp d * exp (-d) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    field_simp
    linear_combination -2 * hm
  rw [he, div_le_iff₀ (exp_pos _)]
  have hh := pow_le_pow_left₀ (Real.cosh_pos d).le (Real.cosh_le_exp_half_sq d) 2
  rw [sq (exp _),← exp_add,add_halves] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem sum_local (d : ℝ) :
    ∑ c : Output m, exp (localScore d c) ≤ volume m := by
  unfold volume
  rw [mul_add]
  apply three
  · intro c ha hb hc
    simp [localScore,edge,center,point,skew,ha,hb,hc]
  have hl := ends_ne m
  have hm := lo_ne m
  have hn := hi_ne m
  simp [localScore,edge,center,point,skew,hl,hm,hn,Ne.symm hl,Ne.symm hm,Ne.symm hn]
  convert exp_estimate d using 1

end TruthMines.Results.IntegerAdder
