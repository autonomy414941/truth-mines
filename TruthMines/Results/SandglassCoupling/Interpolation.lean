module

public import TruthMines.Results.SandglassCoupling.Gain
public import Mathlib.Tactic.LinearCombination

/-!
# Lower interpolation of the correlation gain

The cap is concave as a maximum over the center of a jointly
concave function on a convex interval. For the square of its
positive part, we give a separate test on the cross term.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Real
open scoped Classical

theorem mix_square {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) (x y : ℝ) :
    (s*x+t*y)^2 ≤ s*x^2+t*y^2 := by
  have hh := sq_nonneg (x-y)
  linear_combination s*t*hh + (s*x^2+t*y^2)*hst

theorem cap_mix {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) (x y : ℝ) :
    s*cap x + t*cap y ≤ cap (s*x+t*y) := by
  have hc : 1/3 ≤ s*clamp x + t*clamp y := by
    linarith only [hst,mul_le_mul_of_nonneg_left (clamp_bounds x).1 hs,
      mul_le_mul_of_nonneg_left (clamp_bounds y).1 ht]
  have hc' : s*clamp x + t*clamp y ≤ 2/3 := by
    linarith only [hst,mul_le_mul_of_nonneg_left (clamp_bounds x).2 hs,
      mul_le_mul_of_nonneg_left (clamp_bounds y).2 ht]
  apply le_trans _ (cap_max _ hc hc')
  have h₁ := mix_square hs ht hst (x-0.5) (y-0.5)
  rw [show s*(x-0.5)+t*(y-0.5) = s*x+t*y-0.5 by linarith] at h₁
  have h₂ := mix_square hs ht hst (x-clamp x) (y-clamp y)
  unfold cap parabola
  linarith only [h₁,h₂,hst]

theorem mix_product {s t x y a b l r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    (hl : l ≤ x*a) (hr : r ≤ y*b) (hm : l+r ≤ x*b+y*a) :
    s*l+t*r ≤ (s*x+t*y)*(s*a+t*b) := by
  linear_combination s^2*hl + t^2*hr + s*t*hm - (s*l+t*r)*hst

theorem mix_moment {s t x y a b l r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ cap x) (hb' : b ≤ cap y)
    (hl : l ≤ a*a) (hr : r ≤ b*b) (hm : l+r ≤ a*b+b*a) :
    s*l+t*r ≤ gain (s*x+t*y)^2 := by
  have hh := (add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' ht))
    |>.trans (cap_mix hs ht hst x y)
  refine (mix_product hs ht hst hl hr hm).trans ?_
  rw [← sq]
  exact pow_le_pow_left₀ (by positivity) (hh.trans (le_max_right ..)) 2


end TruthMines.Sandglass.Antithetic
