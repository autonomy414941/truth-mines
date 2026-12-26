module

public import TruthMines.Results.AdderRate.Trajectories
public import Mathlib.Analysis.Convex.Deriv

/-!
# Polynomial bounds for the logarithms in the trajectories
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

def lowLog (x : ℝ) :=
  x+x^2/2+x^3/3+x^4/4+x^5/5+x^6/6+x^7/7+x^8/8

def highLog (x : ℝ) := lowLog x + 2*x^9/9

private def geometric (x : ℝ) := 1+x+x^2+x^3+x^4+x^5+x^6+x^7

private theorem diff_lowLog (x : ℝ) : HasDerivAt lowLog (geometric x) x := by
  have d := hasDerivAt_id' x
  convert (((((((d.add ((d.pow 2).div_const 2)).add ((d.pow 3).div_const 3)).add
    ((d.pow 4).div_const 4)).add ((d.pow 5).div_const 5)).add
      ((d.pow 6).div_const 6)).add ((d.pow 7).div_const 7)).add
        ((d.pow 8).div_const 8)) using 1
  · rfl
  unfold geometric
  norm_num

private theorem diff_highLog (x : ℝ) : HasDerivAt highLog (geometric x + 2*x^8) x := by
  convert (diff_lowLog x).add ((((hasDerivAt_id' x).pow 9).const_mul 2).div_const 9) using 1
  · rfl
  norm_num
  ring

private theorem log_diff (x : ℝ) (hx : x ≤ 1/2) :
    HasDerivAt (fun y : ℝ ↦ log (1-y)) (-1/(1-x)) x := by
  exact ((hasDerivAt_id' x).const_sub 1).log (by dsimp; linarith)

theorem log_upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    log (1-x) ≤ -lowLog x := by
  have hh : AntitoneOn (fun y ↦ log (1-y)+lowLog y) (Set.Icc (0:ℝ) (1/2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun z hz ↦ ((log_diff z hz.2).add (diff_lowLog z)).continuousAt.continuousWithinAt)
      (fun z hz ↦ ((log_diff z (Set.mem_Icc.mp (interior_subset hz)).2).add
        (diff_lowLog z)).hasDerivWithinAt) ?_
    intro z hz
    obtain ⟨hl,hr⟩ := Set.mem_Icc.mp (interior_subset hz)
    change -1/(1-z)+geometric z ≤ 0
    rw [← le_neg_iff_add_nonpos_left, neg_div, neg_neg, le_div_iff₀ (by linarith)]
    unfold geometric
    linarith only [show 0 ≤ z^8 by positivity]
  have h := hh ⟨le_rfl,by norm_num⟩ ⟨hx,hu⟩ hx
  have he : lowLog 0 = 0 := by norm_num [lowLog]
  change log (1-x)+lowLog x ≤ log (1-0)+lowLog 0 at h
  rw [sub_zero, log_one, he] at h
  linarith

theorem log_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    -highLog x ≤ log (1-x) := by
  have hh : MonotoneOn (fun y ↦ log (1-y)+highLog y) (Set.Icc (0:ℝ) (1/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z hz ↦ ((log_diff z hz.2).add (diff_highLog z)).continuousAt.continuousWithinAt)
      (fun z hz ↦ ((log_diff z (Set.mem_Icc.mp (interior_subset hz)).2).add
        (diff_highLog z)).hasDerivWithinAt) ?_
    intro z hz
    obtain ⟨hl,hr⟩ := Set.mem_Icc.mp (interior_subset hz)
    rw [← neg_le_iff_add_nonneg, neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
    unfold geometric
    linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ z^8)]
  have h := hh ⟨le_rfl,by norm_num⟩ ⟨hx,hu⟩ hx
  have he : highLog 0 = 0 := by norm_num [highLog, lowLog]
  change log (1-0)+highLog 0 ≤ log (1-x)+highLog x at h
  rw [sub_zero, log_one, he] at h
  linarith

theorem Data.val_lo (f : Poly) (x : ℝ) : (lo f).val x = lowLog (f.val x) := by
  norm_num [lo, Poly.val_add, Poly.val_mul, Poly.val_pow, Poly.val_frac, lowLog]
  ring

theorem Data.val_hi (f : Poly) (x : ℝ) : (hi f).val x = highLog (f.val x) := by
  norm_num [hi, Poly.val_add, Poly.val_mul, Poly.val_pow, Poly.val_frac, val_lo, highLog]
  ring

end TruthMines.Results.AdderRate
