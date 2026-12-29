/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Gap

/-!
# Two steps after the first deviation

The terms of lengths one and two recover the full left residual
mass, with an additional margin of at least d/5.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

namespace Long

variable (p : Long k n r A B W d t)
include p

private lemma first_upper (z : Target r d M) (hi : 1 ≤ i) (hi' : i < r+1) : W i ≤ M := by
  rcases lt_or_eq_of_le (by omega : i ≤ r) with hl | rfl
  · exact p.initial z hi hl
  linarith only [p.at_r z,p.pos,p.xr_nonneg]

private lemma first_margin (z : Target r d M) :
    rest A (r+1) + t*(2*d/5 - rest A r/2) ≤ M-W (r+1) := by
  have hr := p.rmin
  have hk := p.rmax
  have hh := p.room
  have hu : r+1 ≤ n/2 := by omega
  apply gaps p.w (by omega) hu
  · refine le_trans ?_ (p.left_one z (by omega) hu (fun _ => p.first_upper z))
    rw [Nat.add_sub_cancel]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [p.at_r z]) p.t_pos.le) _
  · refine le_trans ?_ (p.b_gap z (by omega) hu (fun _ => p.first_upper z))
    rw [Nat.add_sub_cancel]
    linarith only [p.ylarge (i := r) (by omega) (by omega), p.xsmall (by omega : r-1 ≤ r+1),
      mul_nonneg p.t_pos.le p.xr_nonneg,mul_le_mul_of_nonneg_right p.t_hi p.pos.le,p.tiny]

lemma start (z : Target r d M) (hi : 1 ≤ i) (hi' : i < r+2) : W i ≤ M := by
  rcases lt_or_eq_of_le (by omega : i ≤ r+1) with hl | he
  · exact p.first_upper z hi hl
  subst i
  have hk := p.rmax
  have hh := p.room
  suffices 0 ≤ rest A (r+1) + t*(2*d/5 - rest A r/2) from
    sub_nonneg.mp (this.trans (p.first_margin z))
  rcases le_or_gt (rest A r/2) (2*d/5) with hx|hx
  · exact add_nonneg (p.f.rem_nonneg (by omega)) (mul_nonneg p.t_pos.le (sub_nonneg.mpr hx))
  have hs : t^r ≤ rest A r/2 + d := by
    linarith only [p.xr,mul_le_mul_of_nonneg_right p.t_lo p.xr_nonneg]
  have ha := p.next
  rw [pow_succ] at ha
  have ht := mul_le_mul_of_nonneg_right p.t_hi p.xr_nonneg
  have hd := mul_le_mul_of_nonneg_right p.t_hi p.pos.le
  linarith only [rest_step A r,ha,mul_le_mul_of_nonneg_right hs p.t_pos.le,ht,hd,hx,p.pos]

lemma left_two (z : Target r d M) (hj : 3 ≤ j) (hu : j ≤ n/2)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M) :
    rest A j + t*(M-W (j-1)-rest A (j-1)) + t^2*(M-W (j-2)) ≤
      M * rest A (j-1) - A j + credit A W M j := by
  have hc := credit_two p.f.left ih hj
  rw [p.a1,p.a2] at hc
  have hh : 1 ≤ M+t := by linarith [z.lower,p.t_lo,p.pos]
  linarith only [hc,prev A (show 1 ≤ j by omega),
    mul_le_mul_of_nonneg_right hh (p.f.rem_nonneg (i := j-1) (by omega))]

lemma start_gap (z : Target r d M) : rest A (r+2) + d/5 ≤ M-W (r+2) := by
  have hr := p.rmin
  have hk := p.rmax
  have hh := p.room
  have hu : r+2 ≤ n/2 := by omega
  apply gaps p.w (by omega) hu
  · refine le_trans ?_ (p.left_two z (by omega) hu (fun _ => p.start z))
    rw [show r+2-1=r+1 by omega,Nat.add_sub_cancel]
    have ht : 1/4 ≤ t^2 := by nlinarith [p.t_lo]
    linarith only [mul_le_mul_of_nonneg_left (p.first_margin z) p.t_pos.le,
      mul_le_mul_of_nonneg_left (p.at_r z) (sq_nonneg t),mul_le_mul_of_nonneg_right ht p.pos.le]
  · refine le_trans ?_ (p.b_gap z (by omega) hu (fun _ => p.start z))
    linarith only [p.ylarge (i := r+2-1) (by omega) (by omega),
      p.xsmall (by omega : r-1 ≤ r+2),p.tiny]

end Long

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
