/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Close

/-!
# Keeping a surplus over the left residual mass

Subtract the first coefficient times the previous residual mass.
The remaining deficit still propagates by the classical convolution
through every shift shorter than the first departure.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

namespace Close

variable (p : Close k n r A B W d t)
include p

lemma propagate_left (hu : j ≤ n/2)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ ceiling k d)
    (hm : 1 ≤ m) (hm' : m < j) (G : ℕ → ℝ)
    (h1 : rest A (j-1) + G 1 ≤ ceiling k d - W (j-1))
    (hg : ∀ i, 2 ≤ i → i ≤ m → G i ≤ ceiling k d - W (j-i)) :
    rest A j + ∑ i ∈ Icc 1 m, A i * G i ≤
      ceiling k d * rest A (j-1) - A j + credit A W (ceiling k d) j := by
  have hc : t * rest A (j-1) + ∑ i ∈ Icc 1 m, A i * G i ≤ credit A W (ceiling k d) j := by
    refine le_trans ?_ (credit_part p.f.left ih hm')
    rw [sum_start _ hm,sum_start (fun i => A i * (ceiling k d - W (j-i))) hm,
      p.a1,← add_assoc,← mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left h1 p.t_pos.le) (sum_le_sum ?_)
    exact fun i hi => mul_le_mul_of_nonneg_left (hg i (mem_Icc.mp hi).1
      (mem_Icc.mp hi).2) (p.f.left i)
  have he : 1 ≤ ceiling k d + t := by linarith [p.target.lower,p.t_lo,p.pos]
  linarith only [hc,prev A (show 1 ≤ j by omega),
    mul_le_mul_of_nonneg_right he (p.f.rem_nonneg (i := j-1) (by omega))]

private lemma shift_lo (hi : i < r) : 1/2 ≤ v k t i := by
  by_cases hz : i = 0
  · rw [hz,v_zero]; norm_num
  have := p.rmax
  rw [v_early t (by omega) (by omega),p.eq]
  linarith only [one_le_pow₀ (by linarith [p.pos] : 1 ≤ 1+d) (n := i)]

private lemma shift_hi (hi : i < r) : v k t i ≤ 1 := by
  rw [← p.early hi]
  exact p.w.unit p.f (by have := p.room; have := p.rmax; omega)

private lemma initial_surplus (hj : r+2 ≤ j) (hu : j < r+2+r) :
    rest A j + v k t (j-(r+2))*(d/5) ≤ ceiling k d-W j := by
  have hn := p.many
  have hk := p.rmax
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases hj.eq_or_lt with he|ht
    · subst j
      rw [Nat.sub_self,v_zero,one_mul]
      exact p.start_gap p.target
    have hgap (i : ℕ) (hi : r+2 ≤ i) (hij : i < j) :
        rest A i + v k t (i-(r+2))*(d/5) ≤ ceiling k d-W i :=
      ih i hij hi (by omega)
    have hw (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : W i ≤ ceiling k d := by
      rcases lt_or_ge i (r+2) with hlt | hge
      · exact p.start p.target hi hlt
      have hv := p.shift_lo (i := i-(r+2)) (by omega)
      linarith only [hgap i hge hij,p.f.rem_nonneg (i := i) (by omega),
        mul_le_mul_of_nonneg_right hv p.pos.le,p.pos]
    apply gaps p.w (by omega) (by omega)
    · let G (i : ℕ) := v k t (j-(r+2)-i)*(d/5)
      have hs : v k t (j-(r+2))*(d/5) = ∑ i ∈ Icc 1 (j-(r+2)), A i * G i := by
        rw [v_rec k t (by omega : 1 ≤ j-(r+2)),min_eq_right (by omega),sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have := mem_Icc.mp hi
        unfold G
        rw [p.a _ (by omega) (by omega),mul_assoc]
      rw [hs]
      refine p.propagate_left (by omega) hw (by omega) (by omega) G ?_ ?_
      · unfold G
        rw [show j-(r+2)-1 = j-1-(r+2) by omega]
        exact hgap _ (by omega) (by omega)
      · intro i hi hu'
        unfold G
        rw [show j-(r+2)-i = j-i-(r+2) by omega]
        exact (le_add_of_nonneg_left (p.f.rem_nonneg (i := j-i) (by omega))).trans
          (hgap _ (by omega) (by omega))
    · have hy := p.y_early (i := j-1) (by omega) (by omega)
      refine le_trans ?_ (p.b_safe (by omega) (by omega) (by linarith only [hy]) hw)
      linarith only [p.x_cap (i := j) (by omega),p.tiny,
        mul_le_mul_of_nonneg_right (p.shift_hi (i := j-(r+2)) (by omega)) p.pos.le]

lemma surplus (hj : r+2 ≤ j) (hu : j < r+2+r) :
    rest A j + d/10 ≤ ceiling k d-W j := by
  linarith only [p.initial_surplus hj hu,
    mul_le_mul_of_nonneg_right (p.shift_lo (i := j-(r+2)) (by omega)) p.pos.le]

end Close

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
