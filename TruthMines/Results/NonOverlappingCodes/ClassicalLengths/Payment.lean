/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Block

/-!
# Both branches preserve the required deficit

Charge the left coefficient to the left residual mass. A right
coefficient can be paid by the boundary term unless the right
residual mass is very small, when its reserve covers it directly.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}
variable {L : ℕ} {b : ℝ}

namespace Block

variable (p : Block k n r A B W d t L b)
include p

private lemma use_left (hj : L+r ≤ j) (hu : j ≤ n/2)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ ceiling k d)
    (ht : ∀ i, L ≤ i → i < j → need k L A B d b (j-1) ≤ ceiling k d-W i) :
    need k L A B d b j ≤ ceiling k d*rest A (j-1) - A j + credit A W (ceiling k d) j := by
  have hr := p.rmin
  have hc : rest A (j-L) ≤ cap k d := by
    linarith only [p.x_cap (i := j-L) (by omega),p.cap_lo,p.pos]
  refine le_trans ?_ (paying_window p.f.left p.l_pos (by omega) ih ht
    (p.need_bounds (by omega) (by omega)).2.2 hc)
  have he := p.mass_gap (j := j-1) (by omega) (by omega)
  have hm := mul_nonneg (by linarith only [he] :
    0 ≤ ceiling k d - need k L A B d b (j-1)) (p.f.rem_nonneg (i := j-1) (by omega))
  have hy : min (rest B j) b ≤ min (rest B (j-1)) b :=
    min_le_min (rest_anti p.f.right (by omega)) le_rfl
  have hw := mul_le_mul_of_nonneg_left
    (window_anti (H := cap k d) (L := L) p.f.right (by omega : j-1 ≤ j)) p.pos.le
  unfold need at hm ⊢
  linarith only [hm,hy,hw,prev A (show 1 ≤ j by omega)]

private lemma right_cost (hj : L+r ≤ j) (hu : j ≤ n/2) (hb : b = 5*d) :
    B j ≤ min (rest B (j-1)) b - min (rest B j) b + 2/5 * rest B (j-1) := by
  have hr := p.rmin
  have hy := p.f.flip.rem_nonneg (i := j-1) (by omega)
  have ht := rest_anti p.f.right (by omega : j-1 ≤ j)
  rcases le_or_gt (rest B (j-1)) b with hle|hgt
  · rw [min_eq_left hle,min_eq_left (ht.trans hle)]
    linarith only [prev B (show 1 ≤ j by omega),hy]
  have hx := p.xsmall (i := j-1) (by omega)
  have hm : min (rest B j) b ≤ min (rest B (j-1)) b := min_le_min ht le_rfl
  linarith only [p.f.available (m := j) (by omega) hu,p.f.left j,
    mul_le_mul_of_nonneg_right hx hy,hgt,hb,hm,hy]

private lemma old_right (hj : L+r ≤ j) (hu : j ≤ n/2) (hy : rest B (j-1) < 10^10*d) :
    rest B (j-L) ≤ cap k d := by
  have hL := p.l_pos
  have hr := p.rmin
  have hs := rest_drop (A := B) (by omega : j-L ≤ j-1)
    (fun u hui huj => p.b_cap (by omega) (by omega))
  have hl : ((j-1-(j-L):ℕ):ℝ) ≤ L := by exact_mod_cast (show j-1-(j-L) ≤ L by omega)
  have hk := mul_le_mul_of_nonneg_right (hl.trans p.length_bound) p.pos.le
  unfold cap
  linarith only [hs,hk,hy,p.pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p.pos.le]

private lemma use_right (hj : L+r ≤ j) (hu : j ≤ n/2)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ ceiling k d)
    (ht : ∀ i, L ≤ i → i < j → need k L A B d b (j-1) ≤ ceiling k d-W i) :
    need k L A B d b j ≤ ceiling k d*rest B (j-1) - B j + credit B W (ceiling k d) j := by
  have hr := p.rmin
  have hprev := p.f.flip.rem_nonneg (i := j-1) (by omega)
  rcases le_or_gt (10^10*d) (rest B (j-1)) with hbig|hsmall
  · have hm : 1/2 ≤ ceiling k d := by linarith [p.target.lower,p.pos]
    linarith only [credit_nonneg p.f.right ih,mul_le_mul_of_nonneg_right hm hprev,hbig,
      (p.need_bounds (by omega) hu).2.2,p.b_cap (i := j) (by omega) hu,p.pos]
  have hb : b = 5*d := by
    rcases p.choice with he|hl
    · exact he
    linarith only [hl,hsmall,p.tiny,rest_anti p.f.right (by omega : j-1 ≤ n/2)]
  refine le_trans ?_ (paying_window p.f.right p.l_pos (by omega) ih ht
    (p.need_bounds (by omega) (by omega)).2.2 (p.old_right hj hu hsmall))
  have hm := mul_le_mul_of_nonneg_right (p.mass_gap (j := j-1) (by omega) (by omega)) hprev
  have hw := mul_le_mul_of_nonneg_left
    (window_anti (H := cap k d) (L := L) p.f.left (by omega : j-1 ≤ j)) p.pos.le
  unfold need at hm ⊢
  linarith only [hm,hw,p.right_cost hj hu hb,rest_anti p.f.left (by omega : j-1 ≤ j)]

private lemma before_block (hj : r+2 ≤ j) (hu : j < L) :
    d/50 ≤ ceiling k d-W j := by
  have := p.upper
  have := p.r_big
  linarith only [p.surplus hj (by omega),p.f.rem_nonneg (i := j) (by have := p.many; omega),
    p.pos]

private lemma after_block (hj : L ≤ j) (hu : j ≤ n/2) :
    need k L A B d b j ≤ ceiling k d-W j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_or_ge j (L+r) with hmid | hlate
    · exact (p.need_bounds hj hu).2.1.trans (p.margin _ hj hmid)
    have hw (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : W i ≤ ceiling k d := by
      rcases lt_or_ge i (r+2) with hlt | hge
      · exact p.start p.target hi hlt
      rcases lt_or_ge i L with hlt|hL
      · linarith only [p.before_block hge hlt,p.pos]
      linarith only [ih i hij hL (by omega),(p.need_bounds hL (by omega)).1,p.pos]
    have ht (i : ℕ) (hi : L ≤ i) (hij : i < j) :=
      (p.need_anti (by omega : i ≤ j-1)).trans (ih i hij hi (by omega))
    exact gaps p.w (by have := p.l_pos; omega) hu
      (p.use_left hlate hu hw ht) (p.use_right hlate hu hw ht)

lemma gap (hj : r+2 ≤ j) (hu : j ≤ n/2) : d/50 ≤ ceiling k d-W j := by
  rcases lt_or_ge j L with hlt | hge
  · exact p.before_block hj hlt
  exact (p.need_bounds hge hu).1.trans (p.after_block hge hu)

end Block

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
