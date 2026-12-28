/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Window
public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Ramp

/-!
# A decreasing target for the deficit

Choose a block of r consecutive distances with enough initial
surplus. The target reserves the remaining mass on the left,
a capped amount on the right, and an allowance for older terms.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}
variable {L : ℕ} {b : ℝ}

/-- Cap for the two windows. -/
def cap (k : ℕ) (d : ℝ) : ℝ := 10^13*((k:ℝ)+1)*d

/-- Required deficit during and after the chosen block. -/
def need (k L : ℕ) (A B : ℕ → ℝ) (d b : ℝ) (j : ℕ) : ℝ :=
  rest A j + min (rest B j) b + d/50 + 10^9*d *
    (window A (cap k d) L j + window B (cap k d) L j)

/-- The right reserve b is only needed if the right mass runs low. -/
structure Block (k n r : ℕ) (A B W : ℕ → ℝ) (d t : ℝ) (L : ℕ) (y : ℝ) : Prop
    extends Close k n r A B W d t where
  lower : r+2 ≤ L
  upper : L ≤ r+10000
  nonneg : 0 ≤ y
  bsmall : y ≤ 5*d
  choice : y = 5*d ∨ 1/20 ≤ rest B (n/2)
  margin : ∀ j, L ≤ j → j < L+r → rest A j + y + d/10 ≤ ceiling k d-W j

lemma Close.block (p : Close k n r A B W d t) : ∃ L b, Block k n r A B W d t L b := by
  rcases le_or_gt (1/20) (rest B (n/2)) with hy|hy
  · refine ⟨r+2,0,p,le_rfl,by omega,le_rfl,by linarith [p.pos],Or.inr hy,?_⟩
    intro j hj hu
    simpa using p.surplus hj hu
  · refine ⟨r+10000,5*d,p,by omega,le_rfl,by linarith [p.pos],le_rfl,Or.inl rfl,?_⟩
    intro j hj hu
    linarith only [p.bonus hy hj (by omega),p.pos]

namespace Block

variable (p : Block k n r A B W d t L b)
include p

lemma l_pos : 1 ≤ L := by have := p.lower; omega

lemma length_bound : (L:ℝ) ≤ 10000*((k:ℝ)+1) := by
  have := p.upper
  have := p.rmax
  exact_mod_cast (show L ≤ 10000*(k+1) by omega)

lemma cap_lo : 10^13*d ≤ cap k d := by
  unfold cap
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p.pos.le]

lemma cap_pos : 0 ≤ cap k d := by linarith [p.cap_lo,p.pos]

lemma cost_bound : 10^9*d*(L*cap k d + L*cap k d) ≤ d/100 := by
  have hl := mul_le_mul_of_nonneg_right p.length_bound p.cap_pos
  unfold cap at hl ⊢
  linarith only [mul_le_mul_of_nonneg_right hl p.pos.le,
    mul_le_mul_of_nonneg_right p.small p.pos.le,p.pos]

lemma need_bounds (hj : L ≤ j) (hu : j ≤ n/2) :
    d/50 ≤ need k L A B d b j ∧
    need k L A B d b j ≤ rest A j + b + d/10 ∧
    need k L A B d b j ≤ 10^9*d := by
  have hw := window_bound (L := L) p.cap_pos p.f.left p.f.capL hu
  have hv := window_bound (L := L) p.cap_pos p.f.right p.f.capR hu
  have hp : 0 ≤ 10^9*d := by linarith [p.pos]
  have hl := mul_nonneg hp (add_nonneg hw.1 hv.1)
  have hc := (mul_le_mul_of_nonneg_left (add_le_add hw.2 hv.2) hp).trans p.cost_bound
  have hm := le_min (p.f.flip.rem_nonneg hu) p.nonneg
  have hs : need k L A B d b j ≤ rest A j + b + d/10 := by
    unfold need
    linarith only [hc,min_le_right (rest B j) b,p.pos]
  refine ⟨?_,hs,?_⟩
  · unfold need
    linarith only [hl,hm,p.f.rem_nonneg hu]
  · linarith only [hs,p.bsmall,p.pos,p.x_cap (i := j) (by have := p.lower; omega)]

lemma need_anti (hij : i ≤ j) : need k L A B d b j ≤ need k L A B d b i := by
  have hp : 0 ≤ 10^9*d := by linarith [p.pos]
  unfold need
  exact add_le_add (add_le_add_left (add_le_add (rest_anti p.f.left hij)
    (min_le_min (rest_anti p.f.right hij) le_rfl)) _)
    (mul_le_mul_of_nonneg_left (add_le_add (window_anti p.f.left hij)
      (window_anti p.f.right hij)) hp)

lemma mass_gap (hj : L ≤ j) (hu : j ≤ n/2) :
    2/5 ≤ ceiling k d - need k L A B d b j := by
  linarith only [(p.need_bounds hj hu).2.2,p.tiny,p.target.lower,p.pos]

end Block

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
