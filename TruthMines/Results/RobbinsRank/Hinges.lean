module

public import TruthMines.Results.RobbinsRank.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Positive-part comparisons in Robbins' expected-rank bound
-/

@[expose] public section

namespace TruthMines.Results.RobbinsRank

noncomputable section

open Finset

variable {x y z a b t : ℝ}

lemma blend_mono (ht : 0 ≤ t) (ht' : t ≤ 1) {u v : ℝ} (h : x ≤ u) (h' : y ≤ v) :
    blend t x y ≤ blend t u v :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left h' ht)

lemma hinge_mono (h : x ≤ y) : hinge x ≤ hinge y := max_le_max h le_rfl

lemma hinge_chord (ht : 0 ≤ t) (ht' : t ≤ 1) :
    hinge (blend t x y) ≤ blend t (hinge x) (hinge y) := by
  refine max_le (blend_mono ht ht' (le_max_left _ _) (le_max_left _ _)) ?_
  simpa [blend, hinge] using blend_mono ht ht' (le_max_right x 0) (le_max_right y 0)

/-- Diminishing loss from downward shifts. -/
lemma loss_mono (h : x ≤ y) (ha : 0 ≤ a) :
    hinge x - hinge (x - a) ≤ hinge y - hinge (y - a) := by
  unfold hinge
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_right (by linarith : x - a ≤ 0), sub_self]
    exact sub_nonneg.mpr (hinge_mono (by linarith))
  rw [max_eq_left hx, max_eq_left (hx.trans h)]
  rcases le_total (y - a) 0 with hy | hy
  · rw [max_eq_right hy, max_eq_right (by linarith : x - a ≤ 0)]
    linarith
  rw [max_eq_left hy]
  linarith [le_max_left (x - a) 0]

lemma loss_step (h : x ≤ y) (a : ℝ) :
    hinge y - hinge (y - a) ≤ hinge x - hinge (x - a) + (y - x) := by
  have hc : hinge y ≤ hinge x + (y - x) := by
    refine max_le ?_ ?_ <;> unfold hinge <;> linarith [le_max_right x 0, le_max_left x 0]
  have := hinge_mono (show x - a ≤ y - a by linarith)
  linarith

/-- On an interpolation interval of width h, the deterministic part of
the margin may increase by at most R. The count jump goes the other way.
The error is needed only if at least one jump is possible. -/
lemma crossed_chord (ht : 0 ≤ t) (ht' : t ≤ 1) {n R : ℝ} (hn : 0 ≤ n)
    (hR : 0 ≤ R) (h : y - x ≤ R) :
    blend t (hinge (blend t x y)) (hinge (blend t x y - n)) ≤
      blend t (hinge x) (hinge (y - n)) + t * (1 - t) * R := by
  have ha := hinge_chord (x := x) (y := y) ht ht'
  have hb := hinge_chord (x := x - n) (y := y - n) ht ht'
  rw [show blend t (x - n) (y - n) = blend t x y - n by unfold blend; ring] at hb
  have he : hinge y - hinge (y - n) ≤ hinge x - hinge (x - n) + R := by
    rcases le_total y x with hu | hu
    · exact (loss_mono hu hn).trans (le_add_of_nonneg_right hR)
    · exact (loss_step hu n).trans (add_le_add_right h _)
  have hc := mul_le_mul_of_nonneg_left he (mul_nonneg ht (sub_nonneg.mpr ht'))
  apply le_trans (blend_mono ht ht' ha hb)
  unfold blend
  linarith

end

end TruthMines.Results.RobbinsRank
