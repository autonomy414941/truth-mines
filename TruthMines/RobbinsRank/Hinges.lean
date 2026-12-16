module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Positive-part comparisons in Robbins' expected-rank bound
-/

@[expose] public section

namespace TruthMines.RobbinsRank

noncomputable section

open Finset

/-- The expected improvement is bounded using positive parts of margins. -/
def hinge (x : ℝ) : ℝ := max x 0

def blend (t x y : ℝ) : ℝ := (1-t)*x + t*y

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
    hinge x - hinge (x-a) ≤ hinge y - hinge (y-a) := by
  unfold hinge
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_right (by linarith : x-a ≤ 0), sub_self]
    exact sub_nonneg.mpr (hinge_mono (by linarith))
  rw [max_eq_left hx, max_eq_left (hx.trans h)]
  rcases le_total (y-a) 0 with hy | hy
  · rw [max_eq_right hy, max_eq_right (by linarith : x-a ≤ 0)]
    linarith
  rw [max_eq_left hy]
  linarith [le_max_left (x-a) 0]

lemma loss_step (h : x ≤ y) (a : ℝ) :
    hinge y - hinge (y-a) ≤ hinge x - hinge (x-a) + (y-x) := by
  have hc : hinge y ≤ hinge x + (y-x) := by
    refine max_le ?_ ?_ <;> unfold hinge <;> linarith [le_max_right x 0, le_max_left x 0]
  have := hinge_mono (show x-a ≤ y-a by linarith)
  linarith

/-- At most one eligible past point gives a Bernoulli count. Replacing
it by a Poisson count with the same mean is conservative. Indeed, the
loss for *any* list of downward shifts is bounded by the sum of their
separate losses, which depends in expectation only on the intensity. -/
lemma joint_loss (x : ℝ) (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w) :
    hinge x - hinge (x - ws.sum) ≤ (ws.map fun w => hinge x - hinge (x-w)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    specialize ih hw.2
    have hu := loss_mono (show x - w ≤ x by linarith [hw.1])
      (List.sum_nonneg hw.2)
    simp only [List.map_cons, List.sum_cons]
    rw [← sub_sub]
    linarith

/-- On an interpolation interval of width h, the deterministic part of
the margin may increase by at most R. The count jump goes the other way.
The error is needed only if at least one jump is possible. -/
lemma crossed_chord (ht : 0 ≤ t) (ht' : t ≤ 1) {n R : ℝ} (hn : 0 ≤ n)
    (hR : 0 ≤ R) (h : y - x ≤ R) :
    blend t (hinge (blend t x y)) (hinge (blend t x y - n)) ≤
      blend t (hinge x) (hinge (y-n)) + t*(1-t)*R := by
  have ha := hinge_chord (x := x) (y := y) ht ht'
  have hb := hinge_chord (x := x-n) (y := y-n) ht ht'
  rw [show blend t (x-n) (y-n) = blend t x y - n by unfold blend; ring] at hb
  have he : hinge y - hinge (y-n) ≤ hinge x - hinge (x-n) + R := by
    rcases le_total y x with hu | hu
    · exact (loss_mono hu hn).trans (le_add_of_nonneg_right hR)
    · exact (loss_step hu n).trans (add_le_add_right h _)
  have hc := mul_le_mul_of_nonneg_left he (mul_nonneg ht (sub_nonneg.mpr ht'))
  apply le_trans (blend_mono ht ht' ha hb)
  unfold blend
  linarith

/-- Missing probability mass is placed at zero in both Panjer tables.
For an upper bound it suffices to add back the missing first moment of
the positive summand. -/
lemma omitted (h : 0 ≤ x) (h' : 0 ≤ y) :
    hinge (z + x - y) ≤ hinge z + x := by
  unfold hinge
  apply max_le <;> linarith [le_max_left z 0, le_max_right z 0]

end

end TruthMines.RobbinsRank
