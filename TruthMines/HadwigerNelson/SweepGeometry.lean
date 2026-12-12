import TruthMines.HadwigerNelson.ShiftAverage
import TruthMines.HadwigerNelson.RowEstimate

/-!
# Orienting the two obstructing arcs

In the narrow case the obstruction is across a column boundary.
In the wide case it is within the column. Reversing the direction of
rotation in the latter case gives exactly the same separation function.
-/

noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.HadwigerNelson

theorem hit_reflected (S : Finset ℝ) (a b θ : ℝ) :
    Hit S a b (-θ) ↔ Hit (reflected S) (-b) (-a) θ := by
  unfold Hit reflected
  constructor
  · rintro ⟨φ, hφ, k, hk, hk'⟩
    refine ⟨-φ, Finset.mem_image_of_mem _ hφ, -k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨φ, hφ, k, hk, hk'⟩
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
    refine ⟨ψ, hψ, -k, ?_, ?_⟩ <;> push_cast <;> linarith

theorem overlap_reflected (S : Finset ℝ) (L : ℝ) :
    overlap (reflected S) L = overlap S L := by
  unfold overlap
  rw [card_reflected, ← sweep_neg (hit_periodic S 0 L)]
  simp_rw [hit_reflected, neg_zero]
  rw [sweep_hit_eq (reflected S) (-L) 0, zero_sub, neg_neg]

/-- Orient directions so that both arcs are traversed starting at the
end determined by the row height. -/
def rays (S : Finset ℝ) (wide : Bool) := if wide then reflected S else S

theorem card_rays (S : Finset ℝ) (wide : Bool) : (rays S wide).card = S.card := by
  cases wide <;> simp [rays, card_reflected]

theorem overlap_rays (S : Finset ℝ) (wide : Bool) (L : ℝ) :
    overlap (rays S wide) L = overlap S L := by
  cases wide <;> simp [rays, overlap_reflected]

def otherArc (wide : Bool) (w t x : ℝ) : ℝ :=
  if wide then span (3 / 4 - t) (w - x) else -span t x

@[fun_prop] theorem continuous_otherArc (wide : Bool) {X : Type*} [TopologicalSpace X]
    {w t x : X → ℝ} (hw : Continuous w) (ht : Continuous t) (hx : Continuous x) :
    Continuous fun z => otherArc wide (w z) (t z) (x z) := by
  unfold otherArc span
  cases wide <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem narrow_cleared (S : Finset ℝ) {w t x a : ℝ} (h : Narrow w t x)
    (ha : 0 ≤ a) (ha' : a ≤ -span (3 / 4 - t) (w - x)) :
    cleared S (separation t) (otherArc false w t x) a ≤ saving S w t x := by
  let b := arcsin (3 / 4 - t)
  let c := arccos (w - x)
  have he : -span (3 / 4 - t) (w - x) = c - b := neg_sub ..
  rw [he] at ha'
  have hb : 0 ≤ b := arcsin_nonneg.mpr (by linarith [h.high])
  have hc : c - b ≤ turn := by unfold turn; linarith [arccos_le_pi (w-x), pi_pos]
  have hu := sweep_both S (a := b) (b := c) (c := π + arcsin t) (d := π + arccos x)
    (by linarith) hc
  rw [add_sub_add_left_eq_sub] at hu
  have hh : otherArc false w t x = arccos x - arcsin t := neg_sub ..
  rw [hh]
  have hp : c - b ≤ price w t x := by
    unfold price
    rw [he]
    exact (le_max_left ..).trans (le_add_of_nonneg_left
      (add_nonneg (le_max_right ..) (le_max_right ..)))
  have hs := sweep_mono (locked_meas S w t x)
    ((hit_meas ..).and (hit_meas ..))
    (fun θ => locked_short h.low h.high h.left h.right h.below h.before)
  refine (cleared_mono S _ _ ha ha').trans ?_
  unfold saving cost separation
  exact le_sub_iff_add_le'.mpr
    ((add_le_add_left hs _).trans (hu.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))))

theorem as_gt_ac {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ 1) (hxt : run t < x) :
    arccos x < arcsin t := by
  rw [← arccos_run ht]
  exact arccos_lt_arccos (by linarith [run_nonneg t]) hxt hx

structure Wide (w t x : ℝ) : Prop where
  low : 1 / 4 ≤ t
  high : t ≤ 1 / 2
  left : 867 / 1000 ≤ x
  right : 867 / 1000 ≤ w - x
  last : x ≤ 1
  above : run t < x
  beyond : run (3 / 4 - t) < w - x
  limit : w - x < run (t - 1 / 4)

/-- The extra same-column arc for the first choice can be charged in
full. The hypothesis on the other side excludes a second such arc. -/
theorem locked_wide {S : Finset ℝ} {w t x θ : ℝ} (h : Wide w t x)
    (hl : locked S w t x θ) :
    (Hit S (π + arccos x) (π + arcsin t) θ ∧ Hit S (arccos (w-x)) (arcsin (3/4-t)) θ) ∨
      Hit S (π - arcsin (1/2-t)) (π - arccos x) θ := by
  have ht := h.low
  have ht' := h.high
  have hf := as_gt_ac (by linarith : 0 ≤ t) h.last h.above
  have hg := as_gt_ac (by linarith : 0 ≤ 3 / 4 - t)
    (h.limit.le.trans (run_le_one _)) h.beyond
  have he := ac_gt_as (by linarith : 0 ≤ t - 1/4) (by linarith [h.right]) h.limit
  have h₂ := blocked_arcs (by linarith : 1/4 ≤ 3/4-t) (by linarith)
    (by linarith [h.left] : 867/1000 ≤ w-(w-x)) hl.2
  rw [sub_sub_cancel, sub_sub_cancel, show 1 / 2 - (3 / 4 - t) = t - 1 / 4 by ring] at h₂
  rcases blocked_arcs ht ht' h.right hl.1 with (hp | hp) | hp
  · left
    refine ⟨hp, ?_⟩
    rcases h₂ with (hq | hq) | hq
    · obtain ⟨φ, hφ, k, hk, hk'⟩ := hq
      refine ⟨φ, hφ, k-1, ?_, ?_⟩ <;> unfold turn at * <;> push_cast <;> linarith
    · linarith [hq.ordered]
    · linarith [hq.ordered]
  · exact Or.inr hp
  · linarith [hp.ordered]


theorem wide_cleared (S : Finset ℝ) {w t x a : ℝ} (h : Wide w t x)
    (ha : 0 ≤ a) (ha' : a ≤ span t x) :
    cleared (reflected S) (separation t) (otherArc true w t x) a ≤ saving S w t x := by
  let b := π + arccos x
  let c := π + arcsin t
  let e := π - arcsin (1/2-t)
  let f := π - arccos x
  let q := arcsin (3/4-t)
  let r := arccos (w-x)
  have he : -b - -c = span t x := by unfold span b c; ring
  have hc : -b - -c ≤ turn := by
    rw [he]
    unfold span turn
    linarith [arcsin_le_pi_div_two t, arccos_nonneg x, pi_pos]
  have hu := sweep_both (reflected S) (a := -c) (b := -b) (c := -q) (d := -r)
    (by linarith) hc
  rw [card_reflected, he, show -q - -c = separation t by unfold q c separation; ring,
    show -r - -q = otherArc true w t x by simp [otherArc, span, r, q, sub_eq_add_neg, add_comm]] at hu
  have hx : cost S w t x ≤
      sweep (fun θ => Hit (reflected S) (-c) (-b) θ ∧ Hit (reflected S) (-q) (-r) θ) +
        sweep (Hit (reflected S) (-f) (-e)) := by
    unfold cost
    rw [← sweep_neg (locked_periodic S w t x)]
    refine le_trans ?_ (sweep_or ((hit_meas ..).and (hit_meas ..)) (hit_meas ..))
    apply sweep_mono (by fun_prop) (by fun_prop)
    intro θ hl
    have hh := locked_wide h hl
    simp_rw [hit_reflected] at hh
    exact hh
  have hy := sweep_hit_le (reflected S) (-f) (-e)
  rw [card_reflected, show -e - -f = span (1 / 2 - t) x by unfold e f span; ring] at hy
  have hp : span t x + max (span (1/2-t) x) 0 ≤ price w t x :=
    (add_le_add_left (le_max_left ..) _).trans (le_add_of_nonneg_right (le_max_right ..))
  refine (cleared_mono _ _ _ ha ha').trans ?_
  unfold saving
  linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) S.card)]

end TruthMines.HadwigerNelson
