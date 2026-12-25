module

public import TruthMines.Results.HadwigerNelson.ShiftAverage
public import TruthMines.Results.HadwigerNelson.RowEstimate

/-!
# Orienting the two obstructing arcs

In the narrow case the obstruction is across a column boundary.
In the wide case it is within the column. Reversing the direction of
rotation in the latter case gives exactly the same separation function.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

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

/-- The angular threshold between the two charges. At depth `u` from
the cut it uses depth `5u/3` in the circle equation. -/
def threshold (w r x : ℝ) : ℝ := w-r + 5*(r-x)/3

theorem Narrow.direction {w t x θ : ℝ} (h : Narrow w t x)
    (hp : Risk w t x (cos θ) (sin θ)) : w-x ≤ cos θ ∧ 3/4-t ≤ sin θ := by
  have ht := h.low
  have ht' := h.high
  rcases hp with ⟨hl,hr,hd,hu⟩ | ⟨hx,hy|hy⟩
  · have hs : sin θ ^ 2 ≤ t ^ 2 := by nlinarith
    have hc : cos θ ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith [h.below,h.left,cos_sq_add_sin_sq θ,run_sq (t := t) ⟨by linarith, by linarith⟩]
  · exact ⟨hx,by linarith⟩
  · nlinarith [cos_sq_add_sin_sq θ,h.right]

theorem narrow_cleared (S : Finset ℝ) {w t r x a : ℝ} (h : Narrow w t x)
    (hr : x ≤ r) (ha : 0 ≤ a) (ha' : a ≤ -span (3 / 4 - t) (threshold w r x)) :
    cleared S (separation t) (otherArc false w t x) a ≤ saving S w t r x := by
  let b := arcsin (3 / 4 - t)
  let c := arccos (threshold w r x)
  let d := arccos (w-x)
  have he : -span (3 / 4 - t) (threshold w r x) = c - b := neg_sub ..
  rw [he] at ha'
  have hb : 0 ≤ b := arcsin_nonneg.mpr (by linarith [h.high])
  have hc : c - b ≤ turn := by unfold turn; linarith [arccos_le_pi (threshold w r x), pi_pos]
  have hcd : c ≤ d := arccos_le_arccos (by unfold threshold; linarith)
  have hd : d - c ≤ turn := by unfold turn; linarith [arccos_le_pi (w-x), pi_pos]
  have hn : sweep (sent w t r x) ≤ d - c := by
    refine le_trans ?_ (sweep_arc hcd hd).le
    apply sweep_mono (by fun_prop) (by fun_prop)
    rintro θ ⟨hp,hq⟩
    obtain ⟨hx,hy⟩ := h.direction hp
    have hx' : 0 ≤ cos θ := by linarith [h.right]
    obtain ⟨k,hk,_⟩ := acute hx' (by linarith [h.high])
    rw [transfer,ite_eq_right (not_lt.mpr hx')] at hq
    refine ⟨k,?_,?_⟩
    · rw [hk]
      exact arccos_le_arccos (by unfold threshold; linarith)
    · rw [hk]
      exact arccos_le_arccos hx
  have hu := sweep_both S (a := b) (b := c) (c := π + arcsin t) (d := π + arccos x)
    (by linarith) hc
  rw [add_sub_add_left_eq_sub] at hu
  have hh : otherArc false w t x = arccos x - arcsin t := neg_sub ..
  rw [hh]
  have hp : d - b ≤ price w t x := by
    unfold price span
    rw [neg_sub]
    exact (le_max_left ..).trans (le_add_of_nonneg_left
      (add_nonneg (le_max_right ..) (le_max_right ..)))
  have hs : sweep (joint S w t r x) ≤
      sweep (fun θ => Hit S b c θ ∧ Hit S (π + arcsin t) (π + arccos x) θ) := by
    apply sweep_mono (by fun_prop) (by fun_prop)
    intro θ hj
    refine ⟨?_, (locked_short h.low h.high h.left h.right h.below h.before
      (joint_locked h.low hj)).2⟩
    obtain ⟨φ,hφ,hp',hq⟩ := hj.1
    obtain ⟨hx,hy⟩ := h.direction hp'
    have hx' : 0 ≤ cos (θ+φ) := by linarith [h.right]
    obtain ⟨k,hk,hk'⟩ := acute hx' (by linarith [h.high])
    rw [transfer,ite_eq_right (not_lt.mpr hx')] at hq
    refine ⟨φ,hφ,k,(arcsin_le_arcsin hy).trans_eq hk'.symm,hk.trans_le ?_⟩
    exact arccos_le_arccos (by unfold threshold; linarith)
  refine (cleared_mono S _ _ ha ha').trans ?_
  unfold saving cost separation
  have hm := Nat.cast_nonneg (α := ℝ) S.card
  linarith [mul_le_mul_of_nonneg_left hp hm, mul_le_mul_of_nonneg_left hn hm]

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


theorem wide_cleared (S : Finset ℝ) {w t x a : ℝ} (r : ℝ) (h : Wide w t x)
    (ht : t ≤ 3/8)
    (ha : 0 ≤ a) (ha' : a ≤ span t x) :
    cleared (reflected S) (separation t) (otherArc true w t x) a ≤ saving S w t r x := by
  have hz : sent w t r x = fun _ => False := by
    ext θ
    refine iff_false_intro ?_
    rintro ⟨⟨_, hc, _⟩ | ⟨hc, hs|hs⟩, hq⟩
    · rw [transfer, ite_eq_left (by linarith : cos θ < 0)] at hq
      rcases hq with hq | hq <;> linarith [h.low]
    · have hx : run (3/4-t) ^ 2 < cos θ ^ 2 := by nlinarith [h.beyond, run_nonneg (3/4-t)]
      have hy : (3/4-t) ^ 2 ≤ sin θ ^ 2 := by nlinarith
      nlinarith [cos_sq_add_sin_sq θ, run_sq (t := 3/4-t) ⟨by linarith,by linarith [h.low]⟩]
    · nlinarith [cos_sq_add_sin_sq θ,h.low,h.right]
  let b := π + arccos x
  let c := π + arcsin t
  let e := π - arcsin (1/2-t)
  let f := π - arccos x
  let q := arcsin (3/4-t)
  let lastAngle := arccos (w-x)
  have he : -b - -c = span t x := by unfold span b c; ring
  have hc : -b - -c ≤ turn := by
    rw [he]
    unfold span turn
    linarith [arcsin_le_pi_div_two t, arccos_nonneg x, pi_pos]
  have hu := sweep_both (reflected S) (a := -c) (b := -b) (c := -q) (d := -lastAngle)
    (by linarith) hc
  rw [card_reflected, he, show -q - -c = separation t by unfold q c separation; ring,
    show -lastAngle - -q = otherArc true w t x by simp [otherArc, span, lastAngle, q, sub_eq_add_neg, add_comm]] at hu
  have hx : sweep (locked S w t x) ≤
      sweep (fun θ => Hit (reflected S) (-c) (-b) θ ∧ Hit (reflected S) (-q) (-lastAngle) θ) +
        sweep (Hit (reflected S) (-f) (-e)) := by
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
  have hj : sweep (joint S w t r x) ≤ sweep (locked S w t x) :=
    sweep_mono (by fun_prop) (locked_meas ..) (fun _ => joint_locked h.low)
  unfold saving cost
  rw [hz,show sweep (fun _ => False) = 0 by simp [sweep],mul_zero,zero_add]
  linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) S.card)]

end TruthMines.Results.HadwigerNelson
