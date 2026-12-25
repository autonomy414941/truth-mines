/-
Adapted from Green24/SharpHighSingle.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.HighDefs

/-!
# The singleton case of the high-price comparison

On the zeroth coordinate axis the gap condition cuts out an interval. `Arc`
reduces the comparison there to `Edge` and a stationary value in two triangle
regions. A common price `w/4` for the two leading internal terms pays for that
value, without normalizing any masses.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.Hi

/-- If `z` is within `t` of `x`, the positive part in the price bound admits
an affine upper bound. Swap the first two arguments to price `p`. -/
private lemma price_near (f : PhiFacts) {p u z x t l : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hz : 0 ≤ z) (hl : 0 ≤ l)
    (hlu : l ≤ u) (hlx : l ≤ x) (h : |x-z| ≤ t) :
    phi p u z ≤ l*p + (u-l)*(x-l) + u*(t-(x-z))/2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hmax : max (z-l) 0 ≤ x-l + (t-(x-z))/2 :=
    max_le (by linarith only [hlo]) (by linarith only [hlx, hhi])
  have hprice := f.price hu hp hz hl
  rw [max_eq_left (sub_nonneg.mpr hlu)] at hprice
  rw [f.swap12 p u z]
  linear_combination hprice + mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hlu) +
    mul_nonneg hl (sub_nonneg.mpr hhi) / 2

set_option maxHeartbeats 500000 in -- Normalize both prices and the quadratic slack together.
/-- Use the same price in the two terms starting from mass `p`. -/
private lemma price_pair (f : PhiFacts) {p r c d v w t : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hd : 0 ≤ d) (hw : 0 ≤ w) (hwv : w ≤ v)
    (hA : |v-d| ≤ t) (hB : |w-c| ≤ t)
    (he : p ≤ 2*r + 3*t + (v-d) + (w-c)) :
    phi p v c + phi p w d ≤ w*r + 3*(v+w)^2/10 + (v+3*w/2)*t := by
  have hl : 0 ≤ w/4 := by positivity
  have hlw : w/4 ≤ w := by linarith only [hw]
  have h₁ := price_near f hp (hw.trans hwv) hc hl (hlw.trans hwv) hlw hB
  have h₂ := price_near f hp hw hd hl hlw (hlw.trans hwv) hA
  have h₃ := mul_nonneg (sub_nonneg.mpr hwv)
    (show 0 ≤ t + (w-c) by linarith only [(abs_le.mp hB).1])
  linear_combination h₁ + h₂ + w * he / 2 + 3 * sq_nonneg (2*v-3*w) / 40 + h₃ / 2

section

variable {a b c d : Tri} {y v w : ℝ}

private lemma split_total (D : Data b c d y v w) :
    b 0 + c 1 + d 1 + b 2 = y := by
  have hb : b 1 = c 1 + d 1 := congrFun D.split 1
  rw [add_assoc (b 0) (c 1) (d 1), ← hb]
  exact D.total

set_option maxHeartbeats 700000 in -- Combine all six terms with the two triangle gaps.
/-- At the vertex in both triangles, the internal contribution leaves at
least the required allowance. The last four terms only need product caps. -/
private lemma stationary (f : PhiFacts) (D : Data b c d y v w) {t : ℝ}
    (he : 3*t = y - (v+w) - 3*b 2 + (v+w)/500000) (ht : 0 ≤ t)
    (hA : |v-d 1| ≤ t) (hA' : t ≤ v+d 1) (hB : |w-c 1| ≤ t) (hB' : t ≤ w+c 1) :
    3*(t^2 - (v-d 1)^2 - (w-c 1)^2)/4 ≤ allowance b c d y v w := by
  have hv := D.hw.trans D.hwv
  have hp : b 0 ≤ 2*b 2 + 3*t + (v-d 1) + (w-c 1) := by
    linarith only [split_total D, he, hv, D.hw]
  have h₀ := price_pair f (D.hb 0) (D.hc 1) (D.hd 1) D.hw D.hwv hA hB hp
  have h₁ : phi (b 1) v (c 2) + phi (b 1) w (d 2) ≤ v * b 2 := by
    have hb : b 2 = c 2 + d 2 := congrFun D.split 2
    rw [hb, mul_add]
    exact add_le_add (f.cap23 (D.hb 1) hv (D.hc 2))
      ((f.cap23 (D.hb 1) D.hw (D.hd 2)).trans (mul_le_mul_of_nonneg_right D.hwv (D.hd 2)))
  have h₂ : phi (b 2) v (c 0) + phi (b 2) w (d 0) ≤ b 2 * (v+w) := by
    rw [mul_add]
    exact add_le_add (f.cap12 (D.hb 2) hv (D.hc 0)) (f.cap12 (D.hb 2) D.hw (D.hd 0))
  have htri : 0 ≤ 2*t*(v+w) - t^2 + (v-d 1)^2 + (w-c 1)^2 := by
    have h := mul_nonneg ht (add_nonneg (sub_nonneg.mpr hA') (sub_nonneg.mpr hB'))
    linear_combination sq_nonneg (v-d 1+t/2) + sq_nonneg (w-c 1+t/2) + sq_nonneg t / 2 + h
  unfold allowance
  refine le_trans ?_ (le_max_right _ _)
  unfold mix
  linear_combination 3 * (h₀ + h₁ + h₂) + 2 * (v+w) * he + 3 * htri / 4 +
    (1/10 - 5/1000000) * sq_nonneg (v+w) + 3 * mul_nonneg hv ht / 2

private lemma axis_gap (h₁ : a 1 = 0) (h₂ : a 2 = 0) :
    gap a b (tot a) y = 3*a 0/4 * (4*y/3 - 2*b 0 - a 0) := by
  simp only [gap, tot, pair, h₁, h₂, zero_mul, add_zero]
  ring

private lemma axis_score (f : PhiFacts) (D : Data b c d y v w)
    (h₁ : a 1 = 0) (h₂ : a 2 = 0) :
    score a b c d y v w = arcVal (b 0) (y - (v+w)/1000000) (c 1) (d 1) v w (a 0) := by
  have hzero {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) : phi 0 u z = 0 :=
    le_antisymm (by simpa only [zero_mul] using f.cap12 (le_refl 0) hu hz)
      (f.nonneg (le_refl 0) hu hz)
  have hv := D.hw.trans D.hwv
  simp only [Hi.score, arcVal, mix, tot, gap, pair, h₁, h₂, zero_mul, add_zero,
    hzero hv (D.hd 2), hzero D.hw (D.hc 2), hzero hv (D.hd 0), hzero D.hw (D.hc 0)]
  ring

/-- A scalar endpoint is either a mass endpoint or a root of the gap. -/
private lemma axis_edge (f : PhiFacts) (D : Data b c d y v w) (e : Edge b c d y v w)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ y/2) (hu : s ≤ 4*y/3 - 2*b 0)
    (hend : s = 0 ∨ s = y/2 ∨ s = 4*y/3 - 2*b 0) :
    arcVal (b 0) (y - (v+w)/1000000) (c 1) (d 1) v w s ≤ allowance b c d y v w := by
  let u : Tri := fun i => if i = 0 then s else 0
  have h₁ : u 1 = 0 := rfl
  have h₂ : u 2 = 0 := rfl
  have hn : 0 ≤ u := by
    intro i
    change 0 ≤ (if i = 0 then s else 0)
    split
    · exact hs
    · exact le_rfl
  have htot : tot u = s := by
    change s + 0 + 0 = s
    simp
  have hg : gap u b (tot u) y = 3*s/4 * (4*y/3 - 2*b 0 - s) := axis_gap h₁ h₂
  have hi : Inside u b y := by
    refine ⟨hn, htot.le.trans ht, ?_⟩
    rw [hg]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  have he : tot u = y/2 ∨ gap u b (tot u) y = 0 := by
    rw [hg, htot]
    rcases hend with h | h | h
    · right; rw [h, mul_zero, zero_div, zero_mul]
    · exact Or.inl h
    · right; rw [h, sub_self, mul_zero]
  have h := e hi he
  rw [axis_score f D h₁ h₂] at h
  exact h

end

/-- On one axis, use the interval cut out by the mass and the factored gap. -/
theorem single (f : PhiFacts) (k : Arc) : Single := by
  intro a b c d y v w D e hi h₁ h₂
  have hs : 0 ≤ a 0 := hi.ha 0
  rcases eq_or_lt_of_le hs with hz | hpos
  · apply e hi
    right
    rw [axis_gap h₁ h₂, ← hz, mul_zero, zero_div, zero_mul]
  have ht : a 0 ≤ y/2 := by simpa only [tot, h₁, h₂, add_zero] using hi.ht
  have hg := hi.hg
  rw [axis_gap h₁ h₂] at hg
  have hu : a 0 ≤ 4*y/3 - 2*b 0 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hg (by positivity))
  let U := min (y/2) (4*y/3 - 2*b 0)
  have hsU : a 0 ≤ U := le_min ht hu
  let m := (y - (v+w) - 3*b 2 + (v+w)/500000)/3
  have hm : 3*m = y - (v+w) - 3*b 2 + (v+w)/500000 := by dsimp [m]; ring
  have hm' : 3*m = 3*(b 0 + c 1 + d 1) - (v+w) - 2*(y - (v+w)/1000000) := by
    linarith only [hm, split_total D]
  rw [axis_score f D h₁ h₂]
  refine k (D.hc 1) (D.hd 1) (D.hw.trans D.hwv) D.hw hs hsU hm' ?_ ?_ ?_
  · exact axis_edge f D e le_rfl (hs.trans ht) (hs.trans hu) (Or.inl rfl)
  · exact axis_edge f D e (hs.trans hsU) (min_le_left _ _) (min_le_right _ _)
      (Or.inr (min_choice _ _))
  · intro hm₀ _ hA hA' hB hB'
    exact stationary f D hm hm₀ hA hA' hB hB'

end TruthMines.Results.AffineTriples.Hi
