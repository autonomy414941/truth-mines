module

public import TruthMines.Results.HadwigerNelson.LayerAccounting

/-!
# Fitting the triangular layers to the circular boundaries

The default arc must contain the layer and the other arc must satisfy
its linear upper bound. These tests are made at the cut, using one
slope for each of the two arcs.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

structure Inside (q : Ramp) (F : Forecast) (w t r : ℝ) : Prop where
  below : r < run t
  margin : 5 * q.margin ≤ 3 * (run (3/4-t) - (w-r))
  height : q.margin * q.rate * run (w-r) ≤ run (3/4-t) - (w-r)
  head : run t - r ≤ F.head * t
  rise : 1 ≤ F.rise * t

structure Outside (q : Ramp) (F : Forecast) (w t r : ℝ) : Prop where
  middle : t ≤ 3/8
  beyond : run (3/4-t) < w-r
  limit : w-r + q.margin ≤ run (t-1/4)
  margin : run t + q.margin ≤ r
  height : q.margin * q.rate * t ≤ r - run t
  head : w-r - run (3/4-t) ≤ F.head * run (w-r + q.margin)
  rise : 1 ≤ F.rise * run (w-r + q.margin)

structure Fits (wide : Bool) (q : Ramp) (F : Forecast) (w t r : ℝ) : Prop where
  low : 1/4 ≤ t
  high : t ≤ 1/2
  left : 867/1000 ≤ r - q.margin
  right : 867/1000 ≤ w-r
  last : r ≤ 1
  shape : if wide then Outside q F w t r else Inside q F w t r

variable {q p : Ramp} {F : Forecast} {w t r u : ℝ} {wide : Bool}

theorem inside_estimate (hq : q.Valid) (h : Fits false q F w t r)
    (hu : 0 ≤ u) (hu' : u < q.margin) :
    Narrow w t (r-u) ∧ q.width u ≤ -span (3/4-t) (threshold w r (r-u)) ∧
      otherArc false w t (r-u) ≤ F.upper u := by
  have hc : Inside q F w t r := h.shape
  have ht := h.low
  have ht' := h.high
  have hx : r-u < run t := by linarith [hc.below]
  have hy : w-(r-u) < run (3/4-t) := by linarith [hc.margin]
  have hl : 867/1000 ≤ r-u := by linarith [h.left]
  have hr : 867/1000 ≤ w-(r-u) := by linarith [h.right]
  refine ⟨⟨ht, ht', hl, hr, hx, hy⟩, ?_, ?_⟩
  · let c := threshold w r (r-u)
    have h₀ : 0 ≤ w-r := by linarith [h.right]
    have h₁ : w-r ≤ c := by unfold c threshold; linarith
    have h₂ : c < run (3/4-t) := by unfold c threshold; linarith [hc.margin]
    have hs := (run_slope (h₀.trans h₁) h₂.le (run_le_one _)).2
    rw [arccos_run (by linarith : 0 ≤ 3/4-t)] at hs
    have hh : c = w-r + 5*u/3 := by unfold c threshold; ring
    have hg := Ramp.line_le (a := q.rate * run (w-r)) (b := 5/3)
      (m := run (3/4-t) - (w-r)) hu hu'.le (by rw [← mul_assoc]; exact hc.height)
      (by linarith [hc.margin])
    rw [span, neg_sub]
    apply le_of_mul_le_mul_right _ (run_pos (h₀.trans h₁) (h₂.trans_le (run_le_one _)))
    refine (mul_le_mul_of_nonneg_left (run_antitone h₀ h₁) (hq.width_nonneg u)).trans ?_
    rw [Ramp.width_inside ⟨hu, hu'.le⟩]
    linarith only [hh, hg, hs]
  · have hs := (run_slope (by linarith : 0 ≤ r-u) hx.le (run_le_one _)).1
    rw [arccos_run (by linarith : 0 ≤ t), run_run (by linarith : 0 ≤ t) (by linarith)] at hs
    have hm := run_antitone (by linarith : 0 ≤ r-u) hx.le
    rw [run_run (by linarith : 0 ≤ t) (by linarith)] at hm
    have hp := ac_gt_as (by linarith : 0 ≤ t) (by linarith) hx
    apply le_of_mul_le_mul_right _ (by linarith : 0 < t)
    change -(arcsin t - arccos (r-u)) * t ≤ (F.head + F.rise * u) * t
    linarith [hc.head, mul_le_mul_of_nonneg_left hc.rise hu,
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp.le)]

theorem outside_estimate (hf : F.Valid) (h : Fits true q F w t r)
    (hu : 0 ≤ u) (hu' : u < q.margin) :
    Wide w t (r-u) ∧ q.width u ≤ span t (r-u) ∧ otherArc true w t (r-u) ≤ F.upper u := by
  have hc : Outside q F w t r := h.shape
  have ht := h.low
  have ht' := h.high
  have hx : run t < r-u := by linarith [hc.margin]
  have hy : run (3/4-t) < w-(r-u) := by linarith [hc.beyond]
  have hl : 867/1000 ≤ r-u := by linarith [h.left]
  have hr : 867/1000 ≤ w-(r-u) := by linarith [h.right]
  have hz : w-(r-u) < run (t-1/4) := by linarith [hc.limit]
  have hx' : r-u ≤ 1 := by linarith [h.last]
  refine ⟨⟨ht, ht', hl, hr, hx', hx, hy, hz⟩, ?_, ?_⟩
  · have hs := (run_slope (run_nonneg _) hx.le hx').2
    rw [arccos_run (by linarith : 0 ≤ t), run_run (by linarith : 0 ≤ t) (by linarith)] at hs
    rw [Ramp.width_inside ⟨hu, hu'.le⟩, span]
    apply le_of_mul_le_mul_right _ (by linarith : 0 < t)
    have hg := Ramp.line_le (a := q.rate*t) (b := 1) (m := r-run t) hu hu'.le
      (by rw [← mul_assoc]; exact hc.height) (by linarith [hc.margin])
    linarith
  · have hy' := hz.trans_le (run_le_one _)
    have ht₀ : 0 ≤ 3/4-t := by linarith
    have hs := (run_slope (run_nonneg _) hy.le hy'.le).1
    rw [arccos_run ht₀] at hs
    have hm := run_antitone (run_nonneg _) hy.le
    have hg := run_antitone (by linarith : 0 ≤ w-(r-u)) (by linarith : w-(r-u) ≤ w-r+q.margin)
    have hp := as_gt_ac ht₀ hy'.le hy
    apply le_of_mul_le_mul_right _ (run_pos (by linarith : 0 ≤ w-(r-u)) hy')
    change (arcsin (3/4-t) - arccos (w-(r-u))) * _ ≤ (F.head + F.rise * u) * _
    linarith [hc.head, mul_le_mul_of_nonneg_left hc.rise hu,
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp.le),
      mul_le_mul_of_nonneg_left hg (show 0 ≤ F.head + F.rise * u from hf.nonneg hu)]

/-- Which one of the two cases may use the savings at this height? -/
def allowance (S : Finset ℝ) (wide : Bool) (w t r u : ℝ) : ℝ :=
  if (wide = true ↔ run t < r) then saving S w t r (r-u) else 0

def remaining (S : Finset ℝ) (wide : Bool) (p : Ramp) (w t r u : ℝ) : ℝ :=
  max (allowance S wide w t r u -
    cleared (rays S wide) (separation t) (otherArc wide w t (r-u)) (p.width u)) 0

theorem remaining_le (S : Finset ℝ) (wide : Bool) (hp : p.Valid) (hn : p.Nested q)
    (w t r u : ℝ) : remaining S wide q w t r u ≤ remaining S wide p w t r u :=
  max_le_max (sub_le_sub_left (cleared_mono _ _ _ (hp.width_nonneg u) (hn.width_le u)) _) le_rfl

theorem Fits.clears (S : Finset ℝ) (hq : q.Valid) (hf : F.Valid) (h : Fits wide q F w t r)
    (hu : 0 ≤ u) (hu' : u < q.margin) :
    cleared (rays S wide) (separation t) (otherArc wide w t (r-u)) (q.width u) ≤
      allowance S wide w t r u ∧ otherArc wide w t (r-u) ≤ F.upper u := by
  cases wide
  · obtain ⟨hn, hw, he⟩ := inside_estimate hq h hu hu'
    have hc : Inside q F w t r := h.shape
    simp only [allowance, Bool.false_eq_true, not_lt.mpr hc.below.le, iff_self, ite_true]
    exact ⟨narrow_cleared S hn (by linarith) (hq.width_nonneg u) hw, he⟩
  · obtain ⟨hn, hw, he⟩ := outside_estimate hf h hu hu'
    have hb : run t < r := by linarith [hn.above]
    simp only [allowance, hb, iff_self, ite_true]
    have hc : Outside q F w t r := h.shape
    exact ⟨wide_cleared S r hn hc.middle (hq.width_nonneg u) hw, he⟩


def budget (S : Finset ℝ) (rev wide : Bool) (p : Ramp) (w : ℝ) (R : ℝ → ℝ) (t u : ℝ) : ℝ :=
  remaining S wide p w (sideCoord rev (3/4) t) (sideCoord rev w (R t)) u

def increment (S : Finset ℝ) (rev wide : Bool) (p q : Ramp) (w : ℝ) (R : ℝ → ℝ) (t u : ℝ) : ℝ :=
  budget S rev wide p w R t u - budget S rev wide q w R t u

theorem increment_nonneg (S : Finset ℝ) (rev wide : Bool) (hp : p.Valid) (hn : p.Nested q)
    (w : ℝ) (R : ℝ → ℝ) (t u : ℝ) : 0 ≤ increment S rev wide p q w R t u :=
  sub_nonneg.mpr (remaining_le S wide hp hn _ _ _ _)

theorem ribbon_le (S : Finset ℝ) (rev : Bool) {R : ℝ → ℝ}
    (hp : p.Valid) (hq : q.Valid) (hn : p.Nested q) (hf : F.Valid)
    (h : Fits wide q F w (sideCoord rev (3/4) t) (sideCoord rev w (R t))) (hu : 0 ≤ u) :
    ribbon (rays S wide) rev p q F t u ≤ increment S rev wide p q w R t u := by
  by_cases hv : u < q.margin
  · obtain ⟨hl, hr⟩ := h.clears S hq hf hu hv
    let B := otherArc wide w (sideCoord rev (3/4) t) (sideCoord rev w (R t) - u)
    let D := separation (sideCoord rev (3/4) t)
    have h₀ := cleared_mono (rays S wide) D B (hp.width_nonneg u) (hn.width_le u)
    unfold increment budget remaining
    rw [max_eq_left (sub_nonneg.mpr (h₀.trans hl)), max_eq_left (sub_nonneg.mpr hl),
      sub_sub_sub_cancel_left, cleared, cleared, intervalIntegral.integral_interval_sub_left
        (ii_misses ..) (ii_misses ..)]
    exact intervalIntegral.integral_mono_on (hn.width_le u) (ii_misses ..)
      (ii_misses ..) (fun _ _ => misses_anti _ hr _)
  · have hh := le_of_not_gt hv
    rw [ribbon, Ramp.width_zero hh, Ramp.width_zero (hn.margin.trans hh),
      intervalIntegral.integral_same]
    exact increment_nonneg S rev wide hp hn _ _ _ _

theorem earns_increment (S : Finset ℝ) (rev : Bool) {R : ℝ → ℝ}
    (hp : p.Valid) (hq : q.Valid) (hn : p.Nested q) (hf : F.Valid)
    {a b h c L T : ℝ} (n : ℕ) (hl : 0 ≤ L) (hT : F.upper q.margin ≤ T)
    (hfit' : n = 0 ∨ T + (n+1:ℝ)*L ≤ h) (hc : MeanBound p q F c)
    (ha : 1/4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/8)
    (hh : 0 ≤ h) (ht : h ≤ turn)
    (hs : h ≤ 2157 / 1000 * (b-a))
    (hfit : ∀ t ∈ Icc a b, Fits wide q F w (sideCoord rev (3/4) t) (sideCoord rev w (R t))) :
    Earns (withinBand a b (increment S rev wide p q w R))
      (patchReward S p q F h c L T n) := by
  have he := restrict_ribbon (rays S wide) rev hp hq hn hf n hl hT hfit' hc ha hab hb hh ht hs
  simp only [patchReward, card_rays, overlap_rays] at he
  refine he.mono ?_ le_rfl
  intro t _ u hu
  unfold withinBand
  split
  next h => exact ribbon_le S rev hp hq hn hf (hfit _ ⟨h.1.le, h.2⟩) hu.1
  next => exact le_rfl

def emptyRamp : Ramp := ⟨0, 0⟩

theorem empty_valid : emptyRamp.Valid := ⟨le_rfl, depth_pos.le, le_rfl⟩

def sideSaving (S : Finset ℝ) (rev : Bool) (w : ℝ) (R : ℝ → ℝ) (t u : ℝ) : ℝ :=
  saving S w (sideCoord rev (3/4) t) (sideCoord rev w (R t)) (sideCoord rev w (R t) - u)

theorem both_shapes (S : Finset ℝ) (rev : Bool) {R : ℝ → ℝ}
    (hr : ∀ t ∈ Icc (1/4:ℝ) (3/8), Cut w (R t))
    {A B C : ℝ} (ha : Earns (budget S rev true emptyRamp w R) A)
    (hb : Earns (budget S rev false emptyRamp w R) B) (hc : C ≤ A+B) :
    Earns (sideSaving S rev w R) C := by
  refine ha.add hb ?_ hc
  intro t ht u hu
  have hm := sideCoord_mem rev ht.1 ht.2
  have hp := hr t ht
  have hj : 867/1000 ≤ w - (sideCoord rev w (R t) - u) := by
    unfold sideCoord
    split <;> linarith [hp.left, hp.right, hu.1]
  have hs := saving_nonneg S (sideCoord rev w (R t)) hm.1 hm.2 hj
  simp only [budget, remaining, Ramp.width_zero (p := emptyRamp) hu.1, cleared,
    intervalIntegral.integral_same, sub_zero, allowance, sideSaving]
  by_cases h : run (sideCoord rev (3/4) t) < sideCoord rev w (R t) <;>
    simp [h, max_eq_left hs]

end TruthMines.Results.HadwigerNelson
