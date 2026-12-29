module

public import TruthMines.Results.MetricVoting.GroupScores.Certificate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjusting the potential for a fixed benchmark

On negative ranks, take the ratio of the adjustment to the magnitude of
the score. Set all the other ratios to their weighted mean. This gives
identity (5) for every group size at once, even when t has either sign.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {f : Tables} {b x y : ℝ}

def Tables.term (f : Tables) (b δ x : ℝ) : ℝ := (f.c b + f.t b * δ) * f.A x

def Tables.potential (f : Tables) (δ x : ℝ) : ℝ := f.W x + δ * max (f.A x) 0

structure Adjustment (f : Tables) (r δ : V → ℝ) : Prop where
  low : ∀ v, 0 ≤ δ v
  high : ∀ v, δ v ≤ f.D
  neg : ∀ v, f.A (r v) < 0 → δ v * (-f.A (r v)) = f.e (r v)
  total : ∀ b, 0 ≤ b → b ≤ 1 → ∑ v, f.term b (δ v) (r v) ≤ 0

theorem coeff_nonneg (hf : f.Checks) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ f.D) : 0 ≤ f.c b + f.t b * δ := by
  obtain ⟨_, hc, _, _, hct, _⟩ := hf.metric.mult b hb hb'
  rcases le_total 0 (f.t b) with h | h
  · exact add_nonneg hc (mul_nonneg h hd)
  · linarith only [hct, mul_le_mul_of_nonpos_left (hd'.trans hf.metric.D1) h]

private theorem mean_exists (hf : f.Checks) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : t ≤ f.D * s) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ f.D ∧ a * s = t := by
  rcases hs.eq_or_lt with he | hp
  · exact ⟨0, le_rfl, hf.metric.D0, by rw [← he, mul_zero] at h; rw [zero_mul]; linarith⟩
  · exact ⟨t/s, div_nonneg ht hs, (div_le_iff₀ hp).mpr h, div_mul_cancel₀ _ hp.ne'⟩

theorem exists_adjustment (hf : f.Checks) (r : V → ℝ)
    (hr : ∀ v, 0 ≤ r v) (hr' : ∀ v, r v ≤ 1) (ha : ∑ v, f.A (r v) ≤ 0) :
    ∃ δ, Adjustment f r δ := by
  let w (v : V) := max (-f.A (r v)) 0
  have hw (v : V) : 0 ≤ w v := le_max_right _ _
  have he (v : V) := hf.metric.e0 _ (hr v) (hr' v)
  have he' (v : V) : f.e (r v) ≤ f.D * w v := hf.metric.e_le _ (hr v) (hr' v)
  have hh : ∑ v, f.e (r v) ≤ f.D * ∑ v, w v := by
    rw [mul_sum]
    exact sum_le_sum fun v _ => he' v
  obtain ⟨a, a0, aD, hmean⟩ := mean_exists hf (sum_nonneg fun v _ => hw v)
    (sum_nonneg fun v _ => he v) hh
  let δ (v : V) := if f.A (r v) < 0 then f.e (r v) / (-f.A (r v)) else a
  have hneg (v : V) (h : f.A (r v) < 0) : δ v * -f.A (r v) = f.e (r v) := by
    rw [show δ v = _ from ite_eq_left h]
    exact div_mul_cancel₀ _ (neg_pos.mpr h).ne'
  have hid (v : V) : δ v * f.A (r v) =
      a * f.A (r v) + a * w v - f.e (r v) := by
    by_cases h : f.A (r v) < 0
    · have h' : w v = -f.A (r v) := max_eq_left (neg_pos.mpr h).le
      rw [h']
      linarith only [hneg v h]
    · have hz : w v = 0 := max_eq_right (neg_nonpos.mpr (le_of_not_gt h))
      have he0 : f.e (r v) = 0 := le_antisymm (by simpa only [hz,mul_zero] using he' v) (he v)
      simp [δ, h, hz, he0]
  have htotal : ∑ v, δ v * f.A (r v) = a * ∑ v, f.A (r v) := by
    simp only [hid, sum_sub_distrib, sum_add_distrib, ← mul_sum, hmean, add_sub_cancel_right]
  refine ⟨δ, ?_, ?_, hneg, ?_⟩
  · intro v
    unfold δ
    split
    · exact div_nonneg (he v) (neg_pos.mpr ‹_›).le
    · exact a0
  · intro v
    unfold δ
    split
    next h =>
      have hw' : w v = -f.A (r v) := max_eq_left (neg_pos.mpr h).le
      exact (div_le_iff₀ (neg_pos.mpr h)).mpr (by rw [← hw']; exact he' v)
    · exact aD
  · intro b hb hb'
    have hterm (v : V) : f.term b (δ v) (r v) =
        f.c b * f.A (r v) + f.t b * (δ v * f.A (r v)) := by unfold Tables.term; ring
    simp only [hterm, sum_add_distrib, ← mul_sum, htotal]
    rw [← mul_assoc, ← add_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (coeff_nonneg hf hb hb' a0 aD) ha

theorem potential_mono (hf : f.Checks) {δ : ℝ} (h : 0 ≤ δ) :
    Monotone (f.potential δ) := fun _ _ hxy => add_le_add (hf.metric.Wmono hxy)
      (mul_le_mul_of_nonneg_left (max_le_max_right 0 (hf.monoA hxy)) h)

private theorem adjusted_mono (hf : f.Checks) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    f.c b * f.A x - f.t b * f.e x ≤ f.c b * f.A y - f.t b * f.e y := by
  obtain ⟨_, _, _, _, hneg, hpos, _⟩ := hf.metric.mult b hb hb'
  have ha := sub_nonneg.mpr (hf.monoA hxy)
  obtain ⟨hl, hh⟩ := hf.metric.slope x y hx hxy hy
  rcases le_total 0 (f.t b) with h | h
  · linarith only [mul_le_mul_of_nonneg_left hh h, mul_le_mul_of_nonneg_right hpos ha]
  · linarith only [mul_le_mul_of_nonpos_left hl h, mul_le_mul_of_nonneg_right hneg ha]

/-- Comparison (6), including the correction when x has nonnegative score. -/
theorem term_lower (hf : f.Checks) {r δ : V → ℝ} (hd : Adjustment f r δ)
    (v : V) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hxr : x ≤ r v) (hr : r v ≤ 1) :
    f.c b * f.A x - f.t b * f.e x + f.t b * δ v * max (f.A x) 0 ≤
      f.term b (δ v) (r v) := by
  have hc := coeff_nonneg hf hb hb' (hd.low v) (hd.high v)
  unfold Tables.term
  rcases lt_or_ge (f.A x) 0 with h | h
  · rw [max_eq_right h.le, mul_zero, add_zero]
    by_cases hn : f.A (r v) < 0
    · refine (adjusted_mono hf hb hb' hx hxr hr).trans ?_
      rw [← hd.neg v hn]
      exact le_of_eq (by ring)
    · have he := hf.metric.e_le x hx (hxr.trans hr)
      rw [max_eq_left (neg_pos.mpr h).le] at he
      obtain ⟨a, ha, ha', he'⟩ :=
        mean_exists hf (neg_pos.mpr h).le (hf.metric.e0 x hx (hxr.trans hr)) he
      rw [← he']
      refine le_trans ?_ (mul_nonneg hc (le_of_not_gt hn))
      linarith only [mul_nonpos_of_nonneg_of_nonpos (coeff_nonneg hf hb hb' ha ha') h.le]
  · have he := hf.metric.e_le x hx (hxr.trans hr)
    rw [max_eq_right (neg_nonpos.mpr h), mul_zero] at he
    rw [le_antisymm he (hf.metric.e0 x hx (hxr.trans hr)), max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (hf.monoA hxr) hc]

end TruthMines.MetricVoting.GroupScores
