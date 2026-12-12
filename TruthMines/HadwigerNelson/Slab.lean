import TruthMines.HadwigerNelson.ChordEnvelope
import TruthMines.HadwigerNelson.RowEstimate

/-!
# Certifying one horizontal slab

The interval of heights and the two cuts are in a `Profile`. Its
reflected profile controls the right choice. The three angular costs
are majorised by one affine function over the whole interval.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson.Grid

def quarter : ℕ := 250000000000
def half : ℕ := 500000000000
def threeEighths : ℕ := 375000000000
def threeQuarters : ℕ := 750000000000
def minCut : ℕ := 867000000000
def maxCut : ℕ := 980000000000
def maxRight : ℕ := 950000000000
def maxWidth : ℕ := 1850000000000

@[simp] theorem val_quarter : val quarter = 1 / 4 := by norm_num [val, quarter, scale]
@[simp] theorem val_half : val half = 1 / 2 := by norm_num [val, half, scale]
@[simp] theorem val_threeEighths : val threeEighths = 3 / 8 := by norm_num [val, threeEighths, scale]
@[simp] theorem val_threeQuarters : val threeQuarters = 3 / 4 := by norm_num [val, threeQuarters, scale]
@[simp] theorem val_minCut : val minCut = 867 / 1000 := by norm_num [val, minCut, scale]
@[simp] theorem val_maxCut : val maxCut = 98 / 100 := by norm_num [val, maxCut, scale]
@[simp] theorem val_maxRight : val maxRight = 95 / 100 := by norm_num [val, maxRight, scale]
@[simp] theorem val_maxWidth : val maxWidth = 37 / 20 := by norm_num [val, maxWidth, scale]

namespace Profile

def flip (p : Profile) (w : ℕ) : Profile :=
  ⟨threeQuarters - p.a, threeQuarters - p.b, w - p.x, w - p.y⟩

def small (p : Profile) : Profile := ⟨half - p.a, half - p.b, p.x, p.y⟩

def goodCut (w x : ℕ) : Bool :=
  decide (minCut ≤ x ∧ x ≤ maxCut ∧ x + minCut ≤ w ∧ w ≤ x + maxRight)

def check (p : Profile) (w : ℕ) : Bool :=
  decide (quarter ≤ p.a ∧ p.a ≤ p.b ∧ p.b ≤ threeEighths ∧ w ≤ maxWidth) &&
    goodCut w p.x && goodCut w p.y

structure Slab (p : Profile) (w : ℕ) : Prop where
  low : quarter ≤ p.a
  ordered : p.a ≤ p.b
  high : p.b ≤ threeEighths
  first : Cut (val w) (val p.x)
  last : Cut (val w) (val p.y)

variable {p : Profile} {w : ℕ} {u : ℝ}

theorem cut_of_good {x : ℕ} (hw : w ≤ maxWidth) (h : goodCut w x = true) :
    Cut (val w) (val x) := by
  obtain ⟨hl, hr, hl', hr'⟩ := of_decide_eq_true h
  have he := val_mono hw
  have h₁ := val_mono hl
  have h₂ := val_mono hr
  have h₃ := val_mono hl'
  have h₄ := val_mono hr'
  simp only [val_minCut, val_maxCut, val_maxRight, val_maxWidth, val_add] at he h₁ h₂ h₃ h₄
  exact ⟨he, h₁, by linarith, h₂, by linarith⟩

theorem slab_of_check (h : p.check w = true) : p.Slab w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb, hc, hw⟩, hx⟩, hy⟩ := h
  exact ⟨ha, hb, hc, cut_of_good hw hx, cut_of_good hw hy⟩

namespace Slab

theorem heights (h : p.Slab w) :
    1 / 4 ≤ val p.a ∧ val p.a ≤ val p.b ∧ val p.b ≤ 3 / 8 := by
  simpa only [val_quarter, val_threeEighths] using
    And.intro (val_mono h.low) (And.intro (val_mono h.ordered) (val_mono h.high))

theorem t_range (h : p.Slab w) (hu : u ∈ Icc (0 : ℝ) 1) :
    p.t u ∈ Icc (1 / 4 : ℝ) (3 / 8) := by
  obtain ⟨ha, hb, hc⟩ := h.heights
  exact mix_mem hu ⟨ha, hb.trans hc⟩ ⟨ha.trans hb, hc⟩

theorem cut (h : p.Slab w) (hu : u ∈ Icc (0 : ℝ) 1) : Cut (val w) (p.r u) := by
  have hl := mix_mem hu ⟨h.first.left, h.first.left'⟩ ⟨h.last.left, h.last.left'⟩
  have hr := mix_mem hu ⟨h.first.right, h.first.right'⟩ ⟨h.last.right, h.last.right'⟩
  rw [show mix (val w - val p.x) (val w - val p.y) u = val w - p.r u by unfold r mix; ring] at hr
  exact ⟨h.first.width, hl.1, hr.1, hl.2, hr.2⟩

theorem valid (h : p.Slab w) : p.Valid := by
  obtain ⟨ha, hb, hc⟩ := h.heights
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    h.first.in_strip.2, h.last.in_strip.2⟩

theorem half_bounds (h : p.Slab w) : p.a ≤ half ∧ p.b ≤ half :=
  ⟨h.ordered.trans (h.high.trans (by decide)), h.high.trans (by decide)⟩

theorem top_bounds (h : p.Slab w) : p.a ≤ threeQuarters ∧ p.b ≤ threeQuarters :=
  ⟨h.ordered.trans (h.high.trans (by decide)), h.high.trans (by decide)⟩

theorem cut_bounds (h : p.Slab w) : p.x ≤ w ∧ p.y ≤ w := by
  constructor
  · by_contra! h'
    linarith [val_strict h', h.first.right]
  · by_contra! h'
    linarith [val_strict h', h.last.right]

theorem flip_valid (h : p.Slab w) : (p.flip w).Valid := by
  obtain ⟨ha, hb, hc⟩ := h.heights
  constructor <;> simp only [flip, val_sub h.top_bounds.1, val_sub h.top_bounds.2,
    val_sub h.cut_bounds.1, val_sub h.cut_bounds.2, val_threeQuarters, mem_Icc] <;>
    first | constructor <;> linarith | linarith [h.first.right', h.last.right']

theorem small_valid (h : p.Slab w) : p.small.Valid := by
  obtain ⟨ha, hb, hc⟩ := h.heights
  exact ⟨by simp only [small, val_sub h.half_bounds.1, val_half]; constructor <;> linarith,
    by simp only [small, val_sub h.half_bounds.2, val_half]; constructor <;> linarith,
    h.valid.hx, h.valid.hy⟩

theorem flip_t (h : p.Slab w) (u : ℝ) : (p.flip w).t u = 3 / 4 - p.t u := by
  simp only [t, flip, val_sub h.top_bounds.1, val_sub h.top_bounds.2, val_threeQuarters]
  unfold mix
  ring

theorem flip_r (h : p.Slab w) (u : ℝ) : (p.flip w).r u = val w - p.r u := by
  simp only [r, flip, val_sub h.cut_bounds.1, val_sub h.cut_bounds.2]
  unfold mix
  ring

theorem small_t (h : p.Slab w) (u : ℝ) : p.small.t u = 1 / 2 - p.t u := by
  simp only [t, small, val_sub h.half_bounds.1, val_sub h.half_bounds.2, val_half]
  unfold mix
  ring

end Slab

def initial (p : Profile) (w : ℕ) : ℕ :=
  let q := p.flip w
  p.bound false p.a p.x + q.bound false q.a q.x + p.small.bound true p.small.a p.small.x

def finalCost (p : Profile) (w : ℕ) : ℕ :=
  let q := p.flip w
  p.bound false p.b p.y + q.bound false q.b q.y + p.small.bound true p.small.b p.small.y

def total (p : Profile) (w : ℕ) : ℕ := p.initial w + p.finalCost w

theorem affine_bound (h : p.Slab w) (hu : u ∈ Icc (0 : ℝ) 1) :
    baseline (val w) (p.t u) (p.r u) ≤ mix (val (p.initial w)) (val (p.finalCost w)) u := by
  have ha := estimate_mix h.valid hu false
  have hb := estimate_mix h.flip_valid hu false
  have hc := estimate_mix h.small_valid hu true
  simp only [Bool.false_eq_true, ite_false] at ha
  simp only [Bool.false_eq_true, ite_false, h.flip_t, h.flip_r] at hb
  simp only [ite_true, h.small_t, show p.small.r u = p.r u from rfl] at hc
  refine (add_le_add (add_le_add ha hb) hc).trans_eq ?_
  simp only [initial, finalCost, val_add, mix]
  ring

/-- Slack in the affine estimate, before integrating over the height. -/
def slack (p : Profile) (w : ℕ) (S : Finset ℝ) (u : ℝ) : ℝ :=
  S.card * mix (val (p.initial w)) (val (p.finalCost w)) u - row S (val w) (p.t u)

def reserve (p : Profile) (w : ℕ) (S : Finset ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, p.slack w S u

theorem slack_ge (S : Finset ℝ) (h : p.Slab w) (hu : u ∈ Icc (0 : ℝ) 1) :
    saved S (val w) (p.t u) (p.r u) +
    saved S (val w) (3 / 4 - p.t u) (val w - p.r u) ≤ p.slack w S u := by
  obtain ⟨hl, hr⟩ := h.t_range hu
  have hf := (row_estimate S hl hr (h.cut hu)).trans (mul_le_mul_of_nonneg_left
    (affine_bound h hu) (Nat.cast_nonneg (α := ℝ) S.card))
  unfold slack
  linarith

theorem ii_row_t (S : Finset ℝ) (p : Profile) (w : ℕ) :
    IntervalIntegrable (fun u => row S (val w) (p.t u)) volume 0 1 := by
  unfold row
  refine ii_of_bound ?_ (fun _ => abs_interval (abs_cost S _ _)) _ _
  apply measurable_interval
  unfold t
  exact measurable_cost S measurable_const
    ((continuous_mix continuous_const continuous_const continuous_fst).measurable) measurable_snd

theorem ii_slack (S : Finset ℝ) (p : Profile) (w : ℕ) :
    IntervalIntegrable (p.slack w S) volume 0 1 :=
  (Continuous.intervalIntegrable (by fun_prop) _ _).sub (ii_row_t S p w)

theorem reserve_eq (S : Finset ℝ) (p : Profile) (w : ℕ) :
    p.reserve w S = S.card * (val (p.total w) / 2) -
      ∫ u in (0 : ℝ)..1, row S (val w) (p.t u) := by
  unfold reserve slack
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (ii_row_t S p w), intervalIntegral.integral_const_mul, integral_mix, total, val_add]

theorem area_eq (S : Finset ℝ) (p : Profile) (w : ℕ) :
    (∫ y in val p.a..val p.b, row S (val w) y) = (val p.b - val p.a) *
      (S.card * (val (p.total w) / 2) - p.reserve w S) := by
  rw [reserve_eq, sub_sub_cancel]
  exact integral_mix_mul _ _ _

def funding (p : Profile) (w L : ℕ) : ℕ := p.tail L + (p.flip w).tail L

theorem reserve_funding (S : Finset ℝ) (h : p.Slab w) (L : ℕ) :
    val (p.funding w L) * overlap S (val L) ≤ p.reserve w S := by
  have he := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    (intervalIntegrable_const (c := val (p.funding w L) * overlap S (val L)))
    (ii_slack S p w) (fun u hu => by
      obtain ⟨hl, hr⟩ := h.t_range hu
      have hc := h.cut hu
      have ha := tail_lo h.valid hu L
      have hb := tail_lo h.flip_valid hu L
      rw [h.flip_t, h.flip_r] at hb
      rw [funding, val_add, add_mul]
      refine (add_le_add ?_ ?_).trans (slack_ge S h hu)
      · exact saved_tail S hl (by linarith) hc.right hc.in_strip.1 hc.width
          (val_nonneg _) (val_nonneg _) ha
      · exact saved_tail S (by linarith) (by linarith)
          (by rw [sub_sub_cancel]; exact hc.left) (by linarith [hc.in_strip.2]) hc.width
          (val_nonneg _) (val_nonneg _) hb)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, reserve] using he

theorem reserve_nonneg (S : Finset ℝ) (h : p.Slab w) : 0 ≤ p.reserve w S :=
  (mul_nonneg (val_nonneg _) (overlap_nonneg S (val_nonneg 0))).trans (reserve_funding S h 0)

end Profile
end TruthMines.HadwigerNelson.Grid
