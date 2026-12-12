import TruthMines.HadwigerNelson.Slab

/-!
# Certifying pairs of slabs

The horizontal widths are fixed across a pair of height intervals.
All angular comparisons follow from chords of the unit circle at their
endpoints. The two sides of the cut have separate comparison bands.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson.Grid

/-- Grid data for a comparison band. -/
structure Comparison where
  width : ℕ
  kink : ℕ
  margin : ℕ
  slope : ℕ
  head : ℕ
  rise : ℕ

namespace Comparison

def band (c : Comparison) : Band :=
  ⟨val c.width, val c.kink, val c.margin, val c.slope, val c.head, val c.rise⟩

def good (c : Comparison) : Bool := decide (c.kink ≤ c.width ∧ c.width < c.margin)

def fits (c : Comparison) (p q : Profile) : Bool :=
  decide (minCut + c.width ≤ min p.x p.y ∧ minCut ≤ min q.x q.y ∧
    0 < p.inward ∧ c.margin ≤ q.inward ∧
    c.slope * chordHi (min q.x q.y) ≤ scale * scale ∧
    (p.inwardHi + c.kink) * scale ≤ c.head * min p.a p.b ∧
    scale * scale ≤ c.rise * min p.a p.b)

def gross (c : Comparison) (L : ℕ) : ℕ :=
  down c.width (down c.margin c.slope + L)

def charge (c : Comparison) : ℕ :=
  let z := c.width - c.kink
  2 * up c.width c.head + (up c.slope (up c.width c.width) / 2 + 1) +
    up c.rise (up z z)

variable {c : Comparison} {p q : Profile} {w : ℕ} {u : ℝ}

theorem band_valid (h : c.good = true) : c.band.Valid := by
  obtain ⟨ha, hb⟩ := of_decide_eq_true h
  exact ⟨val_nonneg _, val_mono ha, val_strict hb, val_nonneg _, val_nonneg _⟩

theorem product_le {a b d e : ℕ} (h : a * b ≤ d * e) : val a * val b ≤ val d * val e := by
  unfold val
  have hh : (a : ℝ) * b ≤ d * (e : ℝ) := by exact_mod_cast h
  have h₀ := scale_real_pos
  field_simp
  exact hh

theorem band_fits (h : c.good = true) (hf : c.fits p q = true)
    (hp : p.Valid) (hq : q.Valid) (hu : u ∈ Icc (0 : ℝ) 1) (ht : 1 / 4 ≤ p.t u)
    (ht' : q.t u = 3 / 4 - p.t u) (hr' : q.r u = val w - p.r u) :
    c.band.Fits (val w) (p.t u) (p.r u) := by
  obtain ⟨hl, hr, hpi, hqi, hs, hh, hk⟩ := of_decide_eq_true hf
  obtain ⟨_, hm⟩ := of_decide_eq_true h
  have h₁ := (val_mono hl).trans (p.r_ends hu).1
  rw [val_add, val_minCut] at h₁
  have h₂ := (val_mono hr).trans (q.r_ends hu).1
  rw [val_minCut, hr'] at h₂
  have h₃ := (val_pos hpi).trans_le (Profile.inward_lo hp hu hpi)
  have h₄ := (val_mono hqi).trans (Profile.inward_lo hq hu (by omega))
  rw [ht', hr'] at h₄
  have h₅ := product_le hs
  rw [val_scale, one_mul] at h₅
  have h₆ := product_le hh
  rw [val_scale, mul_one, val_add] at h₆
  have h₇ := product_le hk
  rw [val_scale, one_mul] at h₇
  constructor
  · exact ht
  · exact (Profile.t_mem hp hu).2
  · exact le_sub_iff_add_le.mpr h₁
  · exact h₂
  · linarith
  · exact h₄
  · rw [← hr']
    exact (mul_le_mul_of_nonneg_left ((run_antitone (val_nonneg _) (q.r_ends hu).1).trans
      (chord_hi _)) (val_nonneg c.slope)).trans h₅
  · exact ((add_le_add_left (Profile.inward_hi hp hu) _).trans h₆).trans
      (mul_le_mul_of_nonneg_left (p.t_ends hu).1 (val_nonneg _))
  · exact h₇.trans (mul_le_mul_of_nonneg_left (p.t_ends hu).1 (val_nonneg _))

theorem credit_lo (h : c.good = true) (L : ℕ) :
    val (c.gross L) - val c.charge ≤ c.band.credit (val L) := by
  obtain ⟨hk, _⟩ := of_decide_eq_true h
  have h₁ : val (c.gross L) ≤ val c.width * (val c.margin * val c.slope + val L) := by
    refine (val_down ..).trans ?_
    rw [val_add]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (val_down ..) _) (val_nonneg _)
  have h₂ := val_up c.width c.head
  have h₃ := (mul_le_mul_of_nonneg_left (val_up c.width c.width) (val_nonneg c.slope)).trans
    (val_up ..)
  have h₄ := val_div_up (up c.slope (up c.width c.width)) (by decide : 0 < 2)
  push_cast at h₄
  have h₅ := (mul_le_mul_of_nonneg_left (val_up (c.width - c.kink) (c.width - c.kink))
    (val_nonneg c.rise)).trans (val_up ..)
  rw [val_sub hk] at h₅
  rw [charge, val_add, val_add, val_mul]
  push_cast
  simp only [Band.credit, band]
  linarith

end Comparison

def gapLo (p q : Profile) (w h : ℕ) : ℕ :=
  quotient h (chordHi p.a) + quotient h (chordHi (q.flip w).b)

def gapHi (p q : Profile) (w h : ℕ) : ℕ :=
  ceiling h (chord q.b) + ceiling h (chord (p.flip w).a)

private theorem step_bounds {x y : ℝ} {a b h : ℕ} (h₁ : val a ≤ x) (h₂ : y ≤ val b)
    (hy : y ≤ 1) (he : y - x = val h) (hb : 0 < chord b) :
    val (quotient h (chordHi a)) ≤ arcsin y - arcsin x ∧
    arcsin y - arcsin x ≤ val (ceiling h (chord b)) := by
  have hx := (val_nonneg _).trans h₁
  have hxy : x ≤ y := by linarith [val_nonneg h]
  have hs := sub_nonneg.mpr (arcsin_le_arcsin hxy)
  obtain ⟨hl, hr⟩ := asin_step hx hxy hy
  rw [he] at hl hr
  have hq : 0 < chordHi a := Nat.succ_pos _
  constructor
  · apply le_of_mul_le_mul_right _ (val_pos hq)
    exact (val_quotient ..).trans (hr.trans (mul_le_mul_of_nonneg_left
      ((run_antitone (val_nonneg _) h₁).trans (chord_hi _)) hs))
  · apply le_of_mul_le_mul_right _ (val_pos hb)
    exact (mul_le_mul_of_nonneg_left
      ((chord_lo _).trans (run_antitone (hx.trans hxy) h₂)) hs).trans
      (hl.trans (val_ceiling h hb))

theorem gap_bounds {p q : Profile} {w h : ℕ} (hp : p.Slab w) (hq : q.Slab w)
    (ha : q.a = p.a + h) (hb : q.b = p.b + h)
    (hc : 0 < chord q.b) (hd : 0 < chord (p.flip w).a)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    val (gapLo p q w h) ≤ shiftGap (p.t u) (q.t u) ∧
      shiftGap (p.t u) (q.t u) ≤ val (gapHi p q w h) := by
  have he : q.t u - p.t u = val h := by
    simp only [Profile.t, ha, hb, val_add, mix]
    ring
  have h₁ := p.t_ends hu
  have h₂ := q.t_ends hu
  rw [min_eq_left hp.ordered] at h₁
  rw [max_eq_right hq.ordered] at h₂
  have h₃ := (q.flip w).t_ends hu
  have h₄ := (p.flip w).t_ends hu
  rw [hq.flip_t, min_eq_right (show (q.flip w).b ≤ (q.flip w).a from Nat.sub_le_sub_left hq.ordered threeQuarters)] at h₃
  rw [hp.flip_t, max_eq_left (show (p.flip w).b ≤ (p.flip w).a from Nat.sub_le_sub_left hp.ordered threeQuarters)] at h₄
  have hf := step_bounds h₁.1 h₂.2 (by linarith [(hq.t_range hu).2]) he hc
  have hg := step_bounds h₃.1 h₄.2 (by linarith [(hp.t_range hu).1])
    (by linarith : 3 / 4 - p.t u - (3 / 4 - q.t u) = val h) hd
  rw [gapLo, gapHi, val_add, val_add]
  exact ⟨add_le_add hf.1 hg.1, add_le_add hf.2 hg.2⟩

/-- Bands to the left and right of the cuts. -/
structure Pair where
  left : Comparison
  right : Comparison

namespace Pair

def gross (c : Pair) (L : ℕ) : ℕ := c.left.gross L + c.right.gross L
def charge (c : Pair) : ℕ := c.left.charge + c.right.charge
def debt (c : Pair) : ℕ := c.left.width + c.right.width

def check (c : Pair) (p q : Profile) (w L h : ℕ) : Bool :=
  let v := min c.left.head c.right.head
  decide (q.a = p.a + h ∧ q.b = p.b + h ∧ 0 < chord q.b ∧ 0 < chord (p.flip w).a ∧
    gapHi p q w h ≤ v ∧ L ≤ gapLo p q w h + v) &&
  c.left.good && c.right.good &&
  c.left.fits p (p.flip w) && c.left.fits q (q.flip w) &&
  c.right.fits (p.flip w) p && c.right.fits (q.flip w) q

variable {c : Pair} {p q : Profile} {w L h : ℕ}

theorem pointwise (S : Finset ℝ) (hp : p.Slab w) (hq : q.Slab w)
    (hcheck : c.check p q w L h = true) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S.card * (val (c.gross L) - val c.charge) - val c.debt * overlap S (val L) ≤
      p.slack w S u + q.slack w S u := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb, hc, hd, he, hf⟩, hl⟩, hr⟩, hpl⟩, hql⟩, hpr⟩, hqr⟩ := hcheck
  obtain ⟨hg, hg'⟩ := gap_bounds hp hq ha hb hc hd hu
  have lo := val_mono hf
  have hi := val_mono he
  rw [val_add, val_min] at lo
  rw [val_min] at hi
  have l₁ := (hg'.trans hi).trans (min_le_left ..)
  have l₂ := lo.trans (add_le_add hg (min_le_left ..))
  have r₁ := (hg'.trans hi).trans (min_le_right ..)
  have r₂ := lo.trans (add_le_add hg (min_le_right ..))
  have h₁ := Comparison.band_fits hl hpl hp.valid hp.flip_valid hu (hp.t_range hu).1
    (hp.flip_t u) (hp.flip_r u)
  have h₂ := Comparison.band_fits hl hql hq.valid hq.flip_valid hu (hq.t_range hu).1
    (hq.flip_t u) (hq.flip_r u)
  have hn := Band.pair_saved S hp.first.width (Comparison.band_valid hl) h₁ h₂ l₁ l₂
  have h₃ := Comparison.band_fits (w := w) hr hpr hp.flip_valid hp.valid hu
    (by rw [hp.flip_t]; linarith [(hp.t_range hu).2])
    (by rw [hp.flip_t, sub_sub_cancel]) (by rw [hp.flip_r, sub_sub_cancel])
  have h₄ := Comparison.band_fits (w := w) hr hqr hq.flip_valid hq.valid hu
    (by rw [hq.flip_t]; linarith [(hq.t_range hu).2])
    (by rw [hq.flip_t, sub_sub_cancel]) (by rw [hq.flip_r, sub_sub_cancel])
  rw [hp.flip_t, hp.flip_r] at h₃
  rw [hq.flip_t, hq.flip_r] at h₄
  rw [← shiftGap_flip] at r₁ r₂
  have hm := Band.pair_saved S hp.first.width (Comparison.band_valid hr) h₄ h₃ r₁ r₂
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (Comparison.credit_lo hl L) (Comparison.credit_lo hr L))
    (Nat.cast_nonneg (α := ℝ) S.card)
  rw [gross, charge, debt, val_add, val_add, val_add]
  change _ - val c.left.width * _ ≤ _ at hn
  change _ - val c.right.width * _ ≤ _ at hm
  linarith [Profile.slack_ge S hp hu, Profile.slack_ge S hq hu]

theorem reserve_pair (S : Finset ℝ) (hp : p.Slab w) (hq : q.Slab w)
    (hc : c.check p q w L h = true) :
    S.card * (val (c.gross L) - val c.charge) - val c.debt * overlap S (val L) ≤
      p.reserve w S + q.reserve w S := by
  have he := intervalIntegral.integral_mono_on (zero_le_one' ℝ) intervalIntegrable_const
    ((Profile.ii_slack S p w).add (Profile.ii_slack S q w)) (fun _ hu => pointwise S hp hq hc hu)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (Profile.ii_slack S p w)
    (Profile.ii_slack S q w), sub_zero, one_smul] at he
  exact he

end Pair
end TruthMines.HadwigerNelson.Grid
