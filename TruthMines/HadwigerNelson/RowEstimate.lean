import TruthMines.HadwigerNelson.CircularEstimate
import TruthMines.HadwigerNelson.Placement

/-!
# Saving angular mass across a row

At each height choose a cut `r` and count the first choice to its left,
the second to its right. We keep the saving from using the joint test.
Long arcs recover the angular overlap spent in the paired estimate.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson

def saved (S : Finset ℝ) (w t r : ℝ) : ℝ :=
  ∫ x in w - 1..r, saving S w t x

theorem ii_saving (S : Finset ℝ) (w t a b : ℝ) :
    IntervalIntegrable (saving S w t) volume a b :=
  ((Continuous.intervalIntegrable (continuous_price w t) a b).const_mul
    (S.card : ℝ)).sub (ii_cost S w t a b)

theorem ii_slice (S : Finset ℝ) (w t r a b : ℝ) :
    IntervalIntegrable (fun u => saving S w t (r - u)) volume a b := by
  simpa only [sub_sub_cancel] using (ii_saving S w t (r - a) (r - b)).comp_sub_left r

theorem saved_eq (S : Finset ℝ) (w t r : ℝ) :
    saved S w t r = S.card * (∫ x in w - 1..r, price w t x) -
      ∫ x in w - 1..r, cost S w t x := by
  unfold saved saving
  rw [intervalIntegral.integral_sub
    (((continuous_price w t).intervalIntegrable _ _).const_mul _) (ii_cost S w t _ _),
    intervalIntegral.integral_const_mul]

theorem row_estimate (S : Finset ℝ) {w t r : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 3 / 8)
    (hc : Cut w r) :
    row S w t + saved S w t r + saved S w (3 / 4 - t) (w - r) ≤ S.card * baseline w t r := by
  have he := intervalIntegral.integral_comp_sub_left (a := w - 1) (b := w - r) (cost S w t) w
  rw [sub_sub_cancel, sub_sub_cancel] at he
  have hs (x : ℝ) : cost S w t (w - x) = cost S w (3 / 4 - t) x := by
    rw [← cost_symm S w t (w - x), sub_sub_cancel w x]
  simp_rw [hs] at he
  unfold row
  rw [saved_eq, saved_eq, he, ← intervalIntegral.integral_add_adjacent_intervals
    (ii_cost S w t _ r) (ii_cost S w t _ _)]
  linarith [mul_le_mul_of_nonneg_left (integral_prices ht ht' hc) (Nat.cast_nonneg (α := ℝ) S.card)]

theorem saved_slice (S : Finset ℝ) {w t r b : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hc : 867 / 1000 ≤ w - r) (hb : 0 ≤ b) (hr : w - 1 ≤ r - b) :
    (∫ u in (0 : ℝ)..b, saving S w t (r - u)) ≤ saved S w t r := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  unfold saved
  refine intervalIntegral.integral_mono_interval hr (by linarith) le_rfl ?_ (ii_saving S w t _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact saving_nonneg S ht ht' (by linarith [hx.2] : 867 / 1000 ≤ w - x)

theorem saved_nonneg (S : Finset ℝ) {w t r : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hc : 867 / 1000 ≤ w - r) (hr : w - 1 ≤ r) : 0 ≤ saved S w t r := by
  simpa only [intervalIntegral.integral_same] using
    saved_slice S ht ht' hc le_rfl (by simpa using hr : w - 1 ≤ r - 0)

theorem span_ge_length {x t L : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hx : x ≤ 1) (hL : 0 ≤ L)
    (hh : run t + t * L ≤ x) : L ≤ span t x := by
  have hl : run t ≤ x := by linarith [mul_nonneg ht.le hL]
  have h := (run_slope (run_nonneg _) hl hx).2
  rw [arccos_run ht.le, run_run ht.le ht'] at h
  unfold span
  exact le_of_mul_le_mul_right (by linarith) ht

/-- On a whole strip next to the cut, the same-column arc covers at
least `L` radians. -/
theorem saved_tail (S : Finset ℝ) {w t r b L : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hc : 867 / 1000 ≤ w - r) (hr : w - 1 ≤ r)
    (hw : w ≤ 37 / 20) (hL : 0 ≤ L) (hb : 0 ≤ b) (hh : b = 0 ∨ run t + t * L + b ≤ r) :
    b * overlap S L ≤ saved S w t r := by
  rcases hh with rfl | hh
  · rw [zero_mul]; exact saved_nonneg S ht ht' hc hr
  have hk : w - 1 ≤ r - b := by
    have hn := mul_nonneg (show 0 ≤ t by linarith) hL
    have hu := run_half (by linarith : 0 ≤ t) ht'
    linarith
  refine le_trans ?_ (saved_slice S ht ht' hc hb hk)
  have he := intervalIntegral.integral_mono_on hb (intervalIntegrable_const (c := overlap S L))
    (ii_slice S w t r 0 b) (fun u hu => by
      have ha := span_ge_length (by linarith : 0 < t) (by linarith)
        (by linarith [hu.1] : r - u ≤ 1) hL (by linarith [hu.2])
      exact le_sub_comm.mp (cost_save (S := S) (w := w) ht ht' (by linarith [hu.1]) ha))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using he

/-- Linear bounds for the default and alternate arc lengths, at distance
`u` from the cut. The alternate bound is constant up to `kink`. -/
structure Band where
  width : ℝ
  kink : ℝ
  margin : ℝ
  slope : ℝ
  head : ℝ
  rise : ℝ

namespace Band

def lower (p : Band) (u : ℝ) : ℝ := (p.margin - u) * p.slope

def upper (p : Band) (u : ℝ) : ℝ := p.head + p.rise * max (u - p.kink) 0

def credit (p : Band) (L : ℝ) : ℝ :=
  p.width * (p.margin * p.slope + L - 2 * p.head) -
    p.slope * p.width ^ 2 / 2 - p.rise * (p.width - p.kink) ^ 2

structure Valid (p : Band) : Prop where
  start : 0 ≤ p.kink
  stop : p.kink ≤ p.width
  room : p.width < p.margin
  slope : 0 ≤ p.slope
  rise : 0 ≤ p.rise

structure Fits (p : Band) (w t r : ℝ) : Prop where
  low : 1 / 4 ≤ t
  high : t ≤ 1 / 2
  left : 867 / 1000 ≤ r - p.width
  right : 867 / 1000 ≤ w - r
  below : r < run t
  margin : p.margin ≤ run (3 / 4 - t) - (w - r)
  slope : p.slope * run (w - r) ≤ 1
  head : run t - r + p.kink ≤ p.head * t
  rise : 1 ≤ p.rise * t

theorem lengths {p : Band} {w t r u : ℝ} (hp : p.Valid) (hf : p.Fits w t r)
    (hu : u ∈ Icc (0 : ℝ) p.width) :
    Narrow w t (r - u) ∧ p.lower u ≤ -span (3 / 4 - t) (w - (r - u)) ∧
      -span t (r - u) ≤ p.upper u := by
  have ht := hf.low
  have ht' := hf.high
  have h₁ := hf.left
  have h₂ := hf.right
  have hx : r - u < run t := by linarith [hu.1, hf.below]
  have hc : w - (r - u) < run (3 / 4 - t) := by linarith [hf.margin, hu.2, hp.room]
  have ha : 0 ≤ r - u := by linarith [hu.2]
  have hb : 0 ≤ w - (r - u) := by linarith [hu.1]
  refine ⟨⟨ht, ht', by linarith [hu.2], by linarith [hu.1], hx, hc⟩, ?_, ?_⟩
  · have hs := (run_slope hb hc.le (run_le_one _)).2
    rw [arccos_run (by linarith : 0 ≤ 3 / 4 - t)] at hs
    have hm := run_antitone (by linarith : 0 ≤ w - r) (by linarith [hu.1] : w - r ≤ w - (r - u))
    have hg : p.slope * run (w - (r - u)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hm hp.slope).trans hf.slope
    have hpos := ac_gt_as (by linarith : 0 ≤ 3 / 4 - t) (by linarith) hc
    unfold lower span
    linarith [mul_le_mul_of_nonneg_right
      (show p.margin - u ≤ run (3 / 4 - t) - (w - (r - u)) by linarith [hf.margin]) hp.slope,
      mul_le_mul_of_nonneg_right hs hp.slope,
      mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hpos.le)]
  · have hs := (run_slope ha hx.le (run_le_one _)).1
    rw [arccos_run (by linarith : 0 ≤ t), run_run (by linarith) (by linarith)] at hs
    have hm := run_antitone ha hx.le
    rw [run_run (by linarith) (by linarith)] at hm
    have hg := ac_gt_as (by linarith : 0 ≤ t) (by linarith) hx
    unfold upper span
    apply le_of_mul_le_mul_right _ (by linarith : 0 < t)
    linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hg.le), hf.head,
      mul_le_mul_of_nonneg_right hf.rise (le_max_right (u - p.kink) 0),
      le_max_left (u - p.kink) 0]

theorem pair_at {p : Band} {w t r t' r' L u : ℝ}
    (S : Finset ℝ) (hp : p.Valid) (hf : p.Fits w t r) (hf' : p.Fits w t' r')
    (hg : shiftGap t t' ≤ p.head) (hl : L ≤ shiftGap t t' + p.head)
    (hu : u ∈ Icc (0 : ℝ) p.width) :
    S.card * (p.lower u + L - 2 * p.upper u) - overlap S L ≤
      saving S w t (r - u) + saving S w t' (r' - u) := by
  obtain ⟨hn, hu₁, hv₁⟩ := lengths hp hf hu
  obtain ⟨hn', hu₂, hv₂⟩ := lengths hp hf' hu
  have hq : p.head ≤ p.upper u :=
    le_add_of_nonneg_right (mul_nonneg hp.rise (le_max_right ..))
  exact paired_saving S hn hn' hu₁ hu₂ hv₁ hv₂ (hg.trans hq) (by linarith)

private theorem integral_ramp {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫ u in (0 : ℝ)..b, max (u - a) 0) = (b - a) ^ 2 / 2 := by
  have hi (x y : ℝ) : IntervalIntegrable (fun u => max (u - a) 0) volume x y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b),
    integral_eq_zero_on ha (f := fun u => max (u - a) 0)
      (fun _ hu => max_eq_right (sub_nonpos.mpr hu.2)), zero_add]
  have he : EqOn (fun u => max (u - a) 0) (fun u => u - a) (uIcc a b) := by
    rw [uIcc_of_le hb]
    exact fun _ hu => max_eq_left (sub_nonneg.mpr hu.1)
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_credit {p : Band} (hp : p.Valid) (L : ℝ) :
    (∫ u in (0 : ℝ)..p.width, p.lower u + L - 2 * p.upper u) = p.credit L := by
  unfold lower upper credit
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_ramp hp.start hp.stop]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- Integrated gain for two heights with a common comparison band. -/
theorem pair_saved {p : Band} {w t r t' r' L : ℝ}
    (S : Finset ℝ) (hw : w ≤ 37 / 20) (hp : p.Valid)
    (hf : p.Fits w t r) (hf' : p.Fits w t' r')
    (hg : shiftGap t t' ≤ p.head) (hl : L ≤ shiftGap t t' + p.head) :
    S.card * p.credit L - p.width * overlap S L ≤ saved S w t r + saved S w t' r' := by
  have hb := hp.start.trans hp.stop
  refine le_trans ?_ (add_le_add (saved_slice S hf.low hf.high hf.right hb (by linarith [hf.left]))
    (saved_slice S hf'.low hf'.high hf'.right hb (by linarith [hf'.left])))
  have hi : Continuous (fun u => p.lower u + L - 2 * p.upper u) := by
    unfold lower upper
    fun_prop
  have he := intervalIntegral.integral_mono_on hb
    (((hi.intervalIntegrable _ _).const_mul (S.card : ℝ)).sub
      (intervalIntegrable_const (c := overlap S L)))
    ((ii_slice S w t r 0 _).add (ii_slice S w t' r' 0 _))
    (fun u hu => pair_at S hp hf hf' hg hl hu)
  rw [intervalIntegral.integral_sub ((hi.intervalIntegrable _ _).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_credit hp,
    intervalIntegral.integral_add (ii_slice S w t r _ _) (ii_slice S w t' r' _ _)] at he
  exact he

end Band

end TruthMines.HadwigerNelson
