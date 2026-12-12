import TruthMines.HadwigerNelson.WaveArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the circular thresholds

The integral of a signed arc width from its zero to the chosen cut is
nonnegative in both orientations. We bound it by a quadratic in the
horizontal deviation from the circle. The coefficient uses just two
square roots and admits integer certificates.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson

theorem run_run {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : run (run t) = t := by
  unfold run
  rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t ^ 2), sub_sub_cancel, Real.sqrt_sq ht]

theorem run_pos {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : 0 < run t :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem run_half {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) : 866 / 1000 ≤ run t := by
  have he := run_sq (show t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  nlinarith [run_nonneg t]

private theorem cos_slope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    (b - a) * (sin b + sin a) ≤ 2 * (cos a - cos b) ∧
    cos a - cos b ≤ (b - a) * sin b := by
  have hd : 0 ≤ (b - a) / 2 := by linarith
  have hd' : (b - a) / 2 < π / 2 := by linarith [pi_pos]
  have hl := le_tan hd hd'
  rw [tan_eq_sin_div_cos, le_div_iff₀
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd'⟩)] at hl
  have hm : 0 ≤ sin ((b + a) / 2) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [pi_pos])
  have hs : sin ((b + a) / 2) ≤ sin b := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos]) hb (by linarith)
  have he := cos_sub_cos b a
  constructor
  · rw [sin_add_sin]
    linarith [mul_le_mul_of_nonneg_left hl hm]
  · linarith [mul_le_mul_of_nonneg_left (sin_le hd) hm, mul_le_mul_of_nonneg_right hs hd]

theorem run_slope {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (arccos x - arccos y) * (run x + run y) ≤ 2 * (y - x) ∧
    y - x ≤ (arccos x - arccos y) * run x := by
  have h := cos_slope (arccos_nonneg y) (arccos_le_arccos hxy) (arccos_le_pi_div_two.mpr hx)
  rw [cos_arccos (by linarith : -1 ≤ y) hy, cos_arccos (by linarith : -1 ≤ x) (hxy.trans hy),
    sin_arccos, sin_arccos] at h
  exact h

theorem asin_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (arcsin y - arcsin x) * run y ≤ y - x ∧
    y - x ≤ (arcsin y - arcsin x) * run x := by
  obtain ⟨h, h'⟩ := run_slope hx hxy hy
  rw [arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin,
    sub_sub_sub_cancel_left] at h h'
  refine ⟨?_, h'⟩
  linarith [mul_le_mul_of_nonneg_left (run_antitone hx hxy)
    (sub_nonneg.mpr (arcsin_le_arcsin hxy))]

theorem span_abs {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |span t x| * (t + run x) ≤ 2 * |x - run t| := by
  unfold span
  rcases le_total (run t) x with h | h
  · have hs := arccos_le_arccos h
    have hi := (run_slope (run_nonneg _) h hx').1
    rw [arccos_run ht] at hs hi
    rw [run_run ht ht'] at hi
    rwa [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr h)]
  · have hs := arccos_le_arccos h
    have hi := (run_slope hx h (run_le_one _)).1
    rw [arccos_run ht] at hs hi
    rw [run_run ht ht', add_comm (run x)] at hi
    rwa [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]

/-- Linear interpolation on the unit interval. -/
def mix (x y u : ℝ) : ℝ := x + (y - x) * u

theorem mix_eq (x y u : ℝ) : mix x y u = (1 - u) * x + u * y := by unfold mix; ring

theorem mix_mono {a b c d u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix a b u ≤ mix c d u := by
  rw [mix_eq, mix_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hb hu.1)

theorem mix_self (a u : ℝ) : mix a a u = a := by simp [mix]

theorem mix_mem {a b c d u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) : mix a b u ∈ Icc c d := by
  exact ⟨(mix_self c u).symm.trans_le (mix_mono hu ha.1 hb.1),
    (mix_mono hu ha.2 hb.2).trans_eq (mix_self d u)⟩

theorem mix_sq (a b u : ℝ) :
    mix (a ^ 2) (b ^ 2) u - mix a b u ^ 2 = u * (1 - u) * (a - b) ^ 2 := by
  unfold mix
  ring

theorem circle_chord {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (u : ℝ) : 1 - mix a b u ^ 2 - mix (run a) (run b) u ^ 2 =
      u * (1 - u) * ((a - b) ^ 2 + (run a - run b) ^ 2) := by
  have h := mix_sq (run a) (run b) u
  rw [run_sq ha, run_sq hb] at h
  unfold mix at *
  linarith

theorem mix_run_le {a b u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    mix (run a) (run b) u ≤ run (mix a b u) := by
  have he := circle_chord ha hb u
  have hn := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
    (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (run a - run b)))
  nlinarith [run_sq (mix_mem hu ha hb), run_nonneg (mix a b u)]

@[fun_prop] theorem continuous_mix {X : Type*} [TopologicalSpace X] {a b u : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) :
    Continuous (fun x => mix (a x) (b x) (u x)) := by unfold mix; fun_prop

theorem integral_mix (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, mix a b u) = (a + b) / 2 := by
  unfold mix
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_mix_mul (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = (b - a) * ∫ u in (0 : ℝ)..1, f (mix a b u) := by
  unfold mix
  simp_rw [add_comm a ((b - a) * _)]
  rw [intervalIntegral.mul_integral_comp_mul_add]
  simp

private theorem integral_u_mix (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, u * mix a b u) = (a + 2 * b) / 6 := by
  have he (u : ℝ) : u * mix a b u = u * a + u ^ 2 * (b - a) := by unfold mix; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_id, integral_pow]
  norm_num
  ring

private theorem recip_mix {t s u : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    2 ≤ mix (1 / t) (2 / (t + s)) u * (t + mix t s u) := by
  have h : 0 < t + s := by linarith
  have he : mix (1 / t) (2 / (t + s)) u * (t + mix t s u) - 2 =
      u * (1 - u) * (t - s) ^ 2 / (t * (t + s)) := by
    unfold mix
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ div_nonneg
    (mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sq_nonneg _)) (by positivity))

private theorem span_mix {t r u : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (r - run t) * span t (mix (run t) r u) ≤
      (r - run t) ^ 2 * (u * mix (1 / t) (2 / (t + run r)) u) := by
  let x := mix (run t) r u
  let k := mix (1 / t) (2 / (t + run r)) u
  have hx : x ∈ Icc (0 : ℝ) 1 := mix_mem hu ⟨run_nonneg t, run_le_one t⟩ ⟨hr, hr'⟩
  have hk : 0 ≤ k := by
    rw [show (0 : ℝ) = mix 0 0 u from (mix_self ..).symm]
    exact mix_mono hu (by positivity) (by have := run_nonneg r; positivity)
  have hc : mix t (run r) u ≤ run x := by
    have := mix_run_le hu (show run t ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [run_nonneg t], run_le_one _⟩) (show r ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, hr'⟩)
    rwa [run_run ht.le ht'] at this
  have hq : 2 ≤ k * (t + run x) :=
    (recip_mix ht (run_nonneg r) hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hc _) hk)
  have ht₀ : 0 < t + run x := by linarith [run_nonneg x]
  have hs : |span t x| ≤ |x - run t| * k := by
    apply le_of_mul_le_mul_right _ ht₀
    rw [mul_assoc |x - run t|, mul_comm |x - run t|]
    exact (span_abs ht.le ht' hx.1 hx.2).trans (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
  have he : |x - run t| = |r - run t| * u := by
    unfold x mix
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
  rw [he] at hs
  calc
    _ ≤ |r - run t| * |span t x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |r - run t| * (|r - run t| * u * k) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = _ := by
      change _ = _ * (u * k)
      rw [← mul_assoc, ← mul_assoc, ← sq, sq_abs]
      ring

/-- Cost of the two opposite arcs governed by one circle. -/
def cap (t r : ℝ) : ℝ := ∫ x in run t..r, span t x

/-- A rational upper bound when its arguments are replaced by positive lower bounds. -/
def coeff (t s : ℝ) : ℝ := (1 / t + 4 / (t + s)) / 6

theorem cap_le {t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    cap t r ≤ (r - run t) ^ 2 * coeff t (run r) := by
  unfold cap
  rw [integral_mix_mul, ← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, (r - run t) ^ 2 * (u * mix (1 / t) (2 / (t + run r)) u) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by unfold span; fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact fun _ hu => span_mix ht ht' hr hr' hu
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_u_mix]
      unfold coeff
      ring

theorem span_mono (t : ℝ) : Monotone (span t) :=
  fun _ _ h => sub_le_sub_left (arccos_le_arccos h) _

theorem span_run {t : ℝ} (ht : 0 ≤ t) : span t (run t) = 0 := by
  rw [span, arccos_run ht, sub_self]

@[fun_prop] theorem continuous_span (t : ℝ) : Continuous (span t) := by
  unfold span
  fun_prop

theorem integral_eq_zero_on {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  have he : EqOn f (fun _ => (0 : ℝ)) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact fun x hx => h x hx
  rw [intervalIntegral.integral_congr he]
  simp

private theorem integral_of_sign {f : ℝ → ℝ} (hf : Continuous f) {l d r b : ℝ}
    (hl : l ≤ d) (hb : d ≤ b) (hm : Monotone f) (hz : f d = 0) :
    (∫ x in l..r, max (f x) 0) + (∫ x in r..b, max (-f x) 0) = ∫ x in d..r, f x := by
  have h₁ : (∫ x in l..d, max (f x) 0) = 0 :=
    integral_eq_zero_on hl (fun _ hx => max_eq_right ((hm hx.2).trans_eq hz))
  have h₂ : (∫ x in d..b, max (-f x) 0) = 0 :=
    integral_eq_zero_on hb (fun _ hx => max_eq_right (neg_nonpos.mpr (hz.symm.trans_le (hm hx.1))))
  have hp (a c : ℝ) : IntervalIntegrable (fun x => max (f x) 0) volume a c :=
    (hf.max continuous_const).intervalIntegrable a c
  have hn (a c : ℝ) : IntervalIntegrable (fun x => max (-f x) 0) volume a c :=
    (hf.neg.max continuous_const).intervalIntegrable a c
  rw [← intervalIntegral.integral_add_adjacent_intervals (hp l d) (hp d r),
    ← intervalIntegral.integral_add_adjacent_intervals (hn r d) (hn d b), h₁, h₂, zero_add, add_zero,
    intervalIntegral.integral_symm d r, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
      (hp d r) (hn d r)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

/-- The extra same-column arc occurs only on the outward side of the circle. -/
def shoulder (t r : ℝ) : ℝ := if run t ≤ r then cap t r else 0

theorem integral_shoulder {l t r : ℝ} (ht : 0 ≤ t) (hl : l ≤ run t) (hr : l ≤ r) :
    (∫ x in l..r, max (span t x) 0) = shoulder t r := by
  unfold shoulder
  split
  next h =>
    rw [← show (∫ x in l..r, max (span t x) 0) +
        (∫ x in r..r, max (-span t x) 0) = cap t r from
      integral_of_sign (continuous_span t) hl h (span_mono t) (span_run ht)]
    simp
  next h =>
    apply integral_eq_zero_on hr
    exact fun _ hx => max_eq_right ((span_mono _ (hx.2.trans (le_of_not_ge h))).trans_eq (span_run ht))

theorem shoulder_le {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r)
    (hr' : r ≤ 98 / 100) :
    shoulder t r ≤ (max (r - run t) 0) ^ 2 * coeff (max t (1 / 8)) (run r) := by
  unfold shoulder
  split
  next h =>
    have hp : 1 / 8 ≤ t := by
      have hh := run_sq (show t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, ht'⟩)
      nlinarith [run_nonneg t]
    rw [max_eq_left hp, max_eq_left (sub_nonneg.mpr h)]
    exact cap_le (by linarith) ht' hr (by linarith)
  next h =>
    rw [max_eq_right (by linarith : r - run t ≤ 0)]
    simp

/-- Admissible cuts kept away from the ends of the central strip. -/
structure Cut (w r : ℝ) : Prop where
  width : w ≤ 37 / 20
  left : 867 / 1000 ≤ r
  right : 867 / 1000 ≤ w - r
  left' : r ≤ 98 / 100
  right' : w - r ≤ 95 / 100

theorem Cut.in_strip {w r : ℝ} (h : Cut w r) : w - 1 ≤ r ∧ r ≤ 1 := by
  constructor <;> linarith [h.left', h.right']

def estimate (t r : ℝ) : ℝ := (r - run t) ^ 2 * coeff t (run r)

def extra (t r : ℝ) : ℝ := (max (r - run t) 0) ^ 2 * coeff (max t (1 / 8)) (run r)

def baseline (w t r : ℝ) : ℝ :=
  estimate t r + estimate (3 / 4 - t) (w - r) + extra (1 / 2 - t) r

theorem integral_prices {w t r : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 3 / 8) (hc : Cut w r) :
    (∫ x in w - 1..r, price w t x) +
    (∫ x in w - 1..w - r, price w (3 / 4 - t) x) ≤ baseline w t r := by
  have hw := hc.width
  have hz : 0 < 3 / 4 - t := by linarith
  have h₁ : w - 1 ≤ run t := by linarith [run_half (by linarith : 0 ≤ t) (by linarith)]
  have h₂ : w - 1 ≤ run (3 / 4 - t) := by linarith [run_half hz.le (by linarith)]
  have h₃ : w - 1 ≤ run (1 / 2 - t) := by
    linarith [run_half (by linarith : 0 ≤ 1 / 2 - t) (by linarith)]
  have h₄ : w - 1 ≤ run (1 / 2 - (3 / 4 - t)) := by
    linarith [run_half (by linarith : 0 ≤ 1 / 2 - (3 / 4 - t)) (by linarith)]
  have h₅ : w - r < run (1 / 2 - (3 / 4 - t)) := by
    have hh := run_sq (show 1 / 2 - (3 / 4 - t) ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    nlinarith [hc.right', run_nonneg (1 / 2 - (3 / 4 - t))]
  have ha := integral_of_sign (continuous_span t) h₁ (run_le_one _) (span_mono t)
    (span_run (by linarith : 0 ≤ t)) (r := r)
  have hb := integral_of_sign (continuous_span (3 / 4 - t)) h₂ (run_le_one _)
    (span_mono _) (span_run hz.le) (r := w - r)
  have hx := cap_le (by linarith : 0 < t) (by linarith) (by linarith [hc.left] : 0 ≤ r)
    (by linarith [hc.left'])
  have hy := cap_le hz (by linarith) (by linarith [hc.right] : 0 ≤ w - r)
    (by linarith [hc.right'])
  have hs := shoulder_le (by linarith : 0 ≤ 1 / 2 - t) (by linarith)
    (by linarith [hc.left] : 0 ≤ r) hc.left'
  unfold cap at hx hy
  unfold price baseline estimate extra
  rw [sub_sub_cancel,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_shoulder (by linarith) h₃ hc.in_strip.1,
    integral_shoulder (by linarith) h₄ (by linarith [hc.in_strip.2]),
    show shoulder (1 / 2 - (3 / 4 - t)) (w - r) = 0 from ite_eq_right (not_le.mpr h₅),
    intervalIntegral.integral_comp_sub_left (fun x => max (-span (3 / 4 - t) x) 0),
    intervalIntegral.integral_comp_sub_left (fun x => max (-span t x) 0), sub_sub_cancel,
    sub_sub_cancel]
  linarith

end TruthMines.HadwigerNelson
