module

public import TruthMines.Results.VacuumApparentHorizonPenrose.GraphBounds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The regular inverse of the axisymmetric sphere operator

For a forcing h let m be its average on [0,1]. On the positive half-axis the
regular solution of ((1-u²) q)' = h - m with q(0) = 0 is (m - A h u)/(1+u),
where A averages h along the segment from 1 to u. This formula is continuous at
the pole and gives uniform estimates even for u slightly larger than 1.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


namespace Pole

abbrev Segment := ↥(Icc (0 : ℝ) (9 / 8))
abbrev Corr := C(Segment, ℝ)

def liftH (h : Corr) (u : ℝ) : ℝ := h (projIcc 0 (9 / 8) (by norm_num) u)

lemma liftH_cont (h : Corr) : Continuous (liftH h) :=
  h.continuous.comp continuous_projIcc

lemma liftH_apply (h : Corr) (x : Segment) : liftH h x = h x := by
  unfold liftH
  rw [projIcc_of_mem _ x.property]

def avg (h : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, h (1 + (u - 1) * t)
def meanH (h : Corr) : ℝ := ∫ t in (0 : ℝ)..1, liftH h t

lemma avg_cont {h : ℝ → ℝ} (hc : Continuous h) : Continuous (avg h) := by
  unfold avg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun u t : ℝ => h (1 + (u - 1) * t)) _ continuous_const
  unfold Function.uncurry
  fun_prop

lemma avg_mul (h : ℝ → ℝ) (u : ℝ) :
    (u - 1) * avg h u = ∫ t in (1 : ℝ)..u, h t := by
  by_cases hu : u = 1
  · simp [hu]
  unfold avg
  rw [intervalIntegral.integral_comp_add_mul h (sub_ne_zero.mpr hu) 1]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hu), one_mul]

lemma meanH_split (h : Corr) (u : ℝ) :
    meanH h = (∫ t in (0 : ℝ)..u, liftH h t) - (u - 1) * avg (liftH h) u := by
  rw [avg_mul, sub_eq_add_neg, ← intervalIntegral.integral_symm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((liftH_cont h).intervalIntegrable 0 u) ((liftH_cont h).intervalIntegrable u 1)).symm

def north (h : Corr) (u : ℝ) : ℝ := (meanH h - avg (liftH h) u) / (1 + |u|)

lemma north_zero (h : Corr) : north h 0 = 0 := by
  have he := meanH_split h 0
  simp only [intervalIntegral.integral_same, zero_sub, neg_mul, one_mul, neg_neg] at he
  simp [north,he]

def slopeH (h : Corr) (u : ℝ) : ℝ := if 0 ≤ u then north h u else -north h (-u)

lemma slopeH_nonneg_arg (h : Corr) {u : ℝ} (hu : 0 ≤ u) :
    slopeH h u = (meanH h - avg (liftH h) u) / (1 + u) := by
  simp [slopeH,north,hu,abs_of_nonneg hu]

lemma slopeH_odd (h : Corr) (u : ℝ) : slopeH h (-u) = -slopeH h u := by
  rcases lt_trichotomy u 0 with hlt|he|hgt
  · simp [slopeH,not_le.mpr hlt,neg_nonneg.mpr hlt.le]
  · simp [he,slopeH,north_zero]
  · simp [slopeH,hgt.le,not_le.mpr (neg_neg_of_pos hgt)]

lemma slopeH_cont (h : Corr) : Continuous (slopeH h) := by
  have hn : Continuous (north h) :=
    (continuous_const.sub (avg_cont (liftH_cont h))).div
      (continuous_const.add continuous_abs) (fun x => by positivity)
  unfold slopeH
  exact continuous_if_le continuous_const continuous_id hn.continuousOn
    (hn.comp continuous_neg).neg.continuousOn (by intro u hu; change 0 = u at hu; simp [← hu,north_zero])

lemma int_diff_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {C : ℝ} (h : ∀ t : ℝ, |f t - g t| ≤ C) (a b : ℝ) :
    |(∫ t in a..b, f t) - (∫ t in a..b, g t)| ≤ C * |b - a| := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hg.intervalIntegrable a b),
    ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
    rw [Real.norm_eq_abs]; exact h t

lemma liftH_diff (h k : Corr) (u : ℝ) : |liftH h u - liftH k u| ≤ dist h k := by
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := h) (g := k) (projIcc 0 (9 / 8) (by norm_num) u)

lemma meanH_diff (h k : Corr) : |meanH h - meanH k| ≤ dist h k := by
  simpa [meanH] using int_diff_bound (liftH_cont h) (liftH_cont k) (liftH_diff h k) 0 1

lemma avg_diff (h k : Corr) (u : ℝ) :
    |avg (liftH h) u - avg (liftH k) u| ≤ dist h k := by
  have hc (j : Corr) : Continuous (fun t => liftH j (1 + (u - 1) * t)) :=
    (liftH_cont j).comp (by fun_prop : Continuous (fun t => 1 + (u - 1) * t))
  simpa [avg] using int_diff_bound (hc h) (hc k)
    (fun t => liftH_diff h k (1 + (u - 1) * t)) 0 1

lemma slopeH_diff_pos (h k : Corr) {u : ℝ} (hu : 0 ≤ u) :
    |slopeH h u - slopeH k u| ≤ dist h k := by
  rw [slopeH_nonneg_arg h hu,slopeH_nonneg_arg k hu,← sub_div,abs_div,
    abs_of_pos (show 0 < 1 + u by linarith),div_le_iff₀ (by linarith : 0 < 1 + u)]
  have hA := avg_diff h k u
  have hD : 0 ≤ dist h k := dist_nonneg
  rcases le_total u 1 with hl|hr
  · have hb := int_diff_bound (liftH_cont h) (liftH_cont k) (liftH_diff h k) 0 u
    rw [sub_zero,abs_of_nonneg hu] at hb
    rw [meanH_split h u, meanH_split k u]
    have e : ∀ a b c d : ℝ, a - (u - 1) * c - c - (b - (u - 1) * d - d) =
        (a - b) - u * (c - d) := by intros; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hu]
    nlinarith [mul_le_mul_of_nonneg_left hA hu]
  · rw [show ∀ a b c d : ℝ, a - c - (b - d) = (a - b) - (c - d) by intros; ring]
    exact (abs_sub _ _).trans (by nlinarith [meanH_diff h k])

lemma slopeH_diff (h k : Corr) (u : ℝ) : |slopeH h u - slopeH k u| ≤ dist h k := by
  rcases le_total 0 u with hp|hn
  · exact slopeH_diff_pos h k hp
  · have h1 := slopeH_diff_pos h k (neg_nonneg.mpr hn)
    rwa [slopeH_odd, slopeH_odd, neg_sub_neg, abs_sub_comm] at h1

def shiftH (h : Corr) (u : ℝ) : ℝ := ∫ t in (9 / 16 : ℝ)..u, slopeH h t

lemma shiftH_deriv (h : Corr) (u : ℝ) : HasDerivAt (shiftH h) (slopeH h u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((slopeH_cont h).intervalIntegrable _ _) ((slopeH_cont h).stronglyMeasurableAtFilter _ _)
      (slopeH_cont h).continuousAt

lemma shiftH_diff (h k : Corr) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (9 / 8)) :
    |shiftH h u - shiftH k u| ≤ 9 / 16 * dist h k := by
  have hb : |u - 9 / 16| ≤ 9 / 16 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  refine (int_diff_bound (slopeH_cont h) (slopeH_cont k) (slopeH_diff h k) (9 / 16) u).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hb dist_nonneg

lemma shiftH_even (h : Corr) (u : ℝ) : shiftH h (-u) = shiftH h u := by
  have h0 (z : ℝ) : shiftH h z =
      (∫ t in (9 / 16 : ℝ)..0, slopeH h t) + ∫ t in (0 : ℝ)..z, slopeH h t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((slopeH_cont h).intervalIntegrable _ _) ((slopeH_cont h).intervalIntegrable _ _)).symm
  rw [h0,h0]
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := u) (slopeH h)
  simp only [slopeH_odd,neg_zero,intervalIntegral.integral_neg] at he
  rw [intervalIntegral.integral_symm (a := -u) (b := (0 : ℝ)), ← he, neg_neg]

end Pole

end TruthMines.VacuumApparentHorizonPenrose
