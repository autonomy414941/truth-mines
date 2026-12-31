/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometrically separated scales and two-sided ratio sums

The finite sum of a symmetric relative-scale kernel is uniformly bounded
for every positive sequence whose successive terms contract by a factor
at least 1+a. The fixed smoothing scale 256⁻ⁱ and its positive powers
are the existing transport specialization.
-/

@[expose] public noncomputable section

open Set Filter Topology Real Finset

namespace TruthMines.Core.Analysis.GeometricBand

/-- The fixed smoothing scale used by the transport partitions. -/
def scale (i : ℕ) : ℝ := (1/256)^i

lemma scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity

lemma scale_step (i : ℕ) : 256 * scale (i+1) = scale i := by
  rw [scale, scale, pow_succ]
  ring

lemma scale_anti : Antitone scale := by
  exact antitone_nat_of_succ_le fun i => by linarith [scale_step i, scale_pos (i+1)]

lemma scale_unit (i : ℕ) : scale i ≤ 1 := by
  simpa only [scale, pow_zero] using scale_anti (Nat.zero_le i)

lemma scale_limit : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma scale_decay {a : ℝ} (ha : 0 < a) (i : ℕ) :
    (1+a) * (scale (i+1))^a ≤ (scale i)^a := by
  have hi := scale_pos (i+1)
  have he : 1 ≤ log 256 := by
    rw [show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  rw [← scale_step i,Real.mul_rpow (by norm_num) hi.le, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 256)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (by linarith [mul_le_mul_of_nonneg_right he ha.le] :
    1+a ≤ log 256 * a + 1).trans (Real.add_one_le_exp _)

/-- The symmetric ratio kernel of two positive scales. -/
def band (t x : ℝ) := min (t/x) (x/t)

/-- Uniform sum bound for scales separated by a factor of at least 1+a. -/
def total (a : ℝ) := 2 * (1+a) / a

variable {a t x L : ℝ}

lemma band_nn (ht : 0 ≤ t) (hx : 0 < x) : 0 ≤ band t x :=
  le_min (by positivity) (by positivity)

lemma band_unit (hx : 0 < x) : band t x ≤ 1 := by
  rcases le_total t x with h|h
  · exact (min_le_left ..).trans ((div_le_one hx).mpr h)
  exact (min_le_right ..).trans ((div_le_one (hx.trans_le h)).mpr h)

lemma low (hx : 0 < x) (h : x ≤ t) : t * band t x = x := by
  have ht := hx.trans_le h
  have he := ((div_le_one ht).mpr h).trans ((one_le_div hx).mpr h)
  rw [band,min_eq_right he,mul_div_cancel₀ _ ht.ne']

lemma high (ht : 0 < t) (h : t ≤ x) : band t x = t/x :=
  min_eq_left (((div_le_one (ht.trans_le h)).mpr h).trans ((one_le_div ht).mpr h))

lemma total_pos (ha : 0 < a) : 0 < total a := by unfold total; positivity

private def level (t r : ℝ) := min (r/t) 1 - min (t/r) 1

private lemma level_change {r s t a : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < a) (h : (1+a)*s ≤ r) :
    a/(1+a) * min (t/r) (r/t) ≤ level t r - level t s := by
  have hr : 0 < r := (by positivity : 0 < (1+a)*s).trans_le h
  have he : (1+a)*(s/t) ≤ r/t := by rw [← mul_div_assoc]; gcongr
  have he' : (1+a)*(t/r) ≤ t/s := by
    rw [← mul_div_assoc,div_le_div_iff₀ hr hs]
    linarith [mul_le_mul_of_nonneg_left h ht.le]
  rcases le_total r t with hrt|htr
  · have hst : s ≤ t := (le_mul_of_one_le_left hs.le (by linarith : 1 ≤ 1+a)).trans
      (h.trans hrt)
    refine (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity : 0 ≤ a/(1+a))).trans ?_
    simp only [level, min_eq_left ((div_le_one ht).mpr hrt),
      min_eq_left ((div_le_one ht).mpr hst), min_eq_right ((one_le_div hr).mpr hrt),
      min_eq_right ((one_le_div hs).mpr hst)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  rcases le_total t s with hts|hst
  · refine (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity : 0 ≤ a/(1+a))).trans ?_
    simp only [level, min_eq_right ((one_le_div ht).mpr htr),
      min_eq_right ((one_le_div ht).mpr hts), min_eq_left ((div_le_one hr).mpr htr),
      min_eq_left ((div_le_one hs).mpr hts)]
    have he : a/(1+a) ≤ a := div_le_self ha.le (by linarith)
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ t/r)).trans ?_
    linarith
  simp only [level, min_eq_right ((one_le_div ht).mpr htr),
    min_eq_left ((div_le_one ht).mpr hst), min_eq_left ((div_le_one hr).mpr htr),
    min_eq_right ((one_le_div hs).mpr hst)]
  have u : t/r ≤ 1 := (div_le_one hr).mpr htr
  have v : s/t ≤ 1 := (div_le_one ht).mpr hst
  have e : (t/r)*(s/t) ≤ 1/(1+a) := by
    field_simp
    linarith
  have q : a/(1+a) + 1/(1+a) = 1 := by rw [← add_div,add_comm a,div_self (by positivity)]
  refine (mul_le_of_le_one_right (by positivity : 0 ≤ a/(1+a)) ((min_le_left ..).trans u)).trans ?_
  linarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

/-- A telescoping upper bound for every positive geometrically separated sequence.
The summand and bound are the unfolded `band` and `total` respectively. -/
lemma geometric_total {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (h : ∀ i, (1+a)*u (i+1) ≤ u i) (N : ℕ) :
    (∑ i ∈ range (N+1), min (t/u i) (u i/t)) ≤ 2 * (1+a) / a := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a/(1+a))
  rw [Finset.mul_sum]
  refine (sum_le_sum (s := range (N+1)) (fun i _ =>
    level_change (hu (i+1)) ht ha (h i))).trans ?_
  rw [Finset.sum_range_sub' (fun i => level t (u i))]
  have hi := hu 0
  have hk := hu (N+1)
  have he : level t (u 0) ≤ 1 :=
    (sub_le_self _ (by positivity)).trans (min_le_right ..)
  have hl : -1 ≤ level t (u (N+1)) := by
    unfold level
    linarith [min_le_right (t / u (N+1)) 1,
      le_min (by positivity : 0 ≤ u (N+1) /t) (zero_le_one' ℝ)]
  rw [show a/(1+a)*(2*(1+a)/a) = 2 by field_simp]
  linarith

/-- The shifted, rescaled physical smoothing radius. -/
def size (L : ℝ) (i : ℕ) := L * scale (i+1)

lemma size_pos (hL : 0 < L) (i : ℕ) : 0 < size L i := mul_pos hL (scale_pos _)

lemma size_le (hL : 0 < L) (i : ℕ) : size L i ≤ L :=
  mul_le_of_le_one_right hL.le (scale_unit _)

lemma band_sum (ha : 0 < a) (ht : 0 ≤ t) (hL : 0 < L) (N : ℕ) :
    (∑ i ∈ range (N+1), band t (size L i ^ a)) ≤ total a := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa [band] using (total_pos ha).le
  apply geometric_total ht ha
    (fun i => size L i ^ a) (fun i => Real.rpow_pos_of_pos (size_pos hL _) _)
  intro i
  simp only [size,Real.mul_rpow hL.le (scale_pos _).le]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scale_decay ha (i+1)) (by positivity)

end TruthMines.Core.Analysis.GeometricBand
