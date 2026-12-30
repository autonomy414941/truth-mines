module

public import TruthMines.Results.BetaExpansions.Local
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights
import TruthMines.Core.NumberTheory.ABC.HeightBounds

/-!
# Logarithmic height of remainders

There are finitely many relevant places. The choice of approximation
at a place has disappeared from the bound except for a constant.
-/

public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.BetaExpansions

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Sampling]
  {α Z : K} {f : ℤ → K} {d : ℕ → ℤ} {B : ℕ}

theorem HasPrefixes.height_bound (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : HasPrefixes α f d 0)
    (hz : series α f d = algebraMap K ℂ Z) (L : ℕ) :
    ∃ C D : ℝ, ∀ᶠ n in along, ∀ i ≤ L*n,
      height (remainder α f d Z i) ≤ C + D * log n := by
  obtain ⟨S,hS⟩ := outside ha hd f Z
  choose c hc h using fun v : S => HasPrefixes.local_bound ha hα hd hw hz v.val L
  refine ⟨∑ v : S, v.val.weight * log (c v),S.mass,?_⟩
  filter_upwards [eventually_all.mpr h,(eventually_gt_atTop 0).filter_mono along_le]
    with n hn hn' i hi
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have he (v : Place K) (hv : v ∉ S) : log (max (v.abv (remainder α f d Z i)) 1) = 0 := by
    rw [max_eq_right (hS v hv _), log_one]
  have hm := ABC.hasMean_height_div (remainder α f d Z i) 1
  simp only [map_one, div_one] at hm
  rw [← hm.eq, S.mean_eq_sum he, Marks.mass, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add, ← log_mul (zero_lt_one.trans_le (hc v)).ne' (zero_lt_one.trans_le hn₁).ne']
  refine mul_le_mul_of_nonneg_left (v.val.log_max_le
    (log_nonneg (one_le_mul_of_one_le_of_one_le (hc v) hn₁)) ?_) v.val.weight_pos.le
  exact (hn v i hi).trans (le_exp_log _)

theorem height_bound (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : ∀ᶠ n in along, Core.Combinatorics.Words.words d (4*n) ≤ B*n)
    (hz : series α f d = algebraMap K ℂ Z) (L : ℕ) :
    ∃ C D : ℝ, ∀ᶠ n in along, ∀ i ≤ L*n,
      height (remainder α f d Z i) ≤ C + D * log n :=
  HasPrefixes.height_bound ha hα hd (prefixes_of_words ha hα f hd hw) hz L

theorem sublinear (C D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in along, C + D * log n < n * a := by
  have hl : Tendsto (fun n : ℕ => log n / n) along (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_one, Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.scale_tendsto
  have ht := ((tendsto_const_nhds (x := C)).div_atTop TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.scale_tendsto).add
    (hl.const_mul D)
  rw [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually_lt_const ha,(eventually_gt_atTop 0).filter_mono along_le]
    with n hn hn'
  rw [mul_comm (n : ℝ), ← div_lt_iff₀ (by positivity : 0 < (n : ℝ)), add_div, mul_div_assoc]
  exact hn

end TruthMines.BetaExpansions
