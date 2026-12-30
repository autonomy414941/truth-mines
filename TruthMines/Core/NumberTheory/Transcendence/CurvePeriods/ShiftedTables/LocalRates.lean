module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Coefficients
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Restrictions
public import TruthMines.Core.NumberTheory.Arith.Place.PowerLimit

/-! # Local precision and sampled exponential growth rates

Along the sampling ultrafilter, linear logarithmic height implies finite
limiting logarithmic growth. The strict rate filtration includes zero germs;
local exponential bounds use the actual normalized absolute value.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights
open TruthMines.Core.NumberTheory Arith Filter Real Topology
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

section LocalPrecision

variable {K : Type} [Field K] [NumberField K] [Sampling]

def Tiny (v : Place K) (W : ℝ) (x : ℕ → K) : Prop :=
  ∀ᶠ n in along, v.abv (x n) ≤ exp (-(W * n))

variable {v : Place K} {W : ℝ} {x y : ℕ → K}

theorem Tiny.congr (h : Tiny v W x) (e : x =ᶠ[along] y) : Tiny v W y := by
  filter_upwards [h,e] with n hn he
  rwa [← he]

theorem Tiny.upper (h : Tiny v W x) :
    ∀ᶠ n in along, x n ≠ 0 → localSize v (x n) ≤ -(v.weight * W * n) := by
  filter_upwards [h] with n hn he
  rw [localSize, mul_assoc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos he)).mpr hn) v.weight_pos.le

theorem large_of_not_tiny (h : ¬ Tiny v W x) :
    ∀ᶠ n in along, x n ≠ 0 ∧ -(v.weight * W * n) ≤ localSize v (x n) := by
  filter_upwards [Ultrafilter.eventually_not.mpr h] with n h'
  have hpos := (exp_pos _).trans (lt_of_not_ge h')
  refine ⟨fun hz => (by rw [hz, map_zero] at hpos; exact lt_irrefl _ hpos), ?_⟩
  rw [localSize, mul_assoc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left ((lt_log_iff_exp_lt hpos).mpr (lt_of_not_ge h')).le
    v.weight_pos.le

theorem moderate_bound (v : Place K) (hx : Moderate x) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in along, v.abv (x n) ≤ exp (B * n) := by
  obtain ⟨C,hC,h⟩ := moderate_iff.mp hx
  refine ⟨C / v.weight, div_pos hC v.weight_pos,?_⟩
  filter_upwards [h] with n hn
  by_cases he : x n = 0
  · rw [he,map_zero]; exact (exp_pos _).le
  rw [div_mul_eq_mul_div]
  exact (localSize_le_iff v he).mp ((TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights.localSize_height ..).2.trans hn)

theorem Tiny.mul {B : ℝ} (h : Tiny v (W + B) x)
    (hy : ∀ᶠ n in along, v.abv (y n) ≤ exp (B * n)) : Tiny v W (x * y) := by
  filter_upwards [h,hy] with n hn hm
  rw [Pi.mul_apply, map_mul]
  refine (mul_le_mul hn hm (v.abv.nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, add_mul, neg_add, neg_add_cancel_right]

end LocalPrecision

variable {K : Type} [Field K] [NumberField K] [Sampling]
  {x y : ℕ → K} {v w : Place K} {r : ℝ}

def rate (v : Place K) (x : ℕ → K) :=
  limUnder along (fun n => log (v.abv (x n)) / n)

theorem rate_limit (v : Place K) (hx : Moderate x) :
    Tendsto (fun n => log (v.abv (x n)) / n) along (𝓝 (rate v x)) := by
  obtain ⟨B,hB,h⟩ := moderate_iff.mp hx
  let f (n : ℕ) := log (v.abv (x n)) / n
  let C := B / v.weight
  have hh : ∀ᶠ n in along, f n ∈ Set.Icc (-C) C := by
    filter_upwards [h,scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn hn'
    obtain ⟨h₁,h₂⟩ := TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights.localSize_height v (x n)
    rw [Set.mem_Icc, ← abs_le, show f n = _ / (n : ℝ) from rfl, abs_div, abs_of_pos hn',
      div_le_iff₀ hn', show C = _ from rfl, div_mul_eq_mul_div, le_div_iff₀' v.weight_pos,
      ← abs_of_pos v.weight_pos, ← abs_mul, abs_le]
    exact ⟨(neg_le_neg hn).trans h₁, h₂.trans hn⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds (TruthMines.Core.Combinatorics.Words.Sampling.filter.map f)
    (s := Set.Icc (-C) C) (by rw [Ultrafilter.coe_map,le_principal_iff]; exact hh)
  have ht : Tendsto f along (𝓝 a) := by
    rw [Ultrafilter.coe_map] at ha
    exact ha
  unfold rate
  rw [ht.limUnder_eq]
  exact ht

theorem rate_eq (v : Place K) (h : atScale x = atScale y) : rate v x = rate v y := by
  unfold rate
  unfold limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [atScale_eq.mp h] with n hn
  rw [hn]

theorem rate_const (v : Place K) (a : K) : rate v (fun _ => a) = 0 :=
  (scale_tendsto.const_div_atTop _).limUnder_eq

theorem rate_mul (v : Place K) (hx : Moderate x) (hy : Moderate y)
    (h : atScale (x * y) ≠ 0) : rate v (x * y) = rate v x + rate v y := by
  apply Tendsto.limUnder_eq
  refine ((rate_limit v hx).add (rate_limit v hy)).congr' ?_
  filter_upwards [ne_along h] with n hn
  rw [Pi.mul_apply] at hn ⊢
  rw [map_mul, log_mul (v.abv.pos (left_ne_zero_of_mul hn)).ne'
    (v.abv.pos (right_ne_zero_of_mul hn)).ne', add_div]

theorem shift_ne (hx : x ∈ shifts K) : atScale x ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := (atScale_eq.mp (h.trans (map_zero _).symm)).exists
  exact hx.2.1 _ hn

theorem shift_rate_mul (v : Place K) (hx : x ∈ shifts K) (hy : y ∈ shifts K) :
    rate v (x * y) = rate v x + rate v y :=
  rate_mul v hx.1 hy.1 (shift_ne ((shifts K).mul_mem hx hy))

set_option maxHeartbeats 500000 in
/-- Moderate sequences of rate strictly below a cut, including zero germs. -/
def slower (v : Place K) (r : ℝ) : Submodule K (ℕ → K) where
  carrier := {x | Moderate x ∧ (atScale x ≠ 0 → rate v x < r)}
  zero_mem' := ⟨Moderate.const 0, fun h => (h (map_zero _)).elim⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
    refine ⟨hx.add hy,fun hz => ?_⟩
    by_cases h₁ : atScale x = 0
    · have he : atScale (x+y) = atScale y := by rw [map_add,h₁,zero_add]
      rw [rate_eq v he]
      exact h' (he ▸ hz)
    by_cases h₂ : atScale y = 0
    · have he : atScale (x+y) = atScale x := by rw [map_add,h₂,add_zero]
      rw [rate_eq v he]
      exact h (he ▸ hz)
    exact (Place.log_limit_add_le scale_tendsto (ne_along h₁) (ne_along h₂) (ne_along hz)
      (rate_limit v hx) (rate_limit v hy) (rate_limit v (hx.add hy))).trans_lt
        (max_lt (h h₁) (h' h₂))
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    rw [show a • x = (fun _ => a) * x from rfl]
    refine ⟨(Moderate.const a).mul hx, fun hz => ?_⟩
    rw [rate_mul v (Moderate.const a) hx hz,rate_const,zero_add]
    rw [map_mul] at hz
    exact h (right_ne_zero_of_mul hz)

theorem rate_le_of_tiny (hx : Moderate x) (h : Tiny v r x) (hn : atScale x ≠ 0) :
    rate v x ≤ -r := by
  refine le_of_tendsto (rate_limit v hx) ?_
  filter_upwards [h, ne_along hn, scale_tendsto.eventually (eventually_gt_atTop 0)] with n h' hn' hp
  rw [div_le_iff₀ hp,neg_mul]
  exact (log_le_iff_le_exp (v.abv.pos hn')).mpr h'

theorem tiny_of_below (h : x ∈ slower v r) : Tiny v (-r) x := by
  by_cases hn : atScale x = 0
  · filter_upwards [atScale_eq.mp (hn.trans (map_zero _).symm)] with n he
    rw [he,Pi.zero_apply,map_zero]
    exact (exp_pos _).le
  filter_upwards [ne_along hn, (rate_limit v h.1).eventually (gt_mem_nhds (h.2 hn)),
    scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn' ht hp
  rw [neg_mul, neg_neg, ← log_le_iff_le_exp (v.abv.pos hn')]
  exact ((div_lt_iff₀ hp).mp ht).le

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
