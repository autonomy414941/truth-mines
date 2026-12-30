module

public import TruthMines.Results.LowComplexityNumbers.Pivot
public import TruthMines.Results.PadicDynamics.Extraction
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Comparing expansions on a free table

The required precision is fixed by the height budget and the size
of the table. Beyond the real cutoff we need no constraints on the
other local rate.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {A : Type} [Fintype A] {x : A → ℕ → ℚ} {w : Place ℚ}
  {H M S R : ℝ} {P Q : ℝ → ℝ → Prop} {y z : Limit}

theorem Budget.entry_small (h : Budget x H) (hH : 0 < H)
    (hM : H < realPlace.weight * M) (i : A) : Small M (value (x i)) := by
  let v := realPlace
  have hm := h.moderate hH i
  rw [value_small hm]
  refine ⟨hm,fun hn => ?_⟩
  have ht : Tiny v (-(H/v.weight)) (x i) := by
    filter_upwards [h.entry i] with n hh
    by_cases hz : x i n = 0
    · rw [hz,map_zero]
      exact (exp_pos _).le
    rw [neg_mul,neg_neg,div_mul_eq_mul_div]
    exact (localSize_le_iff v hz).mp ((TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights.localSize_height ..).2.trans hh)
  have he := rate_le_of_tiny hm ht hn
  rw [neg_neg] at he
  exact he.trans_lt ((div_lt_iff₀' v.weight_pos).mpr hM)

private theorem extract (hH : 0 < H) (hh : Budget x H)
    (hS : 3 + H + 4 * Fintype.card A * H < realPlace.weight * (S-1))
    (hf : Free x) (h0 : ∃ a, atScale (x a) ≠ 0)
    {c : A → ℕ → ℚ} (hc : ∀ i, c i ∈ coeff ℚ)
    (hs : Small (R-S) (∑ i, value (x i) * value (c i))) (i : A) :
    c i ∈ slower realPlace R := by
  have hm := hh.moderate hH
  have hmc (i) := coeff_moderate (hc i)
  have he (i) := (hm i).mul (hmc i)
  simp_rw [← value_mul (hm _) (hmc _)] at hs
  rw [← value_sum he,value_small (Moderate.sum he)] at hs
  have ht := PadicDynamics.FreeOn.accuracy_bound (S := shifts ℚ) (R := -(R-1))
    hf le_rfl hm h0 realPlace hH.le hh (by linarith only [hS]) hc (tiny_of_below hs) i
  refine ⟨hmc i,fun hn => (rate_le_of_tiny (hmc i) ht hn).trans_lt ?_⟩
  linarith

/-- Only pairs of shifts near the leading edge need to be separated. -/
def Apart (P Q : ℝ → ℝ → Prop) (R D : ℝ) :=
  ∀ a b c e, P a b → Q c e → R ≤ a → R ≤ c → D < |b-e|

theorem free_separation (hH : 0 < H) (hh : Budget x H) (hM : H < realPlace.weight * M)
    (hS : 3 + H + 4 * Fintype.card A * H < realPlace.weight * (S-1))
    (hf : Free x) (hy : Printed x w P y) (hz : Printed x w Q z)
    (hp : Apart P Q R 0) (hs : Small (R-S) (y-z)) :
    Small (M+R) y := by
  obtain ⟨b,hb,rfl⟩ := hy
  obtain ⟨c,hc,rfl⟩ := hz
  dsimp only [Function.comp_apply]
  by_cases h0 : ∃ a, atScale (x a) ≠ 0
  swap
  · push Not at h0
    simp_rw [fun i => (value_eq_zero (hh.moderate hH i)).mpr (h0 i),zero_mul,Finset.sum_const_zero]
    exact Small.zero _
  choose u hu eu using fun a => (show ∃ u ∈ band realPlace w P, value u = b a from hb a)
  choose t ht et using fun a => (show ∃ t ∈ band realPlace w Q, value t = c a from hc a)
  have hm (i) := coeff_moderate (band_coeff (hu i))
  have hm' (i) := coeff_moderate (band_coeff (ht i))
  have hs' : Small (R-S) (∑ i, value (x i) * value ((u-t) i)) := by
    simp only [Pi.sub_apply,value_sub (hm _) (hm' _),eu,et,mul_sub]
    erw [Finset.sum_sub_distrib]
    exact hs
  refine Small.sum fun i _ => (hh.entry_small hH hM i).mul ?_
  rw [← eu,value_small (hm i)]
  by_contra hn
  have hu' := extract hH hh hS hf h0 (fun j => (coeff ℚ).sub_mem
    (band_coeff (hu j)) (band_coeff (ht j))) hs' i
  obtain ⟨a,b,ha,h₁,h₂⟩ := common_pair (hu i) (ht i) hu' hn
  simpa using hp _ _ _ _ h₁ h₂ ha ha

end TruthMines.LowComplexityNumbers
