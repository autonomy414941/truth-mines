module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.LocalRates
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Tables
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Local cost of changing bases in a shifted table

The rate being compared is that of the shift alone. The discrepancy
from stripping off the blocks costs at most twice the sum of their
heights per basis vector.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Module

variable {K A I J : Type} [Field K] [NumberField K] [Sampling]
  [Fintype A] [Fintype I] [Fintype J] {H : ℝ} {x : A → ℕ → K}

def Budget (x : A → ℕ → K) (H : ℝ) :=
  ∀ᶠ n in along, (∑ a, height (x a n)) ≤ H * n

theorem Budget.entry (h : Budget x H) (i : A) :
    ∀ᶠ n in along, height (x i n) ≤ H * n := by
  filter_upwards [h] with n hn
  exact (Finset.single_le_sum (f := fun a => height (x a n)) (fun _ _ => height_nonneg _)
    (Finset.mem_univ i)).trans hn

theorem Budget.moderate (h : Budget x H) (hH : 0 < H) (i : A) : Moderate (x i) :=
  moderate_iff.mpr ⟨H,hH,h.entry i⟩

omit [NumberField K] in
private theorem change_rows {y z : J → ℕ → K} (hz : LinearIndependent K (atScale ∘ z))
    (h : space z ≤ space y) :
    ∃ M : J → J → K, LinearIndependent K M ∧
      ∀ᶠ n in along, ∀ j, (∑ k, M j k * y k n) = z j n := by
  let L := Fintype.linearCombination K (atScale ∘ y)
  have he (j : J) : atScale (z j) ∈ LinearMap.range L := by
    rw [Fintype.range_linearCombination]
    exact h (Submodule.subset_span (Set.mem_range_self j))
  choose M hM using he
  refine ⟨M,LinearIndependent.of_comp L ?_,eventually_all.mpr fun j => ?_⟩
  · rwa [show L ∘ M = atScale ∘ z from funext hM]
  · have hg : atScale (∑ k, M j k • y k) = atScale (z j) := by
      simpa only [map_sum, atScale_smul, L, Fintype.linearCombination_apply, Function.comp_apply]
        using hM j
    filter_upwards [atScale_eq.mp hg] with n hn
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hn

private theorem strip (w : Place K) {a : J → A} {y t : J → ℕ → K}
    (hy : LinearIndependent K (atScale ∘ y)) (ht : ∀ i, t i ∈ shifts K)
    (he : ∀ i, y i = x (a i) * t i) (hh : Budget x H) :
    ∀ᶠ n in along, |(∑ j, localSize w (y j n)) - ∑ j, localSize w (t j n)| ≤
      Fintype.card J * (H * n) := by
  filter_upwards [eventually_all.mpr fun i => hh.entry i,
    eventually_all.mpr fun j => ne_along (x := y j) (hy.ne_zero j)] with n hn hn'
  rw [← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  have hz := hn' j
  rw [he,Pi.mul_apply] at hz ⊢
  rw [localSize_mul w (left_ne_zero_of_mul hz) ((ht j).2.1 _),add_sub_cancel_right]
  exact (abs_le.mpr (TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights.localSize_height ..)).trans (hn _)

private theorem local_rate (w : Place K) {t : J → ℕ → K} (ht : ∀ i, t i ∈ shifts K) :
    Tendsto (fun n => (∑ j, localSize w (t j n)) / n) along
      (𝓝 (w.weight * (∑ j, rate w (t j)))) := by
  simp only [Finset.sum_div,Finset.mul_sum,localSize,mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (rate_limit w (ht j).1).const_mul _

theorem cost (w : Place K) (hH : 0 < H) (hh : Budget x H)
    {a b : J → A} {y z t u : J → ℕ → K}
    (hy : LinearIndependent K (atScale ∘ y)) (hz : LinearIndependent K (atScale ∘ z))
    (ht : ∀ i, t i ∈ shifts K) (hu : ∀ i, u i ∈ shifts K)
    (he : ∀ i, y i = x (a i) * t i) (he' : ∀ i, z i = x (b i) * u i)
    (hs : space z ≤ space y) :
    w.weight * ((∑ j, rate w (t j)) - ∑ j, rate w (u j)) ≤ 4 * Fintype.card J * H + 1 := by
  cases isEmpty_or_nonempty J with
  | inl h => simp
  | inr h =>
    obtain ⟨M,hM,hM'⟩ := change_rows hz hs
    rw [mul_sub]
    refine le_of_tendsto ((local_rate w ht).sub (local_rate w hu)) ?_
    filter_upwards [strip w hy ht he hh,strip w hz hu he' hh,hM',
      basis_upper_at w hy (hh.moderate hH) a ht he M hM, hh,
      scale_tendsto.eventually (eventually_gt_atTop 0)] with n h₁ h₂ hm h₃ hh' hn
    simp_rw [hm] at h₃
    rw [← sub_div,div_le_iff₀ hn]
    have h₄ := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2 * (Fintype.card J : ℝ) by positivity)
    linarith only [h₃.2,h₄,(abs_le.mp h₁).1,(abs_le.mp h₂).2]

end TruthMines.LowComplexityNumbers
