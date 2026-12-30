module

public import TruthMines.Results.BetaExpansions.Comparison
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Transfer of exponential accuracy

For each requested accuracy at the second place, some finite accuracy
at the first place suffices. The choice is uniform over the entire
linear span of the power shifts of a fixed finite set of blocks.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.BetaExpansions

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Filter Real Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Algebra K ℂ]
  [Fintype A] [Sampling] {α : K} {x : A → ℕ → K}

private theorem precision_at {v : Place K} {c : ℝ} (hc : 0 < c)
    (heq : localSize v α = c * logSize K (algebraMap K ℂ α))
    (hx : ∀ a, Moderate (x a)) (hx' : ∃ a, x a = 1)
    {H : ℝ} (hH : 0 ≤ H) (hh : ∀ᶠ n in along, (∑ i, height (x i n)) ≤ H * n)
    {p : ℕ → K} (hp : p ∈ shiftedBy (powers α) x) {R : ℝ}
    (hl : ∀ᶠ n in along, p n ≠ 0 ∧ -(R * n) ≤ localSize v (p n))
    {w : ℝ} (h : embed p ∈ growth (-(w / mass K + 1))) :
    w ≤ (R + 2 + (1 + c) * H) / c + (4 * Fintype.card A * H + 1) := by
  obtain ⟨T,hu,ht⟩ := make_table_over powers_le x hx' (fun _ : Unit => p) (fun _ => hp)
  let b : Unit → ℂ := fun _ => 1
  obtain ⟨f,hf⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  have hf' : f 1 = 1 := by
    simpa using LinearMap.congr_fun hf 1
  have he := T.project b f
  simp only [b, Fintype.sum_unique, hf', one_mul] at he
  have hr := compare_restrictions hc heq hu T.left T.a ht T.decomp hh (T.matrix b) f p hl he
  have hs := T.small b (w := w) (by simpa only [b, Fintype.sum_unique, one_mul] using h)
  let U := Submodule.span K (Set.range b)
  have hU : U = K ∙ (1 : ℂ) := by simp [U, b]
  have : Module.Finite K U := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hb := precision_bound_of_restrictions T.right hx T.a T.factor T.decomp T.dim
    hH hh U (T.matrix b) (T.mem b (fun _ => one_mem _)) (T.span b) hr hs
  rwa [hU, finrank_span_singleton one_ne_zero, Nat.cast_one, one_mul] at hb

/-- At every other place where the base contracts, linear accuracy can be
forced to any prescribed exponent using just the original table. -/
theorem transfer (hα : α ≠ 0) (hα' : ‖algebraMap K ℂ α‖ < 1)
    (hx : ∀ a, Moderate (x a)) (hx' : ∃ a, x a = 1)
    (v : Place K) (hv : v.abv α < 1) (R : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ p ∈ shiftedBy (powers α) x, embed p ∈ growth (-W) →
      ∀ᶠ n in along, v.abv (p n) ≤ exp (-(R * n)) := by
  have ha : logSize K (algebraMap K ℂ α) < 0 := mul_neg_of_pos_of_neg (mass_pos K)
    (log_neg (norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr hα)) hα')
  have hb : localSize v α < 0 := mul_neg_of_pos_of_neg v.weight_pos (log_neg (v.abv.pos hα) hv)
  let c := localSize v α / logSize K (algebraMap K ℂ α)
  have hc : 0 < c := div_pos_of_neg_of_neg hb ha
  have heq : localSize v α = c * logSize K (algebraMap K ℂ α) :=
    (div_mul_cancel₀ _ ha.ne).symm
  obtain ⟨H,hH,hh⟩ := height_sum hx
  let B := (v.weight * R + 2 + (1 + c) * H) / c + (4 * Fintype.card A * H + 1)
  let w := max 0 B + 1
  have hw : 0 < w := add_pos_of_nonneg_of_pos (le_max_left ..) zero_lt_one
  refine ⟨w / mass K + 1, by have := mass_pos K; positivity, fun p hp h => ?_⟩
  by_contra hn
  have hl : ∀ᶠ n in along, p n ≠ 0 ∧ -(v.weight * R * n) ≤ localSize v (p n) := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with n h'
    have hpos := (exp_pos _).trans (lt_of_not_ge h')
    refine ⟨fun hz => (by rw [hz, map_zero] at hpos; exact lt_irrefl _ hpos), ?_⟩
    rw [localSize, mul_assoc, ← mul_neg]
    exact mul_le_mul_of_nonneg_left ((lt_log_iff_exp_lt hpos).mpr (lt_of_not_ge h')).le
      v.weight_pos.le
  have hle : w ≤ B := precision_at hc heq hx hx' hH.le hh hp hl h
  exact (not_lt_of_ge hle) ((le_max_right 0 B).trans_lt (lt_add_one _))

end TruthMines.BetaExpansions
