import TruthMines.AbcSpectrum.Population
import TruthMines.Core.NumberTheory.ABC.Effective.Main

/-!
# The exceptional population inside the effective finite search

The effective strict comparison places *every* member of the tail in
the finite search. In particular its optimum is at least as large as
the ratio of every member of the constructed population.
-/

open Filter Real Topology TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace AbcSpectrum

/-- No additional logarithmic loss is needed to put the population
inside the finite search for the optimum. -/
theorem tail_subset_cut {δ L : ℝ} (hd : 0 < δ) (hL : 0 ≤ L) :
    tail δ L ⊆ cut δ := by
  intro t ht
  refine ⟨ht.1,lt_of_not_ge ?_⟩
  intro h
  exact ((strict_cutoff δ hd t ht.1 h).trans_le (baseline hd.le)).not_ge
    ((one_le_exp_iff.mpr hL).trans ht.2.le)

/-- Every nonnegative split of the budget works for every sufficiently
small exponent increment. The cases `L = 0` and `U = 0` give lower bounds
on the entire abc exceptional count and optimal multiplier respectively. -/
theorem spectrum {r : ℝ} (hr : 0 ≤ r) (hc : coefficient * r < 1) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {L U : ℝ}, 0 ≤ L → 0 ≤ U →
      L + U ≤ r * unitSize δ⁻¹ →
      (tail δ L).Finite ∧ tail δ L ⊆ cut δ ∧
        exp U < ((tail δ L).ncard : ℝ) ∧ exp L < optimum δ := by
  filter_upwards [population hr hc, self_mem_nhdsWithin] with δ hw hδ L U hL hU hLU
  change 0 < δ at hδ
  obtain ⟨hf,hn⟩ := hw hL hU hLU
  have hs := tail_subset_cut hδ hL
  obtain ⟨t,ht⟩ := (Set.ncard_pos hf).mp (Nat.cast_pos.mp ((exp_pos _).trans hn))
  exact ⟨hf,hs,hn,ht.2.trans_le ((optimal_multiplier δ hδ).2.2.2.2
    (Set.mem_image_of_mem _ (hs ht)))⟩

/-- Concrete simultaneous lower bounds for the size of the exceptional
set and the least multiplier, using the same exponent increment. -/
theorem endpoints :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      let B := exp (2.87369 * (δ⁻¹ / (log δ⁻¹)^2))
      B < ((tail δ 0).ncard : ℝ) ∧ B < optimum δ := by
  filter_upwards [spectrum (by norm_num) budget_287369, self_mem_nhdsWithin]
    with δ h hδ
  change 0 < δ at hδ
  have hB : 0 ≤ 2.87369 * unitSize δ⁻¹ := by unfold unitSize; positivity
  exact ⟨(h le_rfl hB (by simp)).2.2.1,(h hB le_rfl (by simp)).2.2.2⟩

end AbcSpectrum
