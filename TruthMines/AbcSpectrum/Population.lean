import TruthMines.AbcSpectrum.Tail
import TruthMines.Core.NumberTheory.ABC.Main

/-!
# Size of the exceptional set in the qualitative abc theorem

Finiteness is needed for monotonicity of `Set.ncard`. The construction
counts triples in one log-height interval, so it also gives a lower
bound independently of any effective upper cutoff.
-/

open Filter Real Topology TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace AbcSpectrum

/-- Finite population at every strictly positive exponent increment. -/
theorem tail_finite {δ L : ℝ} (hd : 0 < δ) (hL : 0 ≤ L) : (tail δ L).Finite := by
  apply (ABC.abc δ hd).subset
  rintro ⟨a,b,c⟩ ⟨ht,hl⟩
  have ha : 0 < a := ht.1
  have hb : 0 < b := ht.2.1
  have hab : a + b = c := ht.2.2.1
  refine ⟨ha,hb,by omega,triple_pairwise ht,hab,?_⟩
  have hu := (one_le_exp_iff.mpr hL).trans_lt hl
  change 1 < (c:ℝ) / (ABC.radical (a*b*c) : ℝ)^(1+δ) at hu
  exact (one_lt_div (rpow_pos_of_pos (rad_pos _) _)).mp hu

/-- For every sufficiently small positive `δ`, one log-height band
contains exponentially many exceptions, uniformly for all divisions
of the budget between the log multiplier and log count. -/
theorem population_band {r : ℝ} (hr : 0 ≤ r) (hc : coefficient * r < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {L U : ℝ}, 0 ≤ L → 0 ≤ U →
      L + U ≤ r * unitSize δ⁻¹ →
      let H := top d δ⁻¹
      exp U < (({t ∈ tail δ L | H / 2 < log t.2.2 ∧ log t.2.2 ≤ H}).ncard : ℝ) := by
  obtain ⟨d,hd,h⟩ := exponent_count hr hc
  refine ⟨d,hd,?_⟩
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually h, self_mem_nhdsWithin]
    with δ hw hδ L U hL hU hLU
  change 0 < δ at hδ
  specialize hw hL hU hLU
  rw [inv_inv] at hw
  refine hw.trans_le (Nat.cast_le.mpr (Set.ncard_le_ncard ?_
    ((tail_finite hδ hL).subset (Set.sep_subset _ _))))
  intro t ht
  exact ⟨window_subset_tail hδ.le hL ht,ht.2.2.2.2.1,ht.2.2.2.2.2.1⟩

/-- Joint lower bound on log population and log gain for the full
exceptional set. The logarithm in `unitSize` is squared. -/
theorem population {r : ℝ} (hr : 0 ≤ r) (hc : coefficient * r < 1) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {L U : ℝ}, 0 ≤ L → 0 ≤ U →
      L + U ≤ r * unitSize δ⁻¹ →
      (tail δ L).Finite ∧ exp U < ((tail δ L).ncard : ℝ) := by
  obtain ⟨d,_,h⟩ := population_band hr hc
  filter_upwards [h, self_mem_nhdsWithin] with δ hw hδ L U hL hU hLU
  change 0 < δ at hδ
  have hf := tail_finite hδ hL
  exact ⟨hf,(hw hL hU hLU).trans_le
    (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.sep_subset _ _) hf))⟩

end AbcSpectrum
