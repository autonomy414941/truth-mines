module

public import TruthMines.Results.EDSFixedAlphabet.DFAConclusion

/-!
# End-to-end EDS minimum-rank theorem

The block representation is the only EDS-specific step. The set-cost
argument acts on the resulting partial injections, then returns actual
words over the original alphabet throughout the two transfers.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet

open TruthMines.Core.Automata
open TruthMines.Results.EDSFixedAlphabet.DFAConclusion
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer

universe u v

theorem toBlockEDS {S : Type u} [Monoid S] (h : IsEDS S) :
    TruthMines.EDS.GreenQuotient.IdempotentClosureDS S := by
  intro e a b he ha hb
  have hreg : GreenJ e (e*e) := by
    rw [he]
    exact ⟨⟨1,1,by simp⟩,⟨1,1,by simp⟩⟩
  exact h e a b ha hb hreg

theorem edsBlockAvailability : EDSBlockAvailability.{u} := by
  intro S _ _ hS X _ _ _ _ R hR
  exact TruthMines.EDS.has_irreducible_block_data R hR (toBlockEDS hS)

/-- A fixed-alphabet subquadratic minimum-rank bound for all finite EDS DFAs. -/
theorem fixedAlphabetRankBound_proof : FixedAlphabetRankBound.{u,v} :=
  rank_bound_of_blocks edsBlockAvailability

/-- The same rank bound with its numerical constant displayed. -/
theorem exists_minimum_rank_word_proof (Q : Type u) (α : Type v)
    [Fintype Q] [DecidableEq Q] [Fintype α] (A : Automaton Q α) (r : ℕ)
    (hEDS : IsEDS ↥(transitionMonoid A)) (hRank : HasMinimumRank A r) :
    ∃ w : List α, (A.image Finset.univ w).card = r ∧
      w.length ≤ 40 * budget (Fintype.card α) (Fintype.card Q-r) :=
  rank_bound_forty_of_blocks edsBlockAvailability Q α A r hEDS hRank

/-- In rank one this bounds the standard reset threshold, without strong connectivity. -/
theorem resetThreshold_bound_proof {Q : Type u} {α : Type v}
    [Fintype Q] [DecidableEq Q] [Fintype α] [Nonempty Q] (A : Automaton Q α)
    (hEDS : IsEDS ↥(transitionMonoid A)) (hSync : A.IsSynchronizing) :
    A.resetThreshold ≤ 40 * budget (Fintype.card α) (Fintype.card Q-1) := by
  obtain ⟨v,hv⟩ := hSync
  have lo (w : List α) : 1 ≤ (A.image Finset.univ w).card :=
    Finset.card_pos.mpr (A.image_nonempty Finset.univ_nonempty w)
  have hR : HasMinimumRank A 1 :=
    ⟨⟨v, le_antisymm ((A.isResetWord_iff_card_image_univ_le_one v).mp hv) (lo v)⟩,lo⟩
  obtain ⟨w,hw,hlen⟩ := exists_minimum_rank_word_proof Q α A 1 hEDS hR
  exact (A.resetThreshold_le_of_card_image_le_one hw.le).trans hlen

end TruthMines.Results.EDSFixedAlphabet
