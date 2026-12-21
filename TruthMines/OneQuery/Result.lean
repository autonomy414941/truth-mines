-- SPDX-License-Identifier: MIT
module

public import TruthMines.OneQuery.BoundedError
public import TruthMines.OneQuery.Certified
public import TruthMines.OneQuery.Strict
public import TruthMines.OneQuery.Trials

/-!
# One strict advice bit and the two-query hypothesis

The input shape and the direct oracle are arbitrary. A single derivation
of polynomial time operates at every scale. For the first assertion,
choose the deterministic branch on the tally coNP set, and the total
coRP branch at every other scale.
-/

@[expose] public section
namespace TruthMines.OneQuery
noncomputable section

theorem twoQueries {A : Oracle} (h : TwoToOne A) :
    (∀ {X : Shape} {L : Lang X}, CoNP A X L → Split A X L) ∧
    (∀ {X : Shape} {L : Lang X}, PH A X L → Certified A X L) ∧
    (Flat A ↔ ∀ {X : Shape} {L : Lang X}, BPP A X L → One A X L) := by
  have T : AllTrials A := all_trials h
  exact ⟨fun c => strict h T c,
    fun p => certified h T p,
    ⟨fun flat {_ _} b => flat b.ph,flat_of_bpp h T⟩⟩

end
end TruthMines.OneQuery
