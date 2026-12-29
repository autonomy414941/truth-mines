module

public import TruthMines.Results.ShapleyNetworkDesignPoS.Defs

/-!
# Pairwise Acyclicity (Properness) of Pure Nash Equilibria

Backwards-compatible re-export of trail degree-parity helpers and pairwise equilibrium acyclicity
from `TruthMines.Core.GameTheory.ShapleyNetworkDesign`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

export TruthMines.Core.GameTheory
  (edgeSetDeg fromEdgeSet_degree_eq edgeSetDeg_eq_card_filter
   odd_edgeSetDeg_trail odd_edgeSetDeg_symmDiff_of_even reachable_of_unique_odd_pair)

section LegacyEdgeSetDeg

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma edgeSetDeg_empty (x : V) : edgeSetDeg (∅ : Finset (Sym2 V)) x = 0 := by
  simp [edgeSetDeg]

lemma edgeSetDeg_insert {F : Finset (Sym2 V)} {u w : V}
    (huw : u ≠ w) (hnot : s(u, w) ∉ F) (x : V) :
    edgeSetDeg (insert s(u, w) F) x =
      edgeSetDeg F x + (if x = u ∨ x = w then 1 else 0) := by
  rw [edgeSetDeg_eq_card_filter, edgeSetDeg_eq_card_filter, Finset.filter_insert]
  have hdiag : ¬ (s(u, w)).IsDiag := by simp [huw]
  have hmem : x ∈ s(u, w) ↔ (x = u ∨ x = w) := Sym2.mem_iff
  split_ifs with h₁ h₂ h₂
  · rw [Finset.card_insert_of_notMem (by simp [hnot])]
  · exact absurd (hmem.mp h₁.1) h₂
  · exact absurd ⟨hmem.mpr h₂, hdiag⟩ h₁
  · simp

end LegacyEdgeSetDeg

namespace ShapleyNetworkGame

export TruthMines.Core.GameTheory.ShapleyNetworkGame
  (nash_pair_isAcyclic nash_subpath_eq)

end ShapleyNetworkGame

end TruthMines.Results.ShapleyNetworkDesignPoS
