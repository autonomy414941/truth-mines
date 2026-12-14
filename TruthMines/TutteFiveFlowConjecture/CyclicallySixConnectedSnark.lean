import TruthMines.TutteFiveFlowConjecture.StrictSnarkCounterexample
import TruthMines.TutteFiveFlowConjecture.CyclicFiveCutReduction

/-!
# Reduction of Tutte's `5`-Flow Conjecture to Cyclically `6`-Edge-Connected Strict Snarks of Girth `≥ 6`

Combines `StrictSnarkCounterexample.lean` (cyclic `5`-edge-connectivity and girth `≥ 6` of minimal
cubic counterexamples) with `CyclicFiveCutReduction.lean` (degree-`5` `11`-parameter partition
gluing across the `10` tripod-and-chord completions) to prove:

1. `isCyclicallySixEdgeConnected_of_minimal_cubic_counterexample`: every vertex-minimal bridgeless
   loopless cubic counterexample to Tutte's `5`-Flow Conjecture is **cyclically `6`-edge-connected**
   (`IsCyclicallyKEdgeConnected G 6`).
2. `bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_girthSix_snark_fiveFlow`: every finite
   bridgeless loopless cubic multigraph admits a nowhere-zero integer `5`-flow **if and only if**
   every finite **cyclically `6`-edge-connected**, girth-`≥ 6`, quasi-`4`-edge-connected strict
   snark `G` with `2 ≤ flowResistance G`, `4 ≤ weakOddness G`, and `4 ≤ oddness G` admits a
   nowhere-zero integer `5`-flow.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open TruthMines.TutteFiveFlowUnitVectors

/-- Every vertex-minimal bridgeless loopless cubic `5`-flow counterexample is **cyclically
`6`-edge-connected** (`IsCyclicallyKEdgeConnected G 6`). -/
theorem isCyclicallySixEdgeConnected_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    IsCyclicallyKEdgeConnected G 6 := by
  have hcyc5 : IsCyclicallyKEdgeConnected G 5 :=
    isCyclicallyFiveEdgeConnected_of_minimal_cubic_counterexample hmin
  have hgirth5 : HasGirthAtLeast G 5 :=
    hasGirthAtLeast_five_of_minimal_cubic_counterexample hmin
  have hquasi4 := quasiFourEdgeConnected_of_minimal_cubic_counterexample hmin
  intro S hcycS hcycSc
  have hge5 : 5 ≤ (cutEdges G S).card := hcyc5 S hcycS hcycSc
  by_contra hlt6
  have heq5 : (cutEdges G S).card = 5 := by omega
  rcases hmin with ⟨_hbr, hcubic, hno5, hsmall⟩
  exact hno5 (hasNowhereZeroIntFlow_five_of_cyclicFiveCut_smaller_cubics
    hcubic hgirth5 hquasi4 hcyc5 (fun _ _ _ _ _ _ H hlt hbrH hcubH => hsmall H hlt hbrH hcubH)
    hcycS hcycSc heq5)

/-- **Cyclically `6`-Edge-Connected, Girth-`≥ 6` Snark Equivalence of Tutte's `5`-Flow Conjecture**:
every finite bridgeless loopless cubic multigraph admits a nowhere-zero integer `5`-flow **if and
only if** every finite **cyclically `6`-edge-connected**, girth-`≥ 6`, quasi-`4`-edge-connected
strict snark `G` with `2 ≤ flowResistance G`, `4 ≤ weakOddness G`, and `4 ≤ oddness G` admits a
nowhere-zero integer `5`-flow. -/
theorem bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_girthSix_snark_fiveFlow :
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsBridgeless G → IsLooplessCubic G → HasNowhereZeroIntFlow G 5) ↔
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsStrictSnark G →
      IsCyclicallyKEdgeConnected G 6 →
      HasGirthAtLeast G 6 →
      (∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) →
      2 ≤ flowResistance G →
      4 ≤ weakOddness G →
      4 ≤ oddness G →
      HasNowhereZeroIntFlow G 5) := by
  constructor
  · intro hall V E _ _ _ _ G hsnark _ _ _ _ _ _
    refine hall V E G ?_ hsnark.1
    intro S e₀ hc₀
    have he₀ : e₀ ∈ cutEdges G S := (mem_cutEdges_iff G S e₀).mpr hc₀
    have hS_ne : S.Nonempty := by
      rcases hc₀ with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e₀, hs⟩
      · exact ⟨G.dst e₀, hd⟩
    have hSc_ne : (Finset.univ \ S).Nonempty := by
      rcases hc₀ with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact ⟨G.dst e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩⟩
      · exact ⟨G.src e₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩⟩
    have hge3 := hsnark.2.1 S hS_ne hSc_ne
    have hgt1 : 1 < (cutEdges G S).card := by omega
    rcases Finset.exists_mem_ne hgt1 e₀ with ⟨e', he', hne⟩
    exact ⟨e', hne, (mem_cutEdges_iff G S e').mp he'⟩
  · intro hsnark_flow
    suffices hind : ∀ n : ℕ,
        ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
          (G : OrientedGraph V E),
          Fintype.card V = n → IsBridgeless G → IsLooplessCubic G → HasNowhereZeroIntFlow G 5 by
      intro V E _ _ _ _ G hbr hcubic
      exact hind (Fintype.card V) V E G rfl hbr hcubic
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ _ G hcard hbr hcubic
      by_contra hno5
      have hmin : IsMinimalCubicFiveFlowCounterexample G := by
        refine ⟨hbr, hcubic, hno5, ?_⟩
        intro W F _ _ _ _ H hlt hbrH hcubH
        exact ih (Fintype.card W) (hcard ▸ hlt) W F H rfl hbrH hcubH
      have hcyc6 := isCyclicallySixEdgeConnected_of_minimal_cubic_counterexample hmin
      rcases isStrictSnark_of_minimal_cubic_counterexample hmin with
        ⟨hstrict, _, hgirth6, hquasi4, hrf2, _, _, hwo4, ho4⟩
      exact hno5 (hsnark_flow V E G hstrict hcyc6 hgirth6 hquasi4 hrf2 hwo4 ho4)

end TruthMines.TutteFiveFlowConjecture
