import TruthMines.TutteFiveFlowConjecture.OddnessFourFiveFlow
import TruthMines.TutteFiveFlowConjecture.SixCycleCubicSmoothing

/-!
# Girth-`≥ 7`, Cyclically `6`-Edge-Connected, `r_f ≥ 3`, `ω ≥ 6` Minimal Counterexample Reduction

Combines `SixCycleCubicSmoothing.lean` (`(|V| - 6)`-vertex `3`-chord reduction of `6`-cycles in
quasi-`4`-edge-connected girth-`≥ 6` cubic graphs) with `OddnessFourFiveFlow.lean` (nowhere-zero
`5`-flows for all cyclically `6`-edge-connected loopless cubic graphs with `ω(G) ≤ 4` or
`r_f(G) ≤ 2`) to prove:

1. `hasGirthAtLeast_seven_of_minimal_cubic_counterexample`: every vertex-minimal bridgeless
   loopless cubic counterexample to Tutte's `5`-Flow Conjecture has **girth at least `7`**
   (`HasGirthAtLeast G 7`, Kochol 2004).
2. `bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_girthSeven_oddnessSix_resistanceThree_snark_fiveFlow`:
   every finite bridgeless loopless cubic multigraph admits a nowhere-zero integer `5`-flow **if
   and only if** every finite **cyclically `6`-edge-connected**, **girth-`≥ 7`**,
   quasi-`4`-edge-connected strict snark `G` with `3 ≤ flowResistance G`, `4 ≤ weakOddness G`, and
   `6 ≤ oddness G` admits a nowhere-zero integer `5`-flow.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open TruthMines.TutteFiveFlowUnitVectors

/-- Every vertex-minimal bridgeless loopless cubic counterexample to Tutte's `5`-Flow Conjecture
has **girth at least `7`** (`HasGirthAtLeast G 7`). -/
theorem hasGirthAtLeast_seven_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    HasGirthAtLeast G 7 := by
  have hgirth6 := hasGirthAtLeast_six_of_minimal_cubic_counterexample hmin
  have hquasi4 := quasiFourEdgeConnected_of_minimal_cubic_counterexample hmin
  rcases hmin with ⟨hbr, hcubic, hno5, hsmall⟩
  intro m hm1 hm7 htrail
  by_cases hm_lt6 : m < 6
  · exact hgirth6 m hm1 hm_lt6 htrail
  · have hm_eq6 : m = 6 := by omega
    subst hm_eq6
    rcases exists_smaller_bridgeless_cubic_of_sixCycle hbr hcubic hgirth6 hquasi4 htrail with
      ⟨W, F, _, _, _, _, H, hlt, hbrH, hcubH, hlift⟩
    exact hno5 (hlift (hsmall H hlt hbrH hcubH))

/-- **Full Structural Profile of a Vertex-Minimal Cubic `5`-Flow Counterexample**:
every vertex-minimal bridgeless loopless cubic counterexample `G` to Tutte's `5`-Flow Conjecture
unconditionally satisfies:
- `IsStrictSnark G`,
- `IsCyclicallyKEdgeConnected G 6` and `HasGirthAtLeast G 7`,
- quasi-`4`-edge-connectivity,
- `3 ≤ flowResistance G`, `4 ≤ weakOddness G`, and `6 ≤ oddness G`. -/
theorem minimal_cubic_counterexample_profile_girthSeven
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    IsStrictSnark G ∧
    IsCyclicallyKEdgeConnected G 6 ∧
    HasGirthAtLeast G 7 ∧
    (∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) ∧
    3 ≤ flowResistance G ∧
    4 ≤ weakOddness G ∧
    6 ≤ oddness G := by
  rcases isStrictSnark_of_minimal_cubic_counterexample hmin with
    ⟨hstrict, _, _, hquasi4, _, _, _, hwo4, _⟩
  exact ⟨hstrict,
    isCyclicallySixEdgeConnected_of_minimal_cubic_counterexample hmin,
    hasGirthAtLeast_seven_of_minimal_cubic_counterexample hmin,
    hquasi4,
    three_le_flowResistance_of_minimal_cubic_counterexample hmin,
    hwo4,
    six_le_oddness_of_minimal_cubic_counterexample hmin⟩

/-- **Cyclically `6`-Edge-Connected, Girth-`≥ 7`, `r_f ≥ 3`, `ω ≥ 6` Snark Equivalence of Tutte's `5`-Flow Conjecture**:
every finite bridgeless loopless cubic multigraph admits a nowhere-zero integer `5`-flow **if and
only if** every finite **cyclically `6`-edge-connected**, **girth-`≥ 7`**, quasi-`4`-edge-connected
strict snark `G` with `3 ≤ flowResistance G`, `4 ≤ weakOddness G`, and `6 ≤ oddness G` admits a
nowhere-zero integer `5`-flow. -/
theorem bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_girthSeven_oddnessSix_resistanceThree_snark_fiveFlow :
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsBridgeless G → IsLooplessCubic G → HasNowhereZeroIntFlow G 5) ↔
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsStrictSnark G →
      IsCyclicallyKEdgeConnected G 6 →
      HasGirthAtLeast G 7 →
      (∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) →
      3 ≤ flowResistance G →
      4 ≤ weakOddness G →
      6 ≤ oddness G →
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
    rcases Finset.exists_mem_ne (show 1 < (cutEdges G S).card by omega) e₀ with ⟨e', he', hne⟩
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
      rcases minimal_cubic_counterexample_profile_girthSeven hmin with
        ⟨hstrict, hcyc6, hgirth7, hquasi4, hrf3, hwo4, ho6⟩
      exact hno5 (hsnark_flow V E G hstrict hcyc6 hgirth7 hquasi4 hrf3 hwo4 ho6)

end TruthMines.TutteFiveFlowConjecture
