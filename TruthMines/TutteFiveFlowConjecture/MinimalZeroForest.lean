import TruthMines.TutteFiveFlowConjecture.BalancedZeroDoubleAugmentation

/-!
# Eulerian Zero-Subgraph `4`-Flow Collapse and Forest Structure of Minimal Zero Sets

Proves that any even-degree subset `C ⊆ zeroEdges f` of an integer `4`-flow `f` on a loopless
multigraph `G` can be eliminated in `4`-flow (`f + ψ_C`, reducing `zeroEdges` to `zeroEdges f \ C`):

1. `exists_intFourFlow_sdiff_of_even_zeroSubset`: if `C ⊆ zeroEdges f` satisfies
   `oddSubgraphVerts G C = ∅`, there exists an integer `4`-flow `f'` with
   `zeroEdges f' = zeroEdges f \ C`.
2. `hasNowhereZeroIntFlow_four_of_intFourFlow_eulerianZero` and
   `flowResistance_eq_zero_of_intFourFlow_eulerianZero`: if `oddZeroVerts G f = ∅`, then `G`
   already admits a nowhere-zero integer `4`-flow (`flowResistance G = 0`).
3. `oddSubgraphVerts_nonempty_of_subset_min_intFourFlow`: for any minimal-zero integer `4`-flow `f`
   (`(zeroEdges f).card = flowResistance G`), every nonempty subset `C ⊆ zeroEdges f` has at least
   one odd-degree vertex (`(oddSubgraphVerts G C).Nonempty`), i.e., **`zeroEdges f` is a forest**
   (contains no cycle or parallel pair).
4. `two_le_card_oddZeroVerts_of_pos_flowResistance`: whenever `1 ≤ flowResistance G`, **every**
   integer `4`-flow `f` on a loopless multigraph `G` satisfies `2 ≤ (oddZeroVerts G f).card`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Even-Zero-Subgraph Elimination Lemma**:
for any integer `4`-flow `f` on a finite loopless oriented multigraph `G` and any subset
`C ⊆ zeroEdges f` with `oddSubgraphVerts G C = ∅`, lifting the `(ℤ/2ℤ)`-circulation `1_C` to a
`{-1, 0, +1}`-circulation `ψ` produces an integer `4`-flow `f' = f + ψ` whose zero set is exactly
`zeroEdges f \ C`. -/
theorem exists_intFourFlow_sdiff_of_even_zeroSubset
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    {C : Finset E} (hC_sub : C ⊆ zeroEdges f) (hC_even : oddSubgraphVerts G C = ∅) :
    ∃ f' : E → ℤ, IsIntFourFlow G f' ∧ zeroEdges f' = zeroEdges f \ C := by
  rcases exists_balanced_unit_flow_on_subset hloop C with ⟨ψ, hψ_out, hψ_one, hψ_net⟩
  have hψ_circ : IsCirculation G ψ := by
    intro v
    have hnv : v ∉ oddSubgraphVerts G C := by rw [hC_even]; exact Finset.notMem_empty v
    have h0 := hψ_net v
    simp only [hnv, ↓reduceIte, abs_eq_zero] at h0
    exact sub_eq_zero.mp h0
  refine ⟨fun e => f e + ψ e, ⟨fun v => ?_, fun e => ?_⟩, ?_⟩
  · simp only [Finset.sum_add_distrib, hf.1 v, hψ_circ v]
  · dsimp only
    by_cases heC : e ∈ C
    · have hf0 : f e = 0 := (Finset.mem_filter.mp (hC_sub heC)).2
      have h1 := hψ_one e heC
      rw [hf0, zero_add, h1]
      norm_num
    · rw [hψ_out e heC, add_zero]
      exact hf.2 e
  · ext e
    simp only [zeroEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases heC : e ∈ C
    · have hf0 : f e = 0 := (Finset.mem_filter.mp (hC_sub heC)).2
      have h1 := hψ_one e heC
      have hnz : ψ e ≠ 0 := by intro hz; rw [hz] at h1; norm_num at h1
      simp [heC, hf0, hnz]
    · simp [heC, hψ_out e heC]

/-- **Eulerian Zero-Subgraph `4`-Flow Collapse**:
if an integer `4`-flow `f` on a loopless multigraph `G` has `oddZeroVerts G f = ∅`, then `G`
admits a nowhere-zero integer `4`-flow. -/
theorem hasNowhereZeroIntFlow_four_of_intFourFlow_eulerianZero
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (heuler : oddZeroVerts G f = ∅) :
    HasNowhereZeroIntFlow G 4 := by
  rcases exists_intFourFlow_sdiff_of_even_zeroSubset hloop hf (Finset.Subset.refl _) heuler with
    ⟨f', hf', hZ'⟩
  rw [Finset.sdiff_self] at hZ'
  refine ⟨f', hf'.1, fun e => ⟨?_, hf'.2 e⟩⟩
  intro hf'0
  have hm : e ∈ zeroEdges f' := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hf'0⟩
  rw [hZ'] at hm
  exact Finset.notMem_empty e hm

/-- Any loopless multigraph admitting an integer `4`-flow with `oddZeroVerts G f = ∅` has
`flowResistance G = 0`. -/
theorem flowResistance_eq_zero_of_intFourFlow_eulerianZero
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (heuler : oddZeroVerts G f = ∅) :
    flowResistance G = 0 := by
  rcases hasNowhereZeroIntFlow_four_of_intFourFlow_eulerianZero hloop hf heuler with
    ⟨f', hf'_circ, hf'_nzb⟩
  have hle0 : flowResistance G ≤ 0 := by
    rw [flowResistance_le_iff]
    refine ⟨f', ⟨hf'_circ, fun e => (hf'_nzb e).2⟩, ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact (hf'_nzb e).1 (Finset.mem_filter.mp he).2
  exact Nat.eq_zero_of_le_zero hle0

/-- **Forest / Acyclicity Theorem for Minimal Zero Sets (`(zeroEdges f).card = flowResistance G`)**:
for any minimal-zero integer `4`-flow `f` on a loopless multigraph `G`, no nonempty subset
`C ⊆ zeroEdges f` can have even degree at every vertex (`(oddSubgraphVerts G C).Nonempty`). -/
theorem oddSubgraphVerts_nonempty_of_subset_min_intFourFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hmin : (zeroEdges f).card = flowResistance G)
    {C : Finset E} (hC_ne : C.Nonempty) (hC_sub : C ⊆ zeroEdges f) :
    (oddSubgraphVerts G C).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rcases exists_intFourFlow_sdiff_of_even_zeroSubset hloop hf hC_sub hemp with ⟨f', hf', hZ'⟩
  have hlt : (zeroEdges f').card < flowResistance G := by
    rw [hZ', ← hmin]
    rcases hC_ne with ⟨e₀, he₀⟩
    have hpart := Finset.card_sdiff_add_card_eq_card hC_sub
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
    omega
  have hle : flowResistance G ≤ (zeroEdges f').card :=
    (flowResistance_le_iff G (zeroEdges f').card).mpr ⟨f', hf', le_rfl⟩
  omega

/-- Whenever `1 ≤ flowResistance G` on a loopless multigraph `G`, **every** integer `4`-flow `f` on
`G` has at least two odd-zero-degree vertices (`2 ≤ (oddZeroVerts G f).card`). -/
theorem two_le_card_oddZeroVerts_of_pos_flowResistance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (hrf : 1 ≤ flowResistance G) {f : E → ℤ} (hf : IsIntFourFlow G f) :
    2 ≤ (oddZeroVerts G f).card := by
  have hne : (oddZeroVerts G f).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := flowResistance_eq_zero_of_intFourFlow_eulerianZero hloop hf hemp
    omega
  rcases hne with ⟨u, hu⟩
  -- Global sum of `netInflow ψ v` over `univ` is `0`, so `oddZeroVerts G f` cannot be `{u}`!
  by_contra hlt2
  have hpos : 0 < (oddZeroVerts G f).card := Finset.card_pos.mpr ⟨u, hu⟩
  have hcard1 : (oddZeroVerts G f).card = 1 := by omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw_eq⟩
  rcases exists_balanced_unit_flow_on_subset hloop (zeroEdges f) with ⟨ψ, _, _, hψ_net⟩
  have hsum_univ := sum_vertex_netFlow_eq_cut_diff G Finset.univ ψ
  have hinU : inCutEdges G Finset.univ = ∅ := by ext e; simp [inCutEdges]
  have houtU : outCutEdges G Finset.univ = ∅ := by ext e; simp [outCutEdges]
  rw [hinU, houtU, Finset.sum_empty, sub_self] at hsum_univ
  have hsingle :
      (∑ v : V,
        ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψ e) -
         (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψ e))) =
      ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = w), ψ e) -
       (∑ e ∈ Finset.univ.filter (fun e => G.src e = w), ψ e)) := by
    refine Finset.sum_eq_single w (fun v _ hvw => ?_) (fun hnw => False.elim (hnw (Finset.mem_univ w)))
    have hnv : v ∉ oddSubgraphVerts G (zeroEdges f) := by
      change v ∉ oddZeroVerts G f
      rw [hw_eq, Finset.mem_singleton]
      exact hvw
    have h0 := hψ_net v
    simp only [hnv, ↓reduceIte, abs_eq_zero] at h0
    exact h0
  rw [hsingle] at hsum_univ
  have hw_mem : w ∈ oddSubgraphVerts G (zeroEdges f) := by
    change w ∈ oddZeroVerts G f
    rw [hw_eq]; exact Finset.mem_singleton_self w
  have hw1 := hψ_net w
  simp only [hw_mem, ↓reduceIte, hsum_univ, abs_zero] at hw1
  norm_num at hw1

end TruthMines.TutteFiveFlowConjecture
