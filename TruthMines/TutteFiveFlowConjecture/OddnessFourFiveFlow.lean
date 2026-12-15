import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.OddFourFlowPartitions
import TruthMines.TutteFiveFlowConjecture.FlowResistanceTwoBound
import TruthMines.TutteFiveFlowConjecture.CyclicallySixConnectedSnark

/-!
# Nowhere-Zero `5`-Flows on Cyclically `6`-Edge-Connected Cubic Graphs with `ω(G) ≤ 4` or `r_f(G) ≤ 2`

Completes the `4`-quadrant uncrossing and `F₂`-parity contradiction for paired bad `6`-edge cuts
(Mazzuoccolo–Steffen 2017, *J. Graph Theory* **85**(2), 363–371, Theorem 1.2) and combines it
with `oddness_le_four_of_flowResistance_le_two` (`FlowResistanceTwoBound.lean`) and
`isCyclicallySixEdgeConnected_of_minimal_cubic_counterexample`
(`CyclicallySixConnectedSnark.lean`) to prove:

1. `hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four`: every finite bridgeless
   loopless cubic multigraph `G` with `IsCyclicallyKEdgeConnected G 6` and `oddness G ≤ 4` admits
   a nowhere-zero integer `5`-flow.
2. `hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_flowResistance_le_two`: every finite
   bridgeless loopless cubic multigraph `G` with `IsCyclicallyKEdgeConnected G 6` and
   `flowResistance G ≤ 2` admits a nowhere-zero integer `5`-flow.
3. `six_le_oddness_of_minimal_cubic_counterexample` (`6 ≤ oddness G`) and
   `three_le_flowResistance_of_minimal_cubic_counterexample` (`3 ≤ flowResistance G`) for every
   vertex-minimal bridgeless loopless cubic counterexample to Tutte's `5`-Flow Conjecture.
4. `bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_oddnessSix_resistanceThree_snark_fiveFlow`:
   Tutte's `5`-Flow Conjecture holds on all bridgeless loopless cubic multigraphs **iff** it holds
   on all cyclically `6`-edge-connected, girth-`≥ 6`, quasi-`4`-edge-connected strict snarks with
   `3 ≤ flowResistance G` and `6 ≤ oddness G`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Submodular Quadrant Bounds and `2`-Factor Circuit Separation -/

private lemma cutEdges_compl_symm {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : OrientedGraph V E) (W : Finset V) :
    cutEdges G (Finset.univ \ W) = cutEdges G W := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact or_comm

private lemma card_cutEdges_inter_compl_add_le
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (X X₀ : Finset V) :
    (cutEdges G (X ∩ X₀)).card +
      (cutEdges G ((Finset.univ \ X) ∩ (Finset.univ \ X₀))).card ≤
      (cutEdges G X).card + (cutEdges G X₀).card := by
  have hrew : ∀ W : Finset V,
      (cutEdges G W).card = ∑ e : E, (if e ∈ cutEdges G W then 1 else 0) := by
    intro W; rw [← Finset.sum_filter]; simp
  rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hsX : G.src e ∈ X <;> by_cases hsX0 : G.src e ∈ X₀ <;>
    by_cases hdX : G.dst e ∈ X <;> by_cases hdX0 : G.dst e ∈ X₀ <;>
    simp [mem_cutEdges_iff, CrossesCut, hsX, hsX0, hdX, hdX0]

private lemma card_cutEdges_sdiff_add_le
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (X X₀ : Finset V) :
    (cutEdges G (X \ X₀)).card + (cutEdges G (X₀ \ X)).card ≤
      (cutEdges G X).card + (cutEdges G X₀).card := by
  have hrew : ∀ W : Finset V,
      (cutEdges G W).card = ∑ e : E, (if e ∈ cutEdges G W then 1 else 0) := by
    intro W; rw [← Finset.sum_filter]; simp
  rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hsX : G.src e ∈ X <;> by_cases hsX0 : G.src e ∈ X₀ <;>
    by_cases hdX : G.dst e ∈ X <;> by_cases hdX0 : G.dst e ∈ X₀ <;>
    simp [mem_cutEdges_iff, CrossesCut, hsX, hsX0, hdX, hdX0]

private def quadSet {V : Type} [Fintype V] [DecidableEq V]
    (X X₀ : Finset V) (i : Fin 4) : Finset V :=
  if i = 0 then X ∩ X₀
  else if i = 1 then (Finset.univ \ X) ∩ (Finset.univ \ X₀)
  else if i = 2 then X \ X₀
  else X₀ \ X

private lemma disjoint_quadSet {V : Type} [Fintype V] [DecidableEq V]
    (X X₀ : Finset V) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (quadSet X X₀ i) (quadSet X X₀ j) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  fin_cases i <;> fin_cases j <;> dsimp [quadSet] at hij h1 h2
  all_goals first | exact hij rfl | (simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto)

private lemma cutEdges_quadSet_subset_union
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (X X₀ : Finset V) (i : Fin 4) :
    cutEdges G (quadSet X X₀ i) ⊆ cutEdges G X ∪ cutEdges G X₀ := by
  intro e he
  rw [Finset.mem_union, mem_cutEdges_iff, mem_cutEdges_iff]
  rw [mem_cutEdges_iff] at he
  fin_cases i <;> dsimp [quadSet] at he
  all_goals
    by_cases hsX : G.src e ∈ X <;> by_cases hsX₀ : G.src e ∈ X₀ <;>
      by_cases hdX : G.dst e ∈ X <;> by_cases hdX₀ : G.dst e ∈ X₀ <;>
      simp [CrossesCut, hsX, hsX₀, hdX, hdX₀] at he ⊢

private lemma quadSet_union_02 {V : Type} [Fintype V] [DecidableEq V] (X X₀ : Finset V) :
    quadSet X X₀ 0 ∪ quadSet X X₀ 2 = X := by
  ext v; dsimp [quadSet]; by_cases hx : v ∈ X <;> by_cases hx0 : v ∈ X₀ <;> simp [hx, hx0]

private lemma quadSet_union_03 {V : Type} [Fintype V] [DecidableEq V] (X X₀ : Finset V) :
    quadSet X X₀ 0 ∪ quadSet X X₀ 3 = X₀ := by
  ext v; dsimp [quadSet]; by_cases hx : v ∈ X <;> by_cases hx0 : v ∈ X₀ <;> simp [hx, hx0]

private lemma quadSet_union_12 {V : Type} [Fintype V] [DecidableEq V] (X X₀ : Finset V) :
    quadSet X X₀ 1 ∪ quadSet X X₀ 2 = Finset.univ \ X₀ := by
  ext v; dsimp [quadSet]; by_cases hx : v ∈ X <;> by_cases hx0 : v ∈ X₀ <;> simp [hx, hx0]

private lemma quadSet_union_13 {V : Type} [Fintype V] [DecidableEq V] (X X₀ : Finset V) :
    quadSet X X₀ 1 ∪ quadSet X X₀ 3 = Finset.univ \ X := by
  ext v; dsimp [quadSet]; by_cases hx : v ∈ X <;> by_cases hx0 : v ∈ X₀ <;> simp [hx, hx0]

/-- If a `2`-factor component `C j` crosses a cut `W`, it crosses `W` in at least `2` edges of
`internalEdges G (C j) ∩ F`; hence a cut `W` with `(cutEdges G W ∩ F).card = 2` crosses at most one
of the `4` disjoint circuits `C 0, C 1, C 2, C 3`. -/
private lemma at_most_one_circuit_crosses_two_F_cut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (S : OddFourSetup G) {W : Finset V} (hWF2 : (cutEdges G W ∩ S.F).card = 2)
    {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂)
    (hc₁ : (cutEdges G W ∩ (internalEdges G (S.C j₁) ∩ S.F)).Nonempty)
    (hc₂ : (cutEdges G W ∩ (internalEdges G (S.C j₂) ∩ S.F)).Nonempty) :
    False := by
  have hge2 : ∀ j : Fin 4,
      (cutEdges G W ∩ (internalEdges G (S.C j) ∩ S.F)).Nonempty →
      2 ≤ (cutEdges G W ∩ (internalEdges G (S.C j) ∩ S.F)).card := by
    intro j hne_j
    let Aj := internalEdges G (S.C j) ∩ S.F
    have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 Aj W
    have heven_lhs : Even (∑ v ∈ W, (incidentEdges G v ∩ Aj).card) := by
      have hterm_even : ∀ v ∈ W, (incidentEdges G v ∩ Aj).card % 2 = 0 := by
        intro v _
        by_cases hvC : v ∈ S.C j
        · have heq : incidentEdges G v ∩ Aj = incidentEdges G v ∩ S.F := by
            ext e
            simp only [Aj, Finset.mem_inter, internalEdges, incidentEdges, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_, h2⟩
              have hnc := cutEdges_inter_factor_eq_empty_of_mem_factorComponents G S.F (S.hC_mem j)
              have hnot : e ∉ cutEdges G (S.C j) := fun hc =>
                Finset.notMem_empty e (hnc ▸ Finset.mem_inter.mpr ⟨hc, h2⟩)
              rw [mem_cutEdges_iff, CrossesCut] at hnot
              rcases h1 with rfl | rfl
              · exact ⟨by by_contra hns; exact hnot (Or.inr ⟨hns, hvC⟩), hvC⟩
              · exact ⟨hvC, by by_contra hnd; exact hnot (Or.inl ⟨hvC, hnd⟩)⟩
          rw [heq, S.hF v]
        · have hemp : incidentEdges G v ∩ Aj = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            rw [Finset.mem_inter] at he
            have hint := (Finset.mem_inter.mp he.2).1
            rw [internalEdges, Finset.mem_filter] at hint
            rcases (Finset.mem_filter.mp he.1).2 with rfl | rfl
            · exact hvC hint.2.2
            · exact hvC hint.2.1
          rw [hemp, Finset.card_empty]
      have hmod0 : (∑ v ∈ W, (incidentEdges G v ∩ Aj).card) % 2 = 0 := by
        rw [Finset.sum_nat_mod, Finset.sum_congr rfl hterm_even, Finset.sum_const_zero, Nat.zero_mod]
      exact Nat.even_iff.mpr hmod0
    rcases heven_lhs with ⟨m, hm⟩
    have hpos : 0 < (cutEdges G W ∩ (internalEdges G (S.C j) ∩ S.F)).card :=
      Finset.card_pos.mpr hne_j
    dsimp [Aj] at hdeg hm
    omega
  have h1 := hge2 j₁ hc₁
  have h2 := hge2 j₂ hc₂
  have hdisj :
      Disjoint (cutEdges G W ∩ (internalEdges G (S.C j₁) ∩ S.F))
        (cutEdges G W ∩ (internalEdges G (S.C j₂) ∩ S.F)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hi1 := (Finset.mem_inter.mp (Finset.mem_inter.mp he1).2).1
    have hi2 := (Finset.mem_inter.mp (Finset.mem_inter.mp he2).2).1
    rw [internalEdges, Finset.mem_filter] at hi1 hi2
    exact Finset.disjoint_left.mp (S.disjoint_C hne) hi1.2.1 hi2.2.1
  have hsub :
      (cutEdges G W ∩ (internalEdges G (S.C j₁) ∩ S.F)) ∪
      (cutEdges G W ∩ (internalEdges G (S.C j₂) ∩ S.F)) ⊆ cutEdges G W ∩ S.F := by
    refine Finset.union_subset ?_ ?_ <;>
      (intro e he; simp only [Finset.mem_inter] at he ⊢; exact ⟨he.1, he.2.2⟩)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hWF2] at hle
  omega

private lemma circuit_subset_side_of_no_cross
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : OddFourSetup G) (W : Finset V) (j : Fin 4)
    (hno : cutEdges G W ∩ (internalEdges G (S.C j) ∩ S.F) = ∅) :
    (S.z j ∈ W → S.C j ⊆ W) ∧ (S.z j ∉ W → S.C j ⊆ Finset.univ \ W) := by
  have hstep : ∀ {a b : V},
      Relation.ReflTransGen (AdjIn G (internalEdges G (S.C j) ∩ S.F)) a b →
      (a ∈ W ↔ b ∈ W) := by
    intro a b hab
    induction hab with
    | refl => exact Iff.rfl
    | @tail p q _ hpq ih =>
      refine ih.trans ?_
      rcases hpq with ⟨e, heA, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
      · constructor
        · intro hp; by_contra hnq
          exact Finset.notMem_empty e (hno ▸ Finset.mem_inter.mpr
            ⟨(mem_cutEdges_iff G W e).mpr (Or.inl ⟨hs ▸ hp, hd ▸ hnq⟩), heA⟩)
        · intro hq; by_contra hnp
          exact Finset.notMem_empty e (hno ▸ Finset.mem_inter.mpr
            ⟨(mem_cutEdges_iff G W e).mpr (Or.inr ⟨hs ▸ hnp, hd ▸ hq⟩), heA⟩)
      · constructor
        · intro hp; by_contra hnq
          exact Finset.notMem_empty e (hno ▸ Finset.mem_inter.mpr
            ⟨(mem_cutEdges_iff G W e).mpr (Or.inr ⟨hs ▸ hnq, hd ▸ hp⟩), heA⟩)
        · intro hq; by_contra hnp
          exact Finset.notMem_empty e (hno ▸ Finset.mem_inter.mpr
            ⟨(mem_cutEdges_iff G W e).mpr (Or.inl ⟨hs ▸ hq, hd ▸ hnp⟩), heA⟩)
  constructor
  · intro hzj v hv
    exact (hstep (adjIn_internal_factor_iff G S.F (S.hC_mem j) (S.z j) (S.hz_mem j) v hv)).mp hzj
  · intro hnzj v hv
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, fun hvW => hnzj ?_⟩
    exact (hstep (adjIn_internal_factor_iff G S.F (S.hC_mem j) (S.z j) (S.hz_mem j) v hv)).mpr hvW

/-! ### Quadrant `5`-Cut Characterization and `F₂`-Edge Contradiction -/

private lemma quadrant_five_or_seven_and_F2_pair
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    (S : OddFourSetup G) {U : Finset V} (i : Fin 4)
    (hUZ : U ∩ S.Z = {S.z i})
    (hcutH : cutEdges G U ⊆ S.H)
    (hcyc_compl : ContainsCycleIn G (Finset.univ \ U)) :
    ((cutEdges G U).card = 5 ∨ 7 ≤ (cutEdges G U).card) ∧
    ((cutEdges G U).card = 5 →
      U ⊆ S.C i ∧
      (cutEdges G U ∩ S.F2).card = 2 ∧
      cutEdges G U ∩ S.F2 ⊆ internalEdges G (S.C i)) := by
  have hloop := hcubic.1
  have hodd_cut : Odd (cutEdges G U).card := by
    have hEq : cutEdges G U ∩ S.H = cutEdges G U := Finset.inter_eq_left.mpr hcutH
    rw [← hEq, S.odd_cutEdges_inter_H_iff hcubic U, hUZ, Finset.card_singleton]
    exact odd_one
  have hzi_U : S.z i ∈ U := by
    have : S.z i ∈ U ∩ S.Z := hUZ ▸ Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp this).1
  have hex_notH : S.ex i ∉ S.H := by
    have hf := S.hex_F i
    rw [Finset.mem_sdiff] at hf
    intro hh
    rcases Finset.mem_union.mp hh with hm | hf2
    · exact (Finset.mem_sdiff.mp hm).2 hf.1
    · exact hf.2 hf2
  have hey_notH : S.ey i ∉ S.H := by
    have hf := S.hey_F i
    rw [Finset.mem_sdiff] at hf
    intro hh
    rcases Finset.mem_union.mp hh with hm | hf2
    · exact (Finset.mem_sdiff.mp hm).2 hf.1
    · exact hf.2 hf2
  have hex_notCut : S.ex i ∉ cutEdges G U := fun hc => hex_notH (hcutH hc)
  have hey_notCut : S.ey i ∉ cutEdges G U := fun hc => hey_notH (hcutH hc)
  have hxi_U : S.x i ∈ U := by
    by_contra hnx
    apply hex_notCut
    rw [mem_cutEdges_iff, CrossesCut]
    rcases S.hex_ep i with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl ⟨hs ▸ hzi_U, hd ▸ hnx⟩
    · exact Or.inr ⟨hs ▸ hnx, hd ▸ hzi_U⟩
  have hyi_U : S.y i ∈ U := by
    by_contra hny
    apply hey_notCut
    rw [mem_cutEdges_iff, CrossesCut]
    rcases S.hey_ep i with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl ⟨hs ▸ hzi_U, hd ▸ hny⟩
    · exact Or.inr ⟨hs ▸ hny, hd ▸ hzi_U⟩
  let T₃ : Finset V := {S.z i, S.x i, S.y i}
  have hT₃_sub_U : T₃ ⊆ U := by
    intro v hv
    simp only [T₃, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hT₃_sub_C : T₃ ⊆ S.C i := by
    intro v hv
    simp only [T₃, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact S.hz_mem i
    · exact S.hx_mem i
    · exact S.hy_mem i
  have hT₃_card : T₃.card = 3 := by
    have h1 : S.z i ∉ ({S.x i, S.y i} : Finset V) := by simp [S.hzx_ne i, S.hzy_ne i]
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair (S.hxy_ne i)]
  have hU_ge3 : 3 ≤ U.card := hT₃_card ▸ Finset.card_le_card hT₃_sub_U
  have h5_or_7 : (cutEdges G U).card = 5 ∨ 7 ≤ (cutEdges G U).card := by
    by_cases hcycU : ContainsCycleIn G U
    · right
      have hge6 := hcyc6 U hcycU hcyc_compl
      rcases hodd_cut with ⟨k, hk⟩
      omega
    · have hne : U.Nonempty := ⟨S.z i, hzi_U⟩
      have hint_lt : (internalEdges G U).card < U.card := by
        by_contra hge
        exact hcycU (exists_short_closedTrailIn_of_card_le_internalEdges
          hloop hne (by omega)).choose_spec.2.2.2
      have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic U
      have hge5 : 5 ≤ (cutEdges G U).card := by omega
      rcases hodd_cut with ⟨k, hk⟩
      omega
  refine ⟨h5_or_7, fun hcut5 => ?_⟩
  have hnot_cycU : ¬ ContainsCycleIn G U := by
    intro hcycU
    have hge6 := hcyc6 U hcycU hcyc_compl
    omega
  have hint_lt : (internalEdges G U).card < U.card := by
    by_contra hge
    exact hnot_cycU (exists_short_closedTrailIn_of_card_le_internalEdges
      hloop ⟨S.z i, hzi_U⟩ (by omega)).choose_spec.2.2.2
  have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic U
  have hU_card3 : U.card = 3 ∧ (internalEdges G U).card = 2 := by omega
  have hU_eq_T₃ : U = T₃ :=
    (Finset.eq_of_subset_of_card_le hT₃_sub_U (by rw [hU_card3.1, hT₃_card])).symm
  have hU_sub_C : U ⊆ S.C i := hU_eq_T₃ ▸ hT₃_sub_C
  -- `{ex i, ey i} = internalEdges G U`, so `internalEdges G U ∩ F2 = ∅`
  have hexy_sub_int : ({S.ex i, S.ey i} : Finset E) ⊆ internalEdges G U := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rw [internalEdges, Finset.mem_filter]
    rcases he with rfl | rfl
    · refine ⟨Finset.mem_univ _, ?_⟩
      rcases S.hex_ep i with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact ⟨hs ▸ hzi_U, hd ▸ hxi_U⟩
      · exact ⟨hs ▸ hxi_U, hd ▸ hzi_U⟩
    · refine ⟨Finset.mem_univ _, ?_⟩
      rcases S.hey_ep i with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact ⟨hs ▸ hzi_U, hd ▸ hyi_U⟩
      · exact ⟨hs ▸ hyi_U, hd ▸ hzi_U⟩
  have hint_eq : internalEdges G U = {S.ex i, S.ey i} :=
    (Finset.eq_of_subset_of_card_le hexy_sub_int
      (by rw [hU_card3.2, Finset.card_pair (S.hexy_ne i)])).symm
  have hint_F2_zero : (internalEdges G U ∩ S.F2).card = 0 := by
    rw [hint_eq]
    have hemp : ({S.ex i, S.ey i} : Finset E) ∩ S.F2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with ⟨rfl | rfl, hf2⟩
      · exact (Finset.mem_sdiff.mp (S.hex_F i)).2 hf2
      · exact (Finset.mem_sdiff.mp (S.hey_F i)).2 hf2
    rw [hemp, Finset.card_empty]
  have hx_notZ : S.x i ∉ S.Z := fun hm => by
    have : S.x i ∈ U ∩ S.Z := Finset.mem_inter.mpr ⟨hxi_U, hm⟩
    rw [hUZ, Finset.mem_singleton] at this
    exact S.hzx_ne i this.symm
  have hy_notZ : S.y i ∉ S.Z := fun hm => by
    have : S.y i ∈ U ∩ S.Z := Finset.mem_inter.mpr ⟨hyi_U, hm⟩
    rw [hUZ, Finset.mem_singleton] at this
    exact S.hzy_ne i this.symm
  have hdeg_F2 := subgraph_degree_sum_eq_two_mul_internal_add_cut hloop S.F2 U
  rw [hint_F2_zero, mul_zero, zero_add] at hdeg_F2
  have h1 : S.z i ∉ ({S.x i, S.y i} : Finset V) := by simp [S.hzx_ne i, S.hzy_ne i]
  have hsum_T₃ : ∑ v ∈ U, (incidentEdges G v ∩ S.F2).card = 2 := by
    rw [hU_eq_T₃]
    dsimp only [T₃]
    rw [Finset.sum_insert h1, Finset.sum_pair (S.hxy_ne i),
        S.hF2_deg_z i, S.hF2_deg_out (S.x i) hx_notZ, S.hF2_deg_out (S.y i) hy_notZ]
    rfl
  have hcutF2_card : (cutEdges G U ∩ S.F2).card = 2 := hdeg_F2.symm.trans hsum_T₃
  have hcutF2_sub_intC : cutEdges G U ∩ S.F2 ⊆ internalEdges G (S.C i) := by
    intro e he
    rw [Finset.mem_inter, mem_cutEdges_iff] at he
    have heF : e ∈ S.F := S.hF2_sub he.2
    have hnc := cutEdges_inter_factor_eq_empty_of_mem_factorComponents G S.F (S.hC_mem i)
    have hnot_cutC : e ∉ cutEdges G (S.C i) := fun hc =>
      Finset.notMem_empty e (hnc ▸ Finset.mem_inter.mpr ⟨hc, heF⟩)
    rw [mem_cutEdges_iff, CrossesCut] at hnot_cutC
    rw [internalEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ e, ?_⟩
    rcases he.1 with ⟨hs, _⟩ | ⟨_, hd⟩
    · have hsC : G.src e ∈ S.C i := hU_sub_C hs
      exact ⟨hsC, by by_contra hnd; exact hnot_cutC (Or.inl ⟨hsC, hnd⟩)⟩
    · have hdC : G.dst e ∈ S.C i := hU_sub_C hd
      exact ⟨by by_contra hns; exact hnot_cutC (Or.inr ⟨hns, hdC⟩), hdC⟩
  exact ⟨hU_sub_C, hcutF2_card, hcutF2_sub_intC⟩

private lemma contradiction_of_same_side_five
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : OddFourSetup G)
    {i j : Fin 4} (hij : i ≠ j)
    {Ui Uj W : Finset V}
    (hunion : Ui ∪ Uj = W)
    (hUi_C : Ui ⊆ S.C i) (hUj_C : Uj ⊆ S.C j)
    (hUi_2 : (cutEdges G Ui ∩ S.F2).card = 2)
    (hUj_2 : (cutEdges G Uj ∩ S.F2).card = 2)
    (hUi_int : cutEdges G Ui ∩ S.F2 ⊆ internalEdges G (S.C i))
    (hUj_int : cutEdges G Uj ∩ S.F2 ⊆ internalEdges G (S.C j))
    (hW_2 : (cutEdges G W ∩ S.F2).card = 2) :
    False := by
  have hdisj_CiCj : Disjoint (S.C i) (S.C j) := S.disjoint_C hij
  have hsub_i : cutEdges G Ui ∩ S.F2 ⊆ cutEdges G W ∩ S.F2 := by
    intro e he
    have hint := hUi_int he
    rw [internalEdges, Finset.mem_filter] at hint
    rw [Finset.mem_inter, mem_cutEdges_iff] at he ⊢
    refine ⟨?_, he.2⟩
    rw [← hunion]
    rcases he.1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · refine Or.inl ⟨Finset.mem_union_left _ hs, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hd h1
      · exact Finset.disjoint_left.mp hdisj_CiCj hint.2.2 (hUj_C h2)
    · refine Or.inr ⟨fun hm => ?_, Finset.mem_union_left _ hd⟩
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hs h1
      · exact Finset.disjoint_left.mp hdisj_CiCj hint.2.1 (hUj_C h2)
  have hsub_j : cutEdges G Uj ∩ S.F2 ⊆ cutEdges G W ∩ S.F2 := by
    intro e he
    have hint := hUj_int he
    rw [internalEdges, Finset.mem_filter] at hint
    rw [Finset.mem_inter, mem_cutEdges_iff] at he ⊢
    refine ⟨?_, he.2⟩
    rw [← hunion]
    rcases he.1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · refine Or.inl ⟨Finset.mem_union_right _ hs, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact Finset.disjoint_left.mp hdisj_CiCj (hUi_C h1) hint.2.2
      · exact hd h2
    · refine Or.inr ⟨fun hm => ?_, Finset.mem_union_right _ hd⟩
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact Finset.disjoint_left.mp hdisj_CiCj (hUi_C h1) hint.2.1
      · exact hs h2
  have hdisj_ij : Disjoint (cutEdges G Ui ∩ S.F2) (cutEdges G Uj ∩ S.F2) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hi1 := hUi_int h1
    have hi2 := hUj_int h2
    rw [internalEdges, Finset.mem_filter] at hi1 hi2
    exact Finset.disjoint_left.mp hdisj_CiCj hi1.2.1 hi2.2.1
  have hle := Finset.card_le_card (Finset.union_subset hsub_i hsub_j)
  rw [Finset.card_union_of_disjoint hdisj_ij, hUi_2, hUj_2, hW_2] at hle
  omega

/-! ### Main Theorems: `ω(G) ≤ 4` & `r_f(G) ≤ 2` `5`-Flows and Minimal Counterexamples (`r_f ≥ 3`, `ω ≥ 6`) -/

/-- **Mazzuoccolo–Steffen `ω(G) ≤ 4` Theorem (*J. Graph Theory* 85 (2017), 363–371, Theorem 1.2)**:
every finite bridgeless loopless cubic multigraph `G` satisfying `IsCyclicallyKEdgeConnected G 6`
and `oddness G ≤ 4` admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hodd : oddness G ≤ 4) :
    HasNowhereZeroIntFlow G 5 := by
  classical
  rcases exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic hbr hcubic with ⟨F₀, hF₀⟩
  have hex_odd : ∃ k : ℕ, HasOddnessLe G k := ⟨oddComponentCount G F₀, F₀, hF₀, le_rfl⟩
  have hspec : HasOddnessLe G (oddness G) := by
    simp only [oddness, hex_odd, ↓reduceDIte]
    exact Nat.find_spec hex_odd
  rcases hspec with ⟨F, hF, hocc_le⟩
  have hle4 : oddComponentCount G F ≤ 4 := hocc_le.trans hodd
  rcases even_oddComponentCount_of_isLooplessCubic hcubic F with ⟨t, ht⟩
  by_cases hle2 : oddComponentCount G F ≤ 2
  · exact hasNowhereZeroIntFlow_five_of_isBridgeless_of_hasOddnessLe_two hbr hcubic ⟨F, hF, hle2⟩
  · have hocc4 : oddComponentCount G F = 4 := by omega
    by_contra hno5
    rcases exists_oddFourSetup hcubic hF hocc4 with ⟨S₀⟩
    rcases exists_dual_flowPartitions hcubic S₀ with
      ⟨S, B, B₀, ⟨hz0B, hz1B, hz2B, hz3B⟩, ⟨hz0B₀, hz1B₀, hz2B₀, hz3B₀⟩,
       hBM, hBF2, hB₀M, hB₀F2⟩
    have hZ_eq : S.Z = {S.z 0, S.z 1, S.z 2, S.z 3} := by
      ext v
      simp only [OddFourSetup.Z, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hne : ∀ i j : Fin 4, i ≠ j → S.z i ≠ S.z j :=
      fun _ _ h hEq => h (S.z_injective hEq)
    have hZB : S.Z ∩ B = {S.z 1, S.z 3} := by
      ext v; rw [hZ_eq]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hvB⟩
        · exact False.elim (hz0B hvB)
        · exact Or.inl rfl
        · exact False.elim (hz2B hvB)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hz1B⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hz3B⟩
    have hZnB : S.Z \ B = {S.z 0, S.z 2} := by
      ext v; rw [hZ_eq]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnvB⟩
        · exact Or.inl rfl
        · exact False.elim (hnvB hz1B)
        · exact Or.inr rfl
        · exact False.elim (hnvB hz3B)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hz0B⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hz2B⟩
    have hZB₀ : S.Z ∩ B₀ = {S.z 1, S.z 2} := by
      ext v; rw [hZ_eq]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hvB⟩
        · exact False.elim (hz0B₀ hvB)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hz3B₀ hvB)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hz1B₀⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hz2B₀⟩
    have hZnB₀ : S.Z \ B₀ = {S.z 0, S.z 3} := by
      ext v; rw [hZ_eq]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnvB⟩
        · exact Or.inl rfl
        · exact False.elim (hnvB hz1B₀)
        · exact False.elim (hnvB hz2B₀)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hz0B₀⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hz3B₀⟩
    have hZB_c : (S.Z ∩ B).card = 2 := by
      rw [hZB, Finset.card_pair (hne 1 3 (by decide))]
    have hZnB_c : (S.Z \ B).card = 2 := by
      rw [hZnB, Finset.card_pair (hne 0 2 (by decide))]
    have hZB₀_c : (S.Z ∩ B₀).card = 2 := by
      rw [hZB₀, Finset.card_pair (hne 1 2 (by decide))]
    have hZnB₀_c : (S.Z \ B₀).card = 2 := by
      rw [hZnB₀, Finset.card_pair (hne 0 3 (by decide))]
    rcases exists_bad_sixCut_of_not_fiveFlow hbr hcubic hcyc6 S hZB_c hZnB_c hBM hBF2 hno5 with
      ⟨X, hX_c6, _hX_M4, hX_F2, hX_subH, hXZ⟩
    rcases exists_bad_sixCut_of_not_fiveFlow hbr hcubic hcyc6 S hZB₀_c hZnB₀_c hB₀M hB₀F2 hno5 with
      ⟨X₀, hX₀_c6, _hX₀_M4, hX₀_F2, hX₀_subH, hX₀Z⟩
    rw [hZnB] at hXZ
    rw [hZnB₀] at hX₀Z
    have hX_F : (cutEdges G X ∩ S.F).card = 2 := by
      have heq : cutEdges G X ∩ S.F = cutEdges G X ∩ S.F2 := by
        ext e
        constructor
        · intro he
          rw [Finset.mem_inter] at he ⊢
          refine ⟨he.1, ?_⟩
          rcases Finset.mem_union.mp (hX_subH he.1) with hm | hf2
          · exact False.elim ((Finset.mem_sdiff.mp hm).2 he.2)
          · exact hf2
        · intro he
          rw [Finset.mem_inter] at he ⊢
          exact ⟨he.1, S.hF2_sub he.2⟩
      rw [heq, hX_F2]
    have hX₀_F : (cutEdges G X₀ ∩ S.F).card = 2 := by
      have heq : cutEdges G X₀ ∩ S.F = cutEdges G X₀ ∩ S.F2 := by
        ext e
        constructor
        · intro he
          rw [Finset.mem_inter] at he ⊢
          refine ⟨he.1, ?_⟩
          rcases Finset.mem_union.mp (hX₀_subH he.1) with hm | hf2
          · exact False.elim ((Finset.mem_sdiff.mp hm).2 he.2)
          · exact hf2
        · intro he
          rw [Finset.mem_inter] at he ⊢
          exact ⟨he.1, S.hF2_sub he.2⟩
      rw [heq, hX₀_F2]
    let U : Fin 4 → Finset V := quadSet X X₀
    have hdisj_U : ∀ i j : Fin 4, i ≠ j → Disjoint (U i) (U j) :=
      fun _ _ hij => disjoint_quadSet X X₀ hij
    have hzi_X : S.z 0 ∈ X ∧ S.z 1 ∉ X ∧ S.z 2 ∈ X ∧ S.z 3 ∉ X := by
      have h0 : S.z 0 ∈ X ∩ S.Z := hXZ ▸ by simp
      have h2 : S.z 2 ∈ X ∩ S.Z := hXZ ▸ by simp
      have h1 : S.z 1 ∉ X := fun hm => by
        have : S.z 1 ∈ ({S.z 0, S.z 2} : Finset V) :=
          hXZ ▸ Finset.mem_inter.mpr ⟨hm, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
        simp [hne 1 0 (by decide), hne 1 2 (by decide)] at this
      have h3 : S.z 3 ∉ X := fun hm => by
        have : S.z 3 ∈ ({S.z 0, S.z 2} : Finset V) :=
          hXZ ▸ Finset.mem_inter.mpr ⟨hm, Finset.mem_image_of_mem _ (Finset.mem_univ 3)⟩
        simp [hne 3 0 (by decide), hne 3 2 (by decide)] at this
      exact ⟨(Finset.mem_inter.mp h0).1, h1, (Finset.mem_inter.mp h2).1, h3⟩
    have hzi_X₀ : S.z 0 ∈ X₀ ∧ S.z 1 ∉ X₀ ∧ S.z 2 ∉ X₀ ∧ S.z 3 ∈ X₀ := by
      have h0 : S.z 0 ∈ X₀ ∩ S.Z := hX₀Z ▸ by simp
      have h3 : S.z 3 ∈ X₀ ∩ S.Z := hX₀Z ▸ by simp
      have h1 : S.z 1 ∉ X₀ := fun hm => by
        have : S.z 1 ∈ ({S.z 0, S.z 3} : Finset V) :=
          hX₀Z ▸ Finset.mem_inter.mpr ⟨hm, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
        simp [hne 1 0 (by decide), hne 1 3 (by decide)] at this
      have h2 : S.z 2 ∉ X₀ := fun hm => by
        have : S.z 2 ∈ ({S.z 0, S.z 3} : Finset V) :=
          hX₀Z ▸ Finset.mem_inter.mpr ⟨hm, Finset.mem_image_of_mem _ (Finset.mem_univ 2)⟩
        simp [hne 2 0 (by decide), hne 2 3 (by decide)] at this
      exact ⟨(Finset.mem_inter.mp h0).1, h1, h2, (Finset.mem_inter.mp h3).1⟩
    have hzi_U : ∀ i : Fin 4, S.z i ∈ U i := by
      intro i
      fin_cases i <;> dsimp [U, quadSet] <;> simp [hzi_X.1, hzi_X.2.1, hzi_X.2.2.1, hzi_X.2.2.2,
        hzi_X₀.1, hzi_X₀.2.1, hzi_X₀.2.2.1, hzi_X₀.2.2.2]
    have hUZ_single : ∀ i : Fin 4, U i ∩ S.Z = {S.z i} := by
      intro i
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvU, hvZ⟩
        rw [hZ_eq] at hvZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvZ
        rcases hvZ with rfl | rfl | rfl | rfl
        · by_contra h; exact Finset.disjoint_left.mp (hdisj_U i 0 (fun e => h (e ▸ rfl))) hvU (hzi_U 0)
        · by_contra h; exact Finset.disjoint_left.mp (hdisj_U i 1 (fun e => h (e ▸ rfl))) hvU (hzi_U 1)
        · by_contra h; exact Finset.disjoint_left.mp (hdisj_U i 2 (fun e => h (e ▸ rfl))) hvU (hzi_U 2)
        · by_contra h; exact Finset.disjoint_left.mp (hdisj_U i 3 (fun e => h (e ▸ rfl))) hvU (hzi_U 3)
      · rintro rfl
        exact ⟨hzi_U i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hcutU_subH : ∀ i : Fin 4, cutEdges G (U i) ⊆ S.H := fun i =>
      (cutEdges_quadSet_subset_union G X X₀ i).trans (Finset.union_subset hX_subH hX₀_subH)
    -- For every `i`, `univ \ U i` contains at least one odd circuit `S.C j` (`j ≠ i`)
    have hcyc_compl : ∀ i : Fin 4, ContainsCycleIn G (Finset.univ \ U i) := by
      intro i
      -- Among the `3` indices in `Finset.univ.erase i`, at least one crosses neither `X` nor `X₀`
      have hex_j : ∃ j : Fin 4, j ≠ i ∧
          cutEdges G X ∩ (internalEdges G (S.C j) ∩ S.F) = ∅ ∧
          cutEdges G X₀ ∩ (internalEdges G (S.C j) ∩ S.F) = ∅ := by
        by_contra hnone
        push Not at hnone
        have h3 : (Finset.univ.erase i).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        let crossX := (Finset.univ.erase i).filter
          (fun j => (cutEdges G X ∩ (internalEdges G (S.C j) ∩ S.F)).Nonempty)
        let crossX₀ := (Finset.univ.erase i).filter
          (fun j => (cutEdges G X₀ ∩ (internalEdges G (S.C j) ∩ S.F)).Nonempty)
        have hcov : Finset.univ.erase i ⊆ crossX ∪ crossX₀ := by
          intro j hj
          have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases hx : cutEdges G X ∩ (internalEdges G (S.C j) ∩ S.F) = ∅
          · have hx₀ := hnone j hj_ne hx
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hx₀⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hj, Finset.nonempty_iff_ne_empty.mpr hx⟩)
        have hcX : crossX.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h1 j₂ h2 => by
          by_contra hne_j
          exact at_most_one_circuit_crosses_two_F_cut hcubic S hX_F hne_j
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hcX₀ : crossX₀.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h1 j₂ h2 => by
          by_contra hne_j
          exact at_most_one_circuit_crosses_two_F_cut hcubic S hX₀_F hne_j
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hle2_cov : (Finset.univ.erase i).card ≤ crossX.card + crossX₀.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        omega
      rcases hex_j with ⟨j, hji, hnoX, hnoX₀⟩
      have hCj_Uj : S.C j ⊆ U j := by
        have hsX := circuit_subset_side_of_no_cross G S X j hnoX
        have hsX₀ := circuit_subset_side_of_no_cross G S X₀ j hnoX₀
        fin_cases j <;> dsimp [U, quadSet]
        · exact Finset.subset_inter (hsX.1 hzi_X.1) (hsX₀.1 hzi_X₀.1)
        · exact Finset.subset_inter (hsX.2 hzi_X.2.1) (hsX₀.2 hzi_X₀.2.1)
        · intro v hv
          exact Finset.mem_sdiff.mpr
            ⟨hsX.1 hzi_X.2.2.1 hv, (Finset.mem_sdiff.mp (hsX₀.2 hzi_X₀.2.2.1 hv)).2⟩
        · intro v hv
          exact Finset.mem_sdiff.mpr
            ⟨hsX₀.1 hzi_X₀.2.2.2 hv, (Finset.mem_sdiff.mp (hsX.2 hzi_X.2.2.2 hv)).2⟩
      have hUj_sub : U j ⊆ Finset.univ \ U i := by
        intro v hv
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ v, Finset.disjoint_left.mp (hdisj_U j i hji) hv⟩
      exact containsCycleIn_mono (hCj_Uj.trans hUj_sub)
        (containsCycleIn_of_mem_factorComponents_twoFactor hcubic.1 S.hF (S.hC_mem j))
    have hQ := fun i =>
      quadrant_five_or_seven_and_F2_pair hcubic hcyc6 S i
        (hUZ_single i) (hcutU_subH i) (hcyc_compl i)
    have hsum01 : (cutEdges G (U 0)).card + (cutEdges G (U 1)).card ≤ 12 := by
      have h := card_cutEdges_inter_compl_add_le G X X₀
      rw [hX_c6, hX₀_c6] at h
      exact h
    have hsum23 : (cutEdges G (U 2)).card + (cutEdges G (U 3)).card ≤ 12 := by
      have h := card_cutEdges_sdiff_add_le G X X₀
      rw [hX_c6, hX₀_c6] at h
      exact h
    have h01_five : (cutEdges G (U 0)).card = 5 ∨ (cutEdges G (U 1)).card = 5 := by
      rcases (hQ 0).1 with h0 | h0
      · exact Or.inl h0
      · rcases (hQ 1).1 with h1 | h1
        · exact Or.inr h1
        · omega
    have h23_five : (cutEdges G (U 2)).card = 5 ∨ (cutEdges G (U 3)).card = 5 := by
      rcases (hQ 2).1 with h2 | h2
      · exact Or.inl h2
      · rcases (hQ 3).1 with h3 | h3
        · exact Or.inr h3
        · omega
    have hXc_F2 : (cutEdges G (Finset.univ \ X) ∩ S.F2).card = 2 := by
      rw [cutEdges_compl_symm]; exact hX_F2
    have hX₀c_F2 : (cutEdges G (Finset.univ \ X₀) ∩ S.F2).card = 2 := by
      rw [cutEdges_compl_symm]; exact hX₀_F2
    rcases h01_five with h0 | h1 <;> rcases h23_five with h2 | h3
    · rcases (hQ 0).2 h0 with ⟨hC0, hF0, hI0⟩
      rcases (hQ 2).2 h2 with ⟨hC2, hF2, hI2⟩
      exact contradiction_of_same_side_five G S (i := 0) (j := 2) (by decide)
        (quadSet_union_02 X X₀) hC0 hC2 hF0 hF2 hI0 hI2 hX_F2
    · rcases (hQ 0).2 h0 with ⟨hC0, hF0, hI0⟩
      rcases (hQ 3).2 h3 with ⟨hC3, hF3, hI3⟩
      exact contradiction_of_same_side_five G S (i := 0) (j := 3) (by decide)
        (quadSet_union_03 X X₀) hC0 hC3 hF0 hF3 hI0 hI3 hX₀_F2
    · rcases (hQ 1).2 h1 with ⟨hC1, hF1, hI1⟩
      rcases (hQ 2).2 h2 with ⟨hC2, hF2, hI2⟩
      exact contradiction_of_same_side_five G S (i := 1) (j := 2) (by decide)
        (quadSet_union_12 X X₀) hC1 hC2 hF1 hF2 hI1 hI2 hX₀c_F2
    · rcases (hQ 1).2 h1 with ⟨hC1, hF1, hI1⟩
      rcases (hQ 3).2 h3 with ⟨hC3, hF3, hI3⟩
      exact contradiction_of_same_side_five G S (i := 1) (j := 3) (by decide)
        (quadSet_union_13 X X₀) hC1 hC3 hF1 hF3 hI1 hI3 hXc_F2

/-- **Unconditional `r_f(G) ≤ 2` Nowhere-Zero `5`-Flow Theorem on Cyclically `6`-Edge-Connected Cubic Graphs**:
combining `hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four` with our
low-flow-resistance collapse theorem `oddness_le_four_of_flowResistance_le_two` (`r_f(G) ≤ 2 ⟹ ω(G) ≤ 4`),
every finite bridgeless loopless cubic multigraph `G` with `IsCyclicallyKEdgeConnected G 6` and
`flowResistance G ≤ 2` admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_flowResistance_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf : flowResistance G ≤ 2) :
    HasNowhereZeroIntFlow G 5 :=
  hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four hbr hcubic hcyc6
    (oddness_le_four_of_flowResistance_le_two hcubic hrf)

/-- Every vertex-minimal bridgeless loopless cubic counterexample to Tutte's `5`-Flow Conjecture
satisfies `6 ≤ oddness G`. -/
theorem six_le_oddness_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    6 ≤ oddness G := by
  have hcyc6 := isCyclicallySixEdgeConnected_of_minimal_cubic_counterexample hmin
  rcases even_oddness_of_isLooplessCubic hmin.2.1 with ⟨k, hk⟩
  by_contra hlt6
  have hle4 : oddness G ≤ 4 := by omega
  exact hmin.2.2.1
    (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four
      hmin.1 hmin.2.1 hcyc6 hle4)

/-- Every vertex-minimal bridgeless loopless cubic counterexample to Tutte's `5`-Flow Conjecture
satisfies `3 ≤ flowResistance G`. -/
theorem three_le_flowResistance_of_minimal_cubic_counterexample
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hmin : IsMinimalCubicFiveFlowCounterexample G) :
    3 ≤ flowResistance G := by
  have hcyc6 := isCyclicallySixEdgeConnected_of_minimal_cubic_counterexample hmin
  by_contra hlt3
  have hle2 : flowResistance G ≤ 2 := by omega
  exact hmin.2.2.1
    (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_flowResistance_le_two
      hmin.1 hmin.2.1 hcyc6 hle2)

/-- **Cyclically `6`-Edge-Connected, Girth-`≥ 6`, `r_f ≥ 3`, `ω ≥ 6` Snark Equivalence of Tutte's `5`-Flow Conjecture**:
every finite bridgeless loopless cubic multigraph admits a nowhere-zero integer `5`-flow **if and
only if** every finite **cyclically `6`-edge-connected**, girth-`≥ 6`, quasi-`4`-edge-connected
strict snark `G` with `3 ≤ flowResistance G`, `4 ≤ weakOddness G`, and `6 ≤ oddness G` admits a
nowhere-zero integer `5`-flow. -/
theorem bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_oddnessSix_resistanceThree_snark_fiveFlow :
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsBridgeless G → IsLooplessCubic G → HasNowhereZeroIntFlow G 5) ↔
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : OrientedGraph V E),
      IsStrictSnark G →
      IsCyclicallyKEdgeConnected G 6 →
      HasGirthAtLeast G 6 →
      (∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1) →
      3 ≤ flowResistance G →
      4 ≤ weakOddness G →
      6 ≤ oddness G →
      HasNowhereZeroIntFlow G 5) := by
  constructor
  · intro hall V E _ _ _ _ G hsnark hcyc6 hgirth6 hquasi4 hrf3 hwo4 ho6
    exact (bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_girthSix_snark_fiveFlow.mp hall)
      V E G hsnark hcyc6 hgirth6 hquasi4 (by omega) hwo4 (by omega)
  · intro hsnark_flow
    rw [bridgeless_cubic_fiveFlow_iff_cyclicallySixConnected_girthSix_snark_fiveFlow]
    intro V E _ _ _ _ G hstrict hcyc6 hgirth6 hquasi4 _hrf2 hwo4 _ho4
    have hbr : IsBridgeless G := by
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
      have hge3 := hstrict.2.1 S hS_ne hSc_ne
      rcases Finset.exists_mem_ne (by omega : 1 < (cutEdges G S).card) e₀ with ⟨e', he', hne⟩
      exact ⟨e', hne, (mem_cutEdges_iff G S e').mp he'⟩
    by_cases hodd_le4 : oddness G ≤ 4
    · exact hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four
        hbr hstrict.1 hcyc6 hodd_le4
    · have ho6 : 6 ≤ oddness G := by
        rcases even_oddness_of_isLooplessCubic hstrict.1 with ⟨k, hk⟩
        omega
      have hrf3 : 3 ≤ flowResistance G := by
        by_contra hlt3
        have := oddness_le_four_of_flowResistance_le_two hstrict.1 (by omega)
        omega
      exact hsnark_flow V E G hstrict hcyc6 hgirth6 hquasi4 hrf3 hwo4 ho6

end TruthMines.TutteFiveFlowConjecture
