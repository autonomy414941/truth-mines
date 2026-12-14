import Mathlib.Combinatorics.SimpleGraph.Tutte
import TruthMines.TutteFiveFlowConjecture.CubicCutParity

/-!
# Petersen's 1891 Perfect Matching and `2`-Factor Theorem on Bridgeless Cubic Multigraphs

Formalizes **Petersen's Theorem** (J. Petersen, *Die Theorie der regulären graphs*, *Acta Math.*
**15** (1891), 193–220) for finite bridgeless loopless cubic multigraphs:
- `exists_isOneFactor_of_isBridgeless_of_isLooplessCubic`: every finite bridgeless loopless cubic
  multigraph admits a `1`-factor (`IsOneFactor G M`);
- `exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic`: every finite bridgeless loopless cubic
  multigraph admits a `2`-factor (`IsTwoFactor G F`);
- `weakOddness_le_oddness_of_isBridgeless_of_isLooplessCubic`: consequently `weakOddness G ≤ oddness G`
  holds unconditionally on every finite bridgeless loopless cubic multigraph.

The proof combines our cubic handshaking cut-parity `3`-cut lower bound on odd vertex sets
(`three_le_cutEdges_of_odd_card_of_isBridgeless_of_isLooplessCubic`) with Tutte's `1`-factor
theorem (`SimpleGraph.tutte`) on the underlying simple graph and lifts the resulting simple-graph
perfect matching back to the multigraph via the mate involution.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Underlying undirected `SimpleGraph V` of a loopless oriented multigraph `G`. -/
def underlyingSimpleGraph {V E : Type} (G : OrientedGraph V E)
    (hloop : ∀ e : E, G.src e ≠ G.dst e) : SimpleGraph V where
  Adj x y := ∃ e : E, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun x ⟨e, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hloop e (h1.trans h2.symm)⟩

/-- **Petersen's `1`-Factor Theorem (1891)**:
every finite bridgeless loopless cubic multigraph `G` admits a `1`-factor (`IsOneFactor G M`). -/
theorem exists_isOneFactor_of_isBridgeless_of_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G) :
    ∃ M : Finset E, IsOneFactor G M := by
  classical
  let SG : SimpleGraph V := underlyingSimpleGraph G hcubic.1
  -- Step 1: Verify Tutte's condition `∀ u : Set V, ¬ SG.IsTutteViolator u`
  have hno_viol : ∀ u : Set V, ¬ SG.IsTutteViolator u := by
    intro u hviol
    rw [SimpleGraph.IsTutteViolator] at hviol
    let SubU : SG.Subgraph := (⊤ : SG.Subgraph).deleteVerts u
    let H := SubU.coe
    have hSubU_verts : ∀ x : V, x ∈ SubU.verts ↔ x ∉ u := by
      intro x
      simp [SubU]
    let U : Finset V := u.toFinset
    have hu_ncard : u.ncard = U.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let OddC : Finset H.ConnectedComponent := H.oddComponents.toFinset
    have hodd_ncard : H.oddComponents.ncard = OddC.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    -- Map each component `K : H.ConnectedComponent` to its vertex Finset in `V`
    let compVerts : H.ConnectedComponent → Finset V :=
      fun K => K.supp.toFinset.image Subtype.val
    have hcomp_card : ∀ K : H.ConnectedComponent, (compVerts K).card = K.supp.ncard := by
      intro K
      dsimp [compVerts]
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Set.ncard_eq_toFinset_card']
    have hcomp_notMem_u : ∀ (K : H.ConnectedComponent) {x : V}, x ∈ compVerts K → x ∉ u := by
      intro K x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact (hSubU_verts a.1).mp a.2
    -- Every `e ∈ cutEdges G (compVerts K)` has one endpoint in `compVerts K` and the other in `U`!
    have hcut_endpoints :
        ∀ (K : H.ConnectedComponent) {e : E}, e ∈ cutEdges G (compVerts K) →
          (G.src e ∈ compVerts K ∧ G.dst e ∈ U) ∨ (G.dst e ∈ compVerts K ∧ G.src e ∈ U) := by
      intro K e he
      have hcross := (mem_cutEdges_iff G (compVerts K) e).mp he
      rcases hcross with ⟨hsK, hd_notK⟩ | ⟨hs_notK, hdK⟩
      · refine Or.inl ⟨hsK, ?_⟩
        rw [Set.mem_toFinset]
        by_contra hd_not_u
        rcases Finset.mem_image.mp hsK with ⟨a, ha_supp, hsa⟩
        rw [Set.mem_toFinset] at ha_supp
        let b : SubU.verts := ⟨G.dst e, (hSubU_verts (G.dst e)).mpr hd_not_u⟩
        have hadjH : H.Adj a b := by
          simp only [H, SubU, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, SimpleGraph.Subgraph.top_adj, true_and]
          exact ⟨(hSubU_verts a.1).mp a.2, hd_not_u, ⟨e, Or.inl ⟨hsa.symm, rfl⟩⟩⟩
        have hb_supp : b ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha_supp ⊢
          rw [← ha_supp]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjH.symm.reachable
        exact hd_notK (Finset.mem_image.mpr ⟨b, Set.mem_toFinset.mpr hb_supp, rfl⟩)
      · refine Or.inr ⟨hdK, ?_⟩
        rw [Set.mem_toFinset]
        by_contra hs_not_u
        rcases Finset.mem_image.mp hdK with ⟨b, hb_supp, hdb⟩
        rw [Set.mem_toFinset] at hb_supp
        let a : SubU.verts := ⟨G.src e, (hSubU_verts (G.src e)).mpr hs_not_u⟩
        have hadjH : H.Adj a b := by
          simp only [H, SubU, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, SimpleGraph.Subgraph.top_adj, true_and]
          exact ⟨hs_not_u, (hSubU_verts b.1).mp b.2, ⟨e, Or.inl ⟨rfl, hdb.symm⟩⟩⟩
        have ha_supp : a ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hb_supp ⊢
          rw [← hb_supp]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
        exact hs_notK (Finset.mem_image.mpr ⟨a, Set.mem_toFinset.mpr ha_supp, rfl⟩)
    -- Pairwise disjointness of `cutEdges G (compVerts K)` across distinct components `K₁ ≠ K₂`
    have hdisj_cuts :
        ∀ K₁ ∈ OddC, ∀ K₂ ∈ OddC, K₁ ≠ K₂ →
          Disjoint (cutEdges G (compVerts K₁)) (cutEdges G (compVerts K₂)) := by
      intro K₁ _ K₂ _ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hep1 := hcut_endpoints K₁ he1
      have hep2 := hcut_endpoints K₂ he2
      have hcommon : ∃ x : V, x ∈ compVerts K₁ ∧ x ∈ compVerts K₂ := by
        rcases hep1 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;> rcases hep2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
        · exact ⟨G.src e, hs1, hs2⟩
        · exact False.elim ((hcomp_notMem_u K₂ hd2) (Set.mem_toFinset.mp hd1))
        · exact False.elim ((hcomp_notMem_u K₁ hd1) (Set.mem_toFinset.mp hd2))
        · exact ⟨G.dst e, hd1, hd2⟩
      rcases hcommon with ⟨x, hx1, hx2⟩
      rcases Finset.mem_image.mp hx1 with ⟨a₁, ha1, hxa1⟩
      rcases Finset.mem_image.mp hx2 with ⟨a₂, ha2, hxa2⟩
      have ha_eq : a₁ = a₂ := Subtype.ext (hxa1.trans hxa2.symm)
      rw [Set.mem_toFinset] at ha1 ha2
      rw [ha_eq] at ha1
      exact Set.disjoint_left.mp
        (SimpleGraph.pairwise_disjoint_supp_connectedComponent H hne) ha1 ha2
    -- Every edge in `OddC.biUnion (fun K => cutEdges G (compVerts K))` is incident to `U`
    have hsub_incU :
        OddC.biUnion (fun K => cutEdges G (compVerts K)) ⊆ U.biUnion (incidentEdges G) := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨K, _, heK⟩
      rcases hcut_endpoints K heK with ⟨_, hdU⟩ | ⟨_, hsU⟩
      · exact Finset.mem_biUnion.mpr
          ⟨G.dst e, hdU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
      · exact Finset.mem_biUnion.mpr
          ⟨G.src e, hsU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
    -- Each `K ∈ OddC` has `Odd (compVerts K).card`, hence `3 ≤ (cutEdges G (compVerts K)).card`
    have h3_each : ∀ K ∈ OddC, 3 ≤ (cutEdges G (compVerts K)).card := by
      intro K hK
      have hoddK : Odd K.supp.ncard := by
        have hm : K ∈ H.oddComponents := Set.mem_toFinset.mp hK
        exact hm
      rw [← hcomp_card K] at hoddK
      exact three_le_cutEdges_of_odd_card_of_isBridgeless_of_isLooplessCubic hbr hcubic hoddK
    have hlow :
        3 * OddC.card ≤ (OddC.biUnion (fun K => cutEdges G (compVerts K))).card := by
      rw [Finset.card_biUnion hdisj_cuts]
      have := Finset.card_nsmul_le_sum OddC _ 3 h3_each
      simpa [smul_eq_mul, mul_comm] using this
    have hhigh : (U.biUnion (incidentEdges G)).card ≤ 3 * U.card := by
      refine (Finset.card_biUnion_le).trans ?_
      have hconst : ∀ v ∈ U, (incidentEdges G v).card = 3 := fun v _ =>
        card_incidentEdges_of_isLooplessCubic hcubic v
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hmid := Finset.card_le_card hsub_incU
    rw [hu_ncard, hodd_ncard] at hviol
    omega
  -- Step 2: Apply Tutte's theorem on `SG` and lift the perfect matching to `M_E : Finset E`
  obtain ⟨M, hM⟩ := SG.tutte.mpr hno_viol
  have hM_uniq : ∀ v : V, ∃! w : V, M.Adj v w :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate : V → V := fun v => Classical.choose (hM_uniq v)
  have hmate_adj : ∀ v : V, M.Adj v (mate v) := fun v => (Classical.choose_spec (hM_uniq v)).1
  have hmate_uniq : ∀ (v w : V), M.Adj v w → w = mate v :=
    fun v w h => (Classical.choose_spec (hM_uniq v)).2 w h
  have hmate_inv : ∀ v : V, mate (mate v) = v := fun v =>
    (hmate_uniq (mate v) v (hmate_adj v).symm).symm
  let pairs : Finset (Sym2 V) := Finset.univ.image (fun v : V => s(v, mate v))
  have hex_edge : ∀ p : {q : Sym2 V // q ∈ pairs}, ∃ e : E, s(G.src e, G.dst e) = p.1 := by
    intro p
    rcases Finset.mem_image.mp p.2 with ⟨v, _, hp_eq⟩
    have hadjSG : SG.Adj v (mate v) := M.adj_sub (hmate_adj v)
    rcases hadjSG with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, by rw [← hp_eq, h1, h2]⟩
    · exact ⟨e, by rw [← hp_eq, h1, h2, Sym2.eq_swap]⟩
  let pickEdge : {q : Sym2 V // q ∈ pairs} → E := fun p => Classical.choose (hex_edge p)
  have hpick_spec : ∀ p : {q : Sym2 V // q ∈ pairs}, s(G.src (pickEdge p), G.dst (pickEdge p)) = p.1 :=
    fun p => Classical.choose_spec (hex_edge p)
  let M_E : Finset E := Finset.univ.image pickEdge
  refine ⟨M_E, fun v => ?_⟩
  let pv : {q : Sym2 V // q ∈ pairs} :=
    ⟨s(v, mate v), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hsingle : incidentEdges G v ∩ M_E = {pickEdge pv} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hinc, heM⟩
      rcases Finset.mem_image.mp heM with ⟨q, _, rfl⟩
      have hv_in_q : v ∈ q.1 := by
        rw [← hpick_spec q, Sym2.mem_iff]
        rw [incidentEdges, Finset.mem_filter] at hinc
        rcases hinc.2 with h1 | h2
        · exact Or.inr h1.symm
        · exact Or.inl h2.symm
      rcases Finset.mem_image.mp q.2 with ⟨u, _, hqu⟩
      rw [← hqu, Sym2.mem_iff] at hv_in_q
      have hqp : q = pv := by
        apply Subtype.ext
        dsimp [pv]
        rw [← hqu]
        rcases hv_in_q with rfl | rfl
        · rfl
        · rw [hmate_inv u, Sym2.eq_swap]
      rw [hqp]
    · rintro rfl
      refine ⟨?_, Finset.mem_image.mpr ⟨pv, Finset.mem_univ pv, rfl⟩⟩
      rw [incidentEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hv_mem : v ∈ s(G.src (pickEdge pv), G.dst (pickEdge pv)) := by
        rw [hpick_spec pv]; exact Sym2.mem_mk_left v (mate v)
      rcases Sym2.mem_iff.mp hv_mem with h1 | h2
      · exact Or.inr h1.symm
      · exact Or.inl h2.symm
  rw [hsingle, Finset.card_singleton]

/-- **Petersen's `2`-Factor Theorem (1891)**:
every finite bridgeless loopless cubic multigraph `G` admits a `2`-factor (`IsTwoFactor G F`). -/
theorem exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G) :
    ∃ F : Finset E, IsTwoFactor G F := by
  rcases exists_isOneFactor_of_isBridgeless_of_isLooplessCubic hbr hcubic with ⟨M, hM⟩
  exact ⟨Finset.univ \ M, isTwoFactor_compl_of_isOneFactor hcubic hM⟩

/-- On every finite bridgeless loopless cubic multigraph `G`, weak oddness is bounded above by
oddness (`weakOddness G ≤ oddness G`) unconditionally, validating the domination hypothesis
`τ₁(G) ≤ τ₂(G)` of Fiol–Mazzuoccolo–Steffen Problem 5.9 on all bridgeless cubic graphs. -/
theorem weakOddness_le_oddness_of_isBridgeless_of_isLooplessCubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G) :
    weakOddness G ≤ oddness G := by
  have hex : ∃ F : Finset E, IsTwoFactor G F :=
    exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic hbr hcubic
  have hex_odd : ∃ k : ℕ, HasOddnessLe G k := by
    rcases hex with ⟨F, hF⟩
    exact ⟨oddComponentCount G F, F, hF, le_rfl⟩
  classical
  have hodd_def : oddness G = Nat.find hex_odd := by
    unfold oddness
    split_ifs
    rfl
  rw [hodd_def]
  rcases Nat.find_spec hex_odd with ⟨F, hF, hFle⟩
  exact weakOddness_le_of_hasWeakOddnessLe ⟨F, isEvenFactor_of_isTwoFactor hF, hFle⟩

end TruthMines.TutteFiveFlowConjecture
