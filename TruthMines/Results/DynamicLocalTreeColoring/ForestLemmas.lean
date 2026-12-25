module

public import TruthMines.Results.DynamicLocalTreeColoring.Statement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Forest Modification, Locality Stability, Completion, and `T = n` Satisfiability Lemmas

Establishes:
1. Adding an edge `{u, w}` between unreachable active vertices preserves acyclicity, and
   conversely any acyclic edge addition connects previously unreachable vertices.
2. Locality stability (`NeighborhoodUnchanged`) under `addVertex` and `addEdge`.
3. `exists_tree_completionImpl`: every incremental forest history (`n > 0`) completes to a
   single connected `n`-vertex unrooted tree.
4. `nonempty_dynamicLocalThreeColorAlg_selfImpl`: component-flip 2-coloring algorithm at `T = n`.
-/

@[expose] public section

namespace TruthMines.Results.DynamicLocalTreeColoring

private lemma singleEdge_adj_iff_sym2 {n : ℕ} {u w a b : Fin n} (hne : u ≠ w) :
    (singleEdgeGraph u w hne).Adj a b ↔ s(a, b) = s(u, w) := by
  simp only [singleEdgeGraph, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]

private lemma mem_edgeSet_of_sup_not_eq {n : ℕ} {G : SimpleGraph (Fin n)} {u w : Fin n}
    (hne : u ≠ w) {e : Sym2 (Fin n)}
    (he : e ∈ (G ⊔ singleEdgeGraph u w hne).edgeSet) (hne_e : e ≠ s(u, w)) :
    e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    change (G ⊔ singleEdgeGraph u w hne).Adj a b at he
    rcases he with hG | hE
    · exact hG
    · exact False.elim (hne_e ((singleEdge_adj_iff_sym2 hne).mp hE))

private lemma walk_edges_in_base {n : ℕ} {G : SimpleGraph (Fin n)} {u w a b : Fin n}
    (hne : u ≠ w) (p : (G ⊔ singleEdgeGraph u w hne).Walk a b)
    (hnot : s(u, w) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := by
  intro e he
  have hmem : e ∈ (G ⊔ singleEdgeGraph u w hne).edgeSet := p.edges_subset_edgeSet he
  have hne_e : e ≠ s(u, w) := fun h => hnot (h ▸ he)
  exact mem_edgeSet_of_sup_not_eq hne hmem hne_e

private lemma reachable_endpoints_of_nodup_mem_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    {u w : Fin n} (hne : u ≠ w) :
    ∀ {a b : Fin n} (p : (G ⊔ singleEdgeGraph u w hne).Walk a b),
      p.edges.Nodup → s(u, w) ∈ p.edges →
      (G.Reachable a u ∧ G.Reachable w b) ∨ (G.Reachable a w ∧ G.Reachable u b)
  | _, _, .nil, _, hmem => by simp at hmem
  | a, b, .cons (v := x) hadj q, hnodup, hmem => by
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot_head, hnodup_q⟩
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · have hnot_uw : s(u, w) ∉ q.edges := hhead ▸ hnot_head
      have hxb : G.Reachable x b := ⟨q.transfer G (walk_edges_in_base hne q hnot_uw)⟩
      have hpair : (u = a ∧ w = x) ∨ (u = x ∧ w = a) := by
        simpa [Sym2.eq, Sym2.rel_iff'] using hhead
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hxb⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hxb⟩
    · have hne_ax : s(a, x) ≠ s(u, w) := fun h => hnot_head (h ▸ htail)
      have hax_G : G.Adj a x := by
        rcases hadj with hG | hE
        · exact hG
        · exact False.elim (hne_ax ((singleEdge_adj_iff_sym2 hne).mp hE))
      rcases reachable_endpoints_of_nodup_mem_edge hne q hnodup_q htail with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(SimpleGraph.Adj.reachable hax_G).trans h1, h2⟩
      · exact Or.inr ⟨(SimpleGraph.Adj.reachable hax_G).trans h1, h2⟩

/-- Adding a single edge `{u, w}` between unreachable vertices of an acyclic graph preserves
acyclicity. -/
theorem sup_singleEdgeGraph_isAcyclic {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsAcyclic) {u w : Fin n} (hne : u ≠ w) (hreach : ¬ G.Reachable u w) :
    (G ⊔ singleEdgeGraph u w hne).IsAcyclic := by
  intro v c hc
  by_cases hmem : s(u, w) ∈ c.edges
  · rcases reachable_endpoints_of_nodup_mem_edge hne c hc.edges_nodup hmem with
      ⟨hvu, hwv⟩ | ⟨hvw, huv⟩
    · exact hreach (hvu.symm.trans hwv.symm)
    · exact hreach (huv.trans hvw)
  · exact hG (c.transfer G (walk_edges_in_base hne c hmem))
      (hc.transfer (walk_edges_in_base hne c hmem))

/-- Construct a valid `ForestStep.addEdge` whenever `u, w ∈ S.verts` are not reachable from
each other in `S.graph`. -/
def addEdgeOfNotReach {n : ℕ} (S : DynamicForestState n) {u w : Fin n}
    (hu : u ∈ S.verts) (hw : w ∈ S.verts) (hreach : ¬ S.graph.Reachable u w) :
    ForestStep S :=
  have hne : u ≠ w := fun h => hreach (h ▸ SimpleGraph.Reachable.refl u)
  have hadj : ¬ S.graph.Adj u w := fun h => hreach h.reachable
  .addEdge u w hu hw hne hadj (sup_singleEdgeGraph_isAcyclic S.acyclic hne hreach)

/-- Conversely, if `(G ⊔ singleEdgeGraph u w hne)` is acyclic and `¬ G.Adj u w`, then `u` and
`w` were unreachable in `G`. -/
theorem not_reachable_of_sup_singleEdge_isAcyclic {n : ℕ} {G : SimpleGraph (Fin n)}
    {u w : Fin n} (hne : u ≠ w) (hadj : ¬ G.Adj u w)
    (hacyc : (G ⊔ singleEdgeGraph u w hne).IsAcyclic) :
    ¬ G.Reachable w u := by
  rintro ⟨p⟩
  let q := p.bypass
  have hq_path : q.IsPath := p.bypass_isPath
  let G' := G ⊔ singleEdgeGraph u w hne
  let q' : G'.Walk w u := q.map (SimpleGraph.Hom.ofLE le_sup_left)
  have hq'_path : q'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simpa [q'] using hq_path.support_nodup
  have hnot_edge : s(u, w) ∉ q'.edges := by
    rw [SimpleGraph.Walk.edges_map]
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e, he, he_eq⟩
    have heG : e ∈ G.edgeSet := q.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b =>
      have hsym : s(a, b) = s(u, w) := by simpa using he_eq
      rcases (Sym2.eq_iff.mp hsym) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj heG
      · exact hadj (G.symm.symm _ _ heG)
  have hadj' : G'.Adj u w := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hcyc : (SimpleGraph.Walk.cons hadj' q').IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff q' hadj').mpr ⟨hq'_path, hnot_edge⟩
  exact hacyc _ hcyc

private lemma exists_short_walk_of_mem_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    {u w : Fin n} (hne : u ≠ w) :
    ∀ {a b : Fin n} (p : (G ⊔ singleEdgeGraph u w hne).Walk a b),
      s(u, w) ∈ p.edges →
      (∃ q : G.Walk a u, q.length < p.length) ∨ (∃ q : G.Walk a w, q.length < p.length)
  | _, _, .nil, hmem => by simp at hmem
  | a, b, .cons (v := x) hadj r, hmem => by
    rcases hadj with hG | hE
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · rcases Sym2.eq_iff.mp hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨.nil, by simp⟩
        · exact Or.inr ⟨.nil, by simp⟩
      · rcases exists_short_walk_of_mem_edge hne r htail with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact Or.inl ⟨.cons hG q, by simpa using Nat.succ_lt_succ hq⟩
        · exact Or.inr ⟨.cons hG q, by simpa using Nat.succ_lt_succ hq⟩
    · rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, by simp⟩
      · exact Or.inr ⟨.nil, by simp⟩

/-- Adding an edge `{u, w}` leaves the radius-`T` neighborhood of `v ∈ S.verts` unchanged
whenever `v` is not within distance `T` of `u` or `w` in `S`. -/
theorem neighborhoodUnchanged_addEdge {n : ℕ} (S : DynamicForestState n) (T : ℕ)
    {u w : Fin n} (hu : u ∈ S.verts) (hw : w ∈ S.verts) (hne : u ≠ w)
    (hadj : ¬ S.graph.Adj u w) (hacyc : (S.graph ⊔ singleEdgeGraph u w hne).IsAcyclic)
    {v : Fin n} (hv : v ∈ S.verts)
    (hvu : ¬ WithinDist S T v u) (hvw : ¬ WithinDist S T v w) :
    NeighborhoodUnchanged T S (ForestStep.addEdge u w hu hw hne hadj hacyc).apply v := by
  dsimp [NeighborhoodUnchanged, WithinDist, ForestStep.apply]
  refine ⟨hv, hv, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨_, hx, p, hp⟩
      refine ⟨hv, hx, p.map (SimpleGraph.Hom.ofLE le_sup_left), ?_⟩
      rw [SimpleGraph.Walk.length_map]
      exact hp
    · rintro ⟨_, hx, p, hp⟩
      have hnot : s(u, w) ∉ p.edges := by
        intro hmem
        rcases exists_short_walk_of_mem_edge hne p hmem with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact hvu ⟨hv, hu, q, Nat.le_of_lt (lt_of_lt_of_le hq hp)⟩
        · exact hvw ⟨hv, hw, q, Nat.le_of_lt (lt_of_lt_of_le hq hp)⟩
      refine ⟨hv, hx, p.transfer S.graph (walk_edges_in_base hne p hnot), ?_⟩
      rw [SimpleGraph.Walk.length_transfer]
      exact hp
  · intro x y hx hy
    constructor
    · intro hxy
      exact Or.inl hxy
    · intro hxy
      rcases hxy with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hG
      · exact False.elim (hvu hx)
      · exact False.elim (hvw hx)

private lemma isPrefixOf_trans {n : ℕ} {P Q R : ForestHistory n}
    (h1 : P.IsPrefixOf Q) (h2 : Q.IsPrefixOf R) : P.IsPrefixOf R := by
  induction h2 with
  | refl => exact h1
  | step s _ ih => exact .step s ih

private lemma activate_remaining_vertices {n : ℕ} :
    ∀ (k : ℕ) (P : ForestHistory n),
      (Finset.univ \ P.state.verts).card = k →
      ∃ Q : ForestHistory n, P.IsPrefixOf Q ∧ Q.state.verts = Finset.univ
  | 0, P, hk => by
    refine ⟨P, .refl, ?_⟩
    apply Finset.eq_univ_of_forall
    intro v
    by_contra hv
    have hmem : v ∈ Finset.univ \ P.state.verts :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    have hpos : 0 < (Finset.univ \ P.state.verts).card := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | k + 1, P, hk => by
    have hne : (Finset.univ \ P.state.verts).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨v, hv_mem⟩
    have hv : v ∉ P.state.verts := (Finset.mem_sdiff.mp hv_mem).2
    let P' := P.snoc (.addVertex v hv)
    have hcard : (Finset.univ \ P'.state.verts).card = k := by
      have hsub : Finset.univ \ P'.state.verts = (Finset.univ \ P.state.verts).erase v := by
        ext x
        simp [P', ForestHistory.snoc, ForestStep.apply]
      rw [hsub, Finset.card_erase_of_mem hv_mem, hk]
      rfl
    rcases activate_remaining_vertices k P' hcard with ⟨Q, hP'Q, hQ⟩
    exact ⟨Q, isPrefixOf_trans (.step (.addVertex v hv) .refl) hP'Q, hQ⟩

private noncomputable def unreachedSet {n : ℕ} (v₀ : Fin n) (S : DynamicForestState n) :
    Finset (Fin n) :=
  letI := Classical.decPred (fun w : Fin n => S.graph.Reachable v₀ w)
  Finset.univ.filter (fun w => ¬ S.graph.Reachable v₀ w)

private lemma mem_unreachedSet {n : ℕ} {v₀ w : Fin n} {S : DynamicForestState n} :
    w ∈ unreachedSet v₀ S ↔ ¬ S.graph.Reachable v₀ w := by
  simp [unreachedSet]

private lemma connect_remaining_components {n : ℕ} (v₀ : Fin n) :
    ∀ (k : ℕ) (P : ForestHistory n),
      P.state.verts = Finset.univ →
      (unreachedSet v₀ P.state).card ≤ k →
      ∃ Q : ForestHistory n, P.IsPrefixOf Q ∧ Q.SpansUnrootedTree
  | 0, P, hverts, hk => by
    refine ⟨P, .refl, hverts, ?_, P.state.acyclic⟩
    have : Nonempty (Fin n) := ⟨v₀⟩
    refine SimpleGraph.Connected.mk (fun a b => ?_)
    have ha : P.state.graph.Reachable v₀ a := by
      by_contra hna
      have hpos : 0 < (unreachedSet v₀ P.state).card :=
        Finset.card_pos.mpr ⟨a, mem_unreachedSet.mpr hna⟩
      omega
    have hb : P.state.graph.Reachable v₀ b := by
      by_contra hnb
      have hpos : 0 < (unreachedSet v₀ P.state).card :=
        Finset.card_pos.mpr ⟨b, mem_unreachedSet.mpr hnb⟩
      omega
    exact ha.symm.trans hb
  | k + 1, P, hverts, hk => by
    by_cases hzero : (unreachedSet v₀ P.state).card = 0
    · exact connect_remaining_components v₀ 0 P hverts (by omega)
    · have hne : (unreachedSet v₀ P.state).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      rcases hne with ⟨w, hw_mem⟩
      have hnot : ¬ P.state.graph.Reachable v₀ w := mem_unreachedSet.mp hw_mem
      have hv₀_in : v₀ ∈ P.state.verts := hverts ▸ Finset.mem_univ v₀
      have hw_in : w ∈ P.state.verts := hverts ▸ Finset.mem_univ w
      let s := addEdgeOfNotReach P.state hv₀_in hw_in hnot
      let P' := P.snoc s
      have hverts' : P'.state.verts = Finset.univ := hverts
      have hssub : unreachedSet v₀ P'.state ⊂ unreachedSet v₀ P.state := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨w, hw_mem, ?_⟩
          rw [mem_unreachedSet, not_not]
          have hadj' : P'.state.graph.Adj v₀ w := Or.inr (Or.inl ⟨rfl, rfl⟩)
          exact hadj'.reachable
        · intro x hx
          rw [mem_unreachedSet] at hx ⊢
          intro hreach
          exact hx (hreach.mono le_sup_left)
      have hlt : (unreachedSet v₀ P'.state).card < (unreachedSet v₀ P.state).card :=
        Finset.card_lt_card hssub
      rcases connect_remaining_components v₀ k P' hverts' (by omega) with ⟨Q, hP'Q, hQ⟩
      exact ⟨Q, isPrefixOf_trans (.step s .refl) hP'Q, hQ⟩

/-- Implementation of `exists_tree_completion`. -/
theorem exists_tree_completionImpl {n : ℕ} (hn : 0 < n) (P : ForestHistory n) :
    P.ExtendsToUnrootedTree := by
  rcases activate_remaining_vertices (Finset.univ \ P.state.verts).card P rfl with
    ⟨P₁, hPP₁, hverts₁⟩
  let v₀ : Fin n := ⟨0, hn⟩
  rcases connect_remaining_components v₀ (unreachedSet v₀ P₁.state).card P₁ hverts₁ le_rfl with
    ⟨Q, hP₁Q, hQ⟩
  exact ⟨Q, isPrefixOf_trans hPP₁ hP₁Q, hQ⟩

private def flipZeroOne (c : Fin 3) : Fin 3 :=
  if c = 0 then 1 else 0

private lemma flipZeroOne_binary (c : Fin 3) :
    flipZeroOne c = 0 ∨ flipZeroOne c = 1 := by
  unfold flipZeroOne
  split_ifs <;> simp

private lemma flipZeroOne_ne_self {c : Fin 3} (hc : c = 0 ∨ c = 1) :
    flipZeroOne c ≠ c := by
  rcases hc with rfl | rfl <;> decide

private lemma flipZeroOne_ne_of_ne {a b : Fin 3}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hne : a ≠ b) :
    flipZeroOne a ≠ flipZeroOne b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hne rfl)
  · decide
  · decide
  · exact False.elim (hne rfl)

private noncomputable def stepForestColor {n : ℕ} {S : DynamicForestState n}
    (c : Fin n → Fin 3) : ForestStep S → (Fin n → Fin 3)
  | .addVertex _ _ => c
  | .addEdge u w _ _ _ _ _ =>
    letI := Classical.decPred (fun x : Fin n => S.graph.Reachable w x)
    fun x => if c u = c w ∧ S.graph.Reachable w x then flipZeroOne (c x) else c x

private noncomputable def traceForestColor {n : ℕ} :
    ∀ {S : DynamicForestState n}, ForestTrace n S → (Fin n → Fin 3)
  | _, .init => fun _ => 0
  | _, .snoc t s => stepForestColor (traceForestColor t) s

private lemma traceForestColor_binary_and_proper {n : ℕ} :
    ∀ {S : DynamicForestState n} (t : ForestTrace n S),
      (∀ x : Fin n, traceForestColor t x = 0 ∨ traceForestColor t x = 1) ∧
      IsProperThreeColoring S (traceForestColor t)
  | _, .init => ⟨fun _ => Or.inl rfl, fun _ _ _ _ h => False.elim h⟩
  | _, .snoc (S := S) t s => by
    rcases traceForestColor_binary_and_proper t with ⟨hbin, hprop⟩
    cases s with
    | addVertex v hv =>
      refine ⟨hbin, fun a b _ _ hadj => ?_⟩
      exact hprop (S.edge_mem hadj).1 (S.edge_mem hadj).2 hadj
    | addEdge u w hu hw hne hadj hacyc =>
      let c := traceForestColor t
      have hnot_wu : ¬ S.graph.Reachable w u :=
        not_reachable_of_sup_singleEdge_isAcyclic hne hadj hacyc
      constructor
      · intro x
        dsimp [traceForestColor, stepForestColor]
        split_ifs
        · exact flipZeroOne_binary (c x)
        · exact hbin x
      · intro a b ha hb hadj'
        dsimp [traceForestColor, stepForestColor]
        rcases hadj' with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hiff : S.graph.Reachable w a ↔ S.graph.Reachable w b :=
            ⟨fun h => h.trans hG.reachable, fun h => h.trans (S.graph.symm.symm _ _ hG).reachable⟩
          have hab_ne : c a ≠ c b := hprop ha hb hG
          split_ifs with h1 h2 h3
          · exact flipZeroOne_ne_of_ne (hbin a) (hbin b) hab_ne
          · exact False.elim (h2 ⟨h1.1, hiff.mp h1.2⟩)
          · exact False.elim (h1 ⟨h3.1, hiff.mpr h3.2⟩)
          · exact hab_ne
        · split_ifs with h1 h2 h3
          · exact False.elim (hnot_wu h1.2)
          · exact False.elim (hnot_wu h1.2)
          · rw [h3.1]
            exact (flipZeroOne_ne_self (hbin b)).symm
          · intro heq
            exact h3 ⟨heq, SimpleGraph.Reachable.refl b⟩
        · split_ifs with h1 h2 h3
          · exact False.elim (hnot_wu h2.2)
          · rw [h1.1]
            exact flipZeroOne_ne_self (hbin a)
          · exact False.elim (hnot_wu h3.2)
          · intro heq
            exact h1 ⟨heq.symm, SimpleGraph.Reachable.refl a⟩

private lemma traceForestColor_local_update {n : ℕ} (P : ForestHistory n)
    (s : ForestStep P.state) (v : Fin n) (hv : v ∈ P.state.verts)
    (hU : NeighborhoodUnchanged n P.state s.apply v) :
    traceForestColor (.snoc P.trace s) v = traceForestColor P.trace v := by
  cases s with
  | addVertex z hz => rfl
  | addEdge u w hu hw hne hadj hacyc =>
    dsimp [traceForestColor, stepForestColor]
    split_ifs with hcond
    · exfalso
      rcases hcond with ⟨_, hwv⟩
      have hnot_wu : ¬ P.state.graph.Reachable w u :=
        not_reachable_of_sup_singleEdge_isAcyclic hne hadj hacyc
      have hnot_vu : ¬ WithinDist P.state n v u := by
        rintro ⟨_, _, p, _⟩
        exact hnot_wu (hwv.trans ⟨p⟩)
      rcases hwv.symm with ⟨p⟩
      let q := p.bypass
      have hq_nodup : q.support.Nodup := p.bypass_isPath.support_nodup
      have hq_len : q.length + 1 ≤ n := by
        have hsup : q.support.length ≤ Fintype.card (Fin n) := hq_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hsup
        exact hsup
      let G' := P.state.graph ⊔ singleEdgeGraph u w hne
      let q' : G'.Walk v w := q.map (SimpleGraph.Hom.ofLE le_sup_left)
      have hadj_wu : G'.Adj w u := Or.inr (Or.inr ⟨rfl, rfl⟩)
      let r : G'.Walk v u := q'.append (.cons hadj_wu .nil)
      have hr_len : r.length ≤ n := by
        simpa [r, q'] using hq_len
      have hvu' : WithinDist (ForestStep.addEdge u w hu hw hne hadj hacyc).apply n v u :=
        ⟨hv, hu, r, hr_len⟩
      exact hnot_vu ((hU.2.2.1 u).mpr hvu')
    · rfl

/-- Implementation of `nonempty_dynamicLocalThreeColorAlg_self`. -/
theorem nonempty_dynamicLocalThreeColorAlg_selfImpl (n : ℕ) :
    Nonempty (DynamicLocalThreeColorAlg n n) :=
  ⟨{ color := fun P => traceForestColor P.trace
     proper := fun P => (traceForestColor_binary_and_proper P.trace).2
     local_update := traceForestColor_local_update }⟩

end TruthMines.Results.DynamicLocalTreeColoring
