module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Weighted matching sums and vertex deletion

Matchings are Mathlib's matching subgraphs, with no isolated vertices
in the subgraph. The complementary matching sum weights their actual
unmatched vertices. The deletion recurrence distinguishes an unmatched
vertex from its unique incident matched edge.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open SimpleGraph Classical
noncomputable section

namespace TruthMines.Core.Combinatorics.MatchingPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R : Type*} [CommSemiring R]

/-- The finite family of actual matching subgraphs on the vertex subset
`S`; the ambient graph and its undirected edges are unchanged. -/
def matchingsOn (G : SimpleGraph V) (S : Finset V) : Finset G.Subgraph := by
  classical
  exact Finset.univ.filter fun M ↦ M.IsMatching ∧ M.verts ⊆ (S : Set V)

theorem mem_matchingsOn {G : SimpleGraph V} {S : Finset V} {M : G.Subgraph} :
    M ∈ matchingsOn G S ↔ M.IsMatching ∧ M.verts ⊆ (S : Set V) := by
  classical
  simp [matchingsOn]

private def matchedVerts {G : SimpleGraph V} (M : G.Subgraph) : Finset V := by
  classical exact M.verts.toFinset

private def matchedEdges {G : SimpleGraph V} (M : G.Subgraph) : Finset (Sym2 V) := by
  classical exact M.edgeSet.toFinset

omit [DecidableEq V] in
@[simp] private theorem mem_matchedVerts {G : SimpleGraph V} {M : G.Subgraph} {v : V} :
    v ∈ matchedVerts M ↔ v ∈ M.verts := by
  classical simp [matchedVerts]

omit [DecidableEq V] in
@[simp] private theorem mem_matchedEdges {G : SimpleGraph V} {M : G.Subgraph} {e : Sym2 V} :
    e ∈ matchedEdges M ↔ e ∈ M.edgeSet := by
  classical simp [matchedEdges]

/-- The contribution of one matching, with edge weights and unmatched
vertex activities. -/
def complementaryWeight {G : SimpleGraph V} (S : Finset V)
    (edgeWeight : Sym2 V → R) (x : V → R) (M : G.Subgraph) : R := by
  classical
  exact (∏ e ∈ M.edgeSet.toFinset, edgeWeight e) * ∏ v ∈ S \ M.verts.toFinset, x v

/-- The complementary matching sum (monomer–dimer partition function)
on the subgraph induced by `S`: each matching contributes the product
of its edge weights and the activities of all unmatched vertices of S.
The edge weights are indexed by unordered pairs; only edges of G occur. -/
def complementaryMatchingSum (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → R) (x : V → R) : R :=
  ∑ M ∈ matchingsOn G S, complementaryWeight S edgeWeight x M

/-- The matching sum with vertex activities on the matched vertices,
equivalently an edge `uv` in the matching contributes `edgeWeight(uv) x(u) x(v)`.
This is the other standard normalization of the matching polynomial. -/
def matchingSum (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → R) (x : V → R) : R := by
  classical
  exact ∑ M ∈ matchingsOn G S, (∏ e ∈ M.edgeSet.toFinset, edgeWeight e) * ∏ v ∈ M.verts.toFinset, x v

/-- The matched-vertex normalization is exactly the edge-product form
of the matching polynomial: each edge contributes its weight times the
product of the activities of its two endpoints. -/
theorem matchingSum_eq_edgeProduct (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → R) (x : V → R) :
    matchingSum G S edgeWeight x =
      ∑ M ∈ matchingsOn G S, ∏ e ∈ M.edgeSet.toFinset,
        edgeWeight e * ∏ v ∈ e.toFinset, x v := by
  classical
  unfold matchingSum
  apply Finset.sum_congr rfl
  intro M hM
  have hm := (mem_matchingsOn.mp hM).1
  have hUnion : matchedVerts M = (matchedEdges M).biUnion Sym2.toFinset := by
    ext v
    simp only [mem_matchedVerts, Finset.mem_biUnion, mem_matchedEdges, Sym2.mem_toFinset]
    constructor
    · intro hv
      obtain ⟨w, hw, _⟩ := hm hv
      exact ⟨s(v,w), hw, Sym2.mem_mk_left _ _⟩
    · rintro ⟨e, he, hv⟩
      exact M.mem_verts_of_mem_edge he hv
  have hDisj : (↑(matchedEdges M) : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro v hve hvf
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hve)
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hvf)
    have ha : M.Adj v a := mem_matchedEdges.mp he
    have hb : M.Adj v b := mem_matchedEdges.mp hf
    exact hne (congrArg (fun w ↦ s(v,w)) (hm.eq_of_adj_left ha hb))
  change (∏ e ∈ matchedEdges M, edgeWeight e) * (∏ v ∈ matchedVerts M, x v) =
    ∏ e ∈ matchedEdges M, edgeWeight e * ∏ v ∈ e.toFinset, x v
  rw [hUnion, Finset.prod_biUnion hDisj, Finset.prod_mul_distrib]

@[simp] theorem complementaryMatchingSum_empty (G : SimpleGraph V)
    (edgeWeight : Sym2 V → R) (x : V → R) :
    complementaryMatchingSum G ∅ edgeWeight x = 1 := by
  classical
  have h : matchingsOn G ∅ = {⊥} := by
    ext M
    rw [mem_matchingsOn, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      exact (M.eq_bot_iff_verts_eq_empty).mpr (Set.eq_empty_of_subset_empty (by simpa using h))
    · intro h
      subst M
      simp [Subgraph.IsMatching, Subgraph.verts_bot]
  simp [complementaryMatchingSum, h, complementaryWeight]

private theorem matchedVerts_subset {G : SimpleGraph V} {S : Finset V} {M : G.Subgraph}
    (hM : M ∈ matchingsOn G S) : matchedVerts M ⊆ S := by
  intro a ha
  exact (mem_matchingsOn.mp hM).2 (mem_matchedVerts.mp ha)

private theorem unmatched_filter {G : SimpleGraph V} {S : Finset V} (v : V) :
    (matchingsOn G S).filter (fun M ↦ v ∉ M.verts) = matchingsOn G (S.erase v) := by
  classical
  ext M
  simp only [Finset.mem_filter, mem_matchingsOn]
  constructor
  · rintro ⟨⟨hM, hs⟩, hv⟩
    refine ⟨hM, fun a ha ↦ ?_⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ ha), hs ha⟩
  · rintro ⟨hM, hs⟩
    refine ⟨⟨hM, fun a ha ↦ (Finset.mem_erase.mp (hs ha)).2⟩, fun hv ↦ ?_⟩
    exact (Finset.mem_erase.mp (hs hv)).1 rfl

private theorem unmatched_weight {G : SimpleGraph V} {S : Finset V} {M : G.Subgraph}
    {v : V} (hv : v ∈ S) (hM : M ∈ matchingsOn G (S.erase v))
    (edgeWeight : Sym2 V → R) (x : V → R) :
    complementaryWeight S edgeWeight x M = x v * complementaryWeight (S.erase v) edgeWeight x M := by
  classical
  have hnv : v ∉ matchedVerts M := fun h ↦
    (Finset.mem_erase.mp (matchedVerts_subset hM h)).1 rfl
  have h : (S \ matchedVerts M).erase v = S.erase v \ matchedVerts M := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    tauto
  have hv' : v ∈ S \ matchedVerts M := Finset.mem_sdiff.mpr ⟨hv, hnv⟩
  change (∏ e ∈ matchedEdges M, edgeWeight e) * (∏ a ∈ S \ matchedVerts M, x a) =
    x v * ((∏ e ∈ matchedEdges M, edgeWeight e) * ∏ a ∈ S.erase v \ matchedVerts M, x a)
  rw [← h, ← Finset.mul_prod_erase _ x hv']
  ac_rfl

private theorem not_mem_pair {G : SimpleGraph V} {M : G.Subgraph} {S : Finset V}
    {v w : V} (hM : M ∈ matchingsOn G ((S.erase v).erase w)) :
    v ∉ M.verts ∧ w ∉ M.verts := by
  have h := (mem_matchingsOn.mp hM).2
  exact ⟨fun hv ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (h hv)).2).1 rfl,
    fun hw ↦ (Finset.mem_erase.mp (h hw)).1 rfl⟩

private theorem add_pair_mem {G : SimpleGraph V} {S : Finset V} {v w : V} {M : G.Subgraph}
    (hv : v ∈ S) (hw : w ∈ S) (hvw : G.Adj v w)
    (hM : M ∈ matchingsOn G ((S.erase v).erase w)) :
    M ⊔ G.subgraphOfAdj hvw ∈ (matchingsOn G S).filter (fun N ↦ N.Adj v w) := by
  classical
  have hN := mem_matchingsOn.mp hM
  have hno := not_mem_pair hM
  apply Finset.mem_filter.mpr
  refine ⟨mem_matchingsOn.mpr ⟨?_, ?_⟩, Subgraph.sup_adj.mpr (.inr (G.subgraphOfAdj_adj_self hvw))⟩
  · apply hN.1.sup (Subgraph.IsMatching.subgraphOfAdj hvw)
    rw [hN.1.support_eq_verts, (Subgraph.IsMatching.subgraphOfAdj hvw).support_eq_verts,
      subgraphOfAdj_verts, Set.disjoint_left]
    intro a ha hb
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hb :
        a = v ∨ a = w) with rfl | rfl
    · exact hno.1 ha
    · exact hno.2 ha
  · rw [Subgraph.verts_sup, subgraphOfAdj_verts]
    intro a ha
    rcases ha with h | h
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hN.2 h)).2).2
    · rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h :
          a = v ∨ a = w) with rfl | rfl
      · exact hv
      · exact hw

private theorem delete_pair_mem {G : SimpleGraph V} {S : Finset V}
    {v w : V} {M : G.Subgraph} (hM : M ∈ matchingsOn G S) (hvw : M.Adj v w) :
    M.deleteVerts {v,w} ∈ matchingsOn G ((S.erase v).erase w) := by
  classical
  obtain ⟨hm, hs⟩ := mem_matchingsOn.mp hM
  refine mem_matchingsOn.mpr ⟨?_, ?_⟩
  · intro a ha
    rw [Subgraph.deleteVerts_verts] at ha
    have hna : a ≠ v ∧ a ≠ w := by simpa using ha.2
    obtain ⟨b, hb, hbuniq⟩ := hm ha.1
    have hnb : b ≠ v ∧ b ≠ w := by
      constructor
      · rintro rfl
        exact hna.2 (hm.eq_of_adj_left hb.symm hvw)
      · rintro rfl
        exact hna.1 (hm.eq_of_adj_left hb.symm hvw.symm)
    refine ⟨b, Subgraph.deleteVerts_adj.mpr ⟨ha.1, ha.2, hb.snd_mem, ?_, hb⟩,
      fun c hc ↦ hbuniq c (Subgraph.deleteVerts_adj.mp hc).2.2.2.2⟩
    simpa using hnb
  · intro a ha
    rw [Subgraph.deleteVerts_verts] at ha
    have hn : a ≠ v ∧ a ≠ w := by simpa using ha.2
    exact Finset.mem_erase.mpr ⟨hn.2, Finset.mem_erase.mpr ⟨hn.1, hs ha.1⟩⟩

private theorem delete_add_pair {G : SimpleGraph V} {S : Finset V}
    {v w : V} (hvw : G.Adj v w) {M : G.Subgraph}
    (hM : M ∈ matchingsOn G ((S.erase v).erase w)) :
    (M ⊔ G.subgraphOfAdj hvw).deleteVerts {v,w} = M := by
  have hno := not_mem_pair hM
  apply Subgraph.ext
  · ext a
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_sup, subgraphOfAdj_verts,
      Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · tauto
    · intro ha
      exact ⟨Or.inl ha, by rintro (rfl|rfl); exact hno.1 ha; exact hno.2 ha⟩
  · funext a b
    apply propext
    rw [Subgraph.deleteVerts_adj, Subgraph.sup_adj, subgraphOfAdj_adj]
    constructor
    · rintro ⟨_, ha, _, hb, h⟩
      cases h with
      | inl h => exact h
      | inr h =>
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (ha (by simp)).elim
        · exact (ha (by simp)).elim
    · intro h
      refine ⟨Or.inl h.fst_mem, ?_, Or.inl h.snd_mem, ?_, Or.inl h⟩
      · rintro (rfl|rfl)
        · exact hno.1 h.fst_mem
        · exact hno.2 h.fst_mem
      · rintro (rfl|rfl)
        · exact hno.1 h.snd_mem
        · exact hno.2 h.snd_mem

omit [Fintype V] in
private theorem add_delete_pair {G : SimpleGraph V} {M : G.Subgraph} {v w : V}
    (hm : M.IsMatching) (hvw : M.Adj v w) :
    M.deleteVerts {v,w} ⊔ G.subgraphOfAdj hvw.adj_sub = M := by
  apply Subgraph.ext
  · ext a
    simp only [Subgraph.verts_sup, Subgraph.deleteVerts_verts, subgraphOfAdj_verts,
      Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h,_⟩ | rfl | rfl)
      · exact h
      · exact hvw.fst_mem
      · exact hvw.snd_mem
    · intro h
      by_cases hh : a = v ∨ a = w
      · exact Or.inr hh
      · exact Or.inl ⟨h, hh⟩
  · funext a b
    apply propext
    rw [Subgraph.sup_adj, Subgraph.deleteVerts_adj, subgraphOfAdj_adj]
    constructor
    · rintro (⟨_,_,_,_,h⟩ | h)
      · exact h
      · exact (M.adj_congr_of_sym2 h).mp hvw
    · intro hab
      by_cases ha : a ∈ ({v,w} : Set V)
      · right
        rcases (by simpa using ha : a = v ∨ a = w) with rfl | rfl
        · rw [hm.eq_of_adj_left hab hvw]
        · rw [hm.eq_of_adj_left hab hvw.symm, Sym2.eq_swap]
      · by_cases hb : b ∈ ({v,w} : Set V)
        · right
          rcases (by simpa using hb : b = v ∨ b = w) with rfl | rfl
          · rw [hm.eq_of_adj_left hab.symm hvw, Sym2.eq_swap]
          · rw [hm.eq_of_adj_left hab.symm hvw.symm]
        · exact Or.inl ⟨hab.fst_mem, ha, hab.snd_mem, hb, hab⟩

private theorem add_pair_weight {G : SimpleGraph V} {S : Finset V} {v w : V}
    (hvw : G.Adj v w) {M : G.Subgraph}
    (hM : M ∈ matchingsOn G ((S.erase v).erase w)) (edgeWeight : Sym2 V → R) (x : V → R) :
    complementaryWeight S edgeWeight x (M ⊔ G.subgraphOfAdj hvw) =
      edgeWeight s(v,w) * complementaryWeight ((S.erase v).erase w) edgeWeight x M := by
  classical
  have hno := not_mem_pair hM
  have he : s(v,w) ∉ matchedEdges M := fun h ↦ hno.1 ((mem_matchedEdges.mp h : M.Adj v w).fst_mem)
  have hE : matchedEdges (M ⊔ G.subgraphOfAdj hvw) = insert s(v,w) (matchedEdges M) := by
    ext e
    simp only [mem_matchedEdges, Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj,
      Finset.mem_insert, Set.mem_union, Set.mem_singleton_iff]
    exact or_comm
  have hV : S \ matchedVerts (M ⊔ G.subgraphOfAdj hvw) =
      (S.erase v).erase w \ matchedVerts M := by
    ext a
    simp only [Finset.mem_sdiff, mem_matchedVerts, Finset.mem_erase, Subgraph.verts_sup,
      subgraphOfAdj_verts, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  change (∏ e ∈ matchedEdges (M ⊔ G.subgraphOfAdj hvw), edgeWeight e) *
      (∏ a ∈ S \ matchedVerts (M ⊔ G.subgraphOfAdj hvw), x a) =
    edgeWeight s(v,w) * ((∏ e ∈ matchedEdges M, edgeWeight e) *
      ∏ a ∈ (S.erase v).erase w \ matchedVerts M, x a)
  rw [hE, Finset.prod_insert he, hV]
  ac_rfl

private theorem matched_pair_sum {G : SimpleGraph V} {S : Finset V} {v w : V}
    (hv : v ∈ S) (hw : w ∈ S) (hvw : G.Adj v w) (edgeWeight : Sym2 V → R) (x : V → R) :
    (∑ M ∈ (matchingsOn G S).filter (fun M ↦ M.Adj v w), complementaryWeight S edgeWeight x M) =
      edgeWeight s(v,w) * complementaryMatchingSum G ((S.erase v).erase w) edgeWeight x := by
  classical
  unfold complementaryMatchingSum
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun M ↦ M ⊔ G.subgraphOfAdj hvw)
    (fun M ↦ M.deleteVerts {v,w}) ?_ ?_ ?_ ?_ ?_
  · exact fun M hM ↦ add_pair_mem hv hw hvw hM
  · intro M hM
    exact delete_pair_mem (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hM).2
  · exact fun M hM ↦ delete_add_pair hvw hM
  · intro M hM
    obtain ⟨hM, hadj⟩ := Finset.mem_filter.mp hM
    exact add_delete_pair (mem_matchingsOn.mp hM).1 hadj
  · exact fun M hM ↦ (add_pair_weight hvw hM edgeWeight x).symm

private theorem partition_sum {G : SimpleGraph V} {S : Finset V} {v : V}
    (edgeWeight : Sym2 V → R) (x : V → R) :
    complementaryMatchingSum G S edgeWeight x =
      (∑ M ∈ (matchingsOn G S).filter (fun M ↦ v ∉ M.verts), complementaryWeight S edgeWeight x M) +
      ∑ w ∈ S.erase v, ∑ M ∈ (matchingsOn G S).filter (fun M ↦ M.Adj v w),
        complementaryWeight S edgeWeight x M := by
  classical
  unfold complementaryMatchingSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := S.erase v), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro M hM
  obtain ⟨hm, hs⟩ := mem_matchingsOn.mp hM
  by_cases h : v ∈ M.verts
  · obtain ⟨w, hw, huniq⟩ := hm h
    have hw' : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hw.ne.symm, hs hw.snd_mem⟩
    simp only [h, not_true_eq_false, ite_false, zero_add]
    rw [Finset.sum_eq_single w]
    · simp [hw]
    · intro b hb hbne
      have hn : ¬ M.Adj v b := fun ha ↦ hbne (huniq b ha)
      simp [hn]
    · exact fun hn ↦ (hn hw').elim
  · simp only [h, not_false_eq_true, ite_true]
    have hz : (∑ w ∈ S.erase v, if M.Adj v w then complementaryWeight S edgeWeight x M else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      simp [show ¬ M.Adj v w from fun hw ↦ h hw.fst_mem]
    rw [hz, add_zero]

/-- Vertex deletion recurrence for the actual complementary matching sum.
Every matching either leaves v unmatched or contains exactly one of
the edges vw. No recurrence or nonvanishing is assumed in the definition. -/
theorem complementaryMatchingSum_erase {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {v : V}
    (hv : v ∈ S) (edgeWeight : Sym2 V → R) (x : V → R) :
    complementaryMatchingSum G S edgeWeight x =
      x v * complementaryMatchingSum G (S.erase v) edgeWeight x +
      ∑ w ∈ S.erase v, if G.Adj v w then
        edgeWeight s(v,w) * complementaryMatchingSum G ((S.erase v).erase w) edgeWeight x else 0 := by
  classical
  rw [partition_sum (v := v), unmatched_filter]
  congr 1
  · unfold complementaryMatchingSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hM ↦ unmatched_weight hv hM edgeWeight x
  · apply Finset.sum_congr rfl
    intro w hw
    by_cases hadj : G.Adj v w
    · rw [ite_eq_left hadj]
      exact matched_pair_sum hv (Finset.mem_erase.mp hw).2 hadj edgeWeight x
    · rw [ite_eq_right hadj]
      apply Finset.sum_eq_zero
      intro M hM
      exact (hadj (Finset.mem_filter.mp hM).2.adj_sub).elim

/-- The two conventional matching sums are related by reciprocal vertex
activities and the product of all vertex activities. -/
theorem matchingSum_eq_product_complementary {G : SimpleGraph V} {S : Finset V}
    (edgeWeight : Sym2 V → ℂ) (x : V → ℂ) (hx : ∀ v ∈ S, x v ≠ 0) :
    matchingSum G S edgeWeight x = (∏ v ∈ S, x v) *
       complementaryMatchingSum G S edgeWeight (fun v ↦ (x v)⁻¹) := by
  classical
  unfold matchingSum complementaryMatchingSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  have hsub := matchedVerts_subset hM
  have hnon : (∏ v ∈ S \ matchedVerts M, x v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ hx v (Finset.mem_sdiff.mp hv).1
  change (∏ e ∈ matchedEdges M, edgeWeight e) * (∏ v ∈ matchedVerts M, x v) =
    (∏ v ∈ S, x v) * ((∏ e ∈ matchedEdges M, edgeWeight e) *
      ∏ v ∈ S \ matchedVerts M, (x v)⁻¹)
  rw [Finset.prod_inv_distrib, ← Finset.prod_sdiff hsub]
  calc
    _ = ((∏ e ∈ matchedEdges M, edgeWeight e) * (∏ v ∈ matchedVerts M, x v)) *
        ((∏ v ∈ S \ matchedVerts M, x v) * (∏ v ∈ S \ matchedVerts M, x v)⁻¹) := by
      rw [mul_inv_cancel₀ hnon, mul_one]
    _ = _ := by ac_rfl

end TruthMines.Core.Combinatorics.MatchingPolynomial
