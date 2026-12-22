module

public import TruthMines.ShortLinkReconstruction.DualTreeCount

/-!
# Choosing complementary primal and dual trees in the modeled spherical link
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [DecidableEq X]

def usedVertices (F : Finset (Finset X)) : Finset X := F.biUnion id

private theorem usedVertices_card (F : Finset (Finset X)) :
    (usedVertices F).card = (faces F 1).card := by
  classical
  let e : X ↪ Finset X := ⟨fun a => {a}, by intro a b h; simpa using h⟩
  have hEq : (usedVertices F).map e = faces F 1 := by
    ext t
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_powersetCard.mpr
        ⟨Finset.singleton_subset_iff.mpr hm, Finset.card_singleton _⟩⟩
    · intro h
      obtain ⟨u, hu, ht⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      exact Finset.mem_map.mpr ⟨a, Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.singleton_subset_iff.mp hsub⟩, rfl⟩
  rw [← hEq, Finset.card_map]

private theorem primal_adj_mem_used {F : Finset (Finset X)} {a b : X}
    (h : (primalGraph F).Adj a b) : a ∈ usedVertices F ∧ b ∈ usedVertices F := by
  obtain ⟨t, ht⟩ := h.2
  obtain ⟨ht, ha, hb⟩ := Finset.mem_filter.mp ht
  exact ⟨Finset.mem_biUnion.mpr ⟨t, ht, ha⟩, Finset.mem_biUnion.mpr ⟨t, ht, hb⟩⟩

private theorem same_triangle_reachable {F : Finset (Finset X)} {t : ↑F} {a b : X}
    (ha : a ∈ t.val) (hb : b ∈ t.val) : (primalGraph F).Reachable a b := by
  by_cases h : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (G := primalGraph F)
      ⟨h, ⟨t.val, Finset.mem_filter.mpr ⟨t.property, ha, hb⟩⟩⟩

private theorem primal_reachable_used (F : Finset (Finset X)) (hD : (triangleDual F).Connected)
    {a b : X} (ha : a ∈ usedVertices F) (hb : b ∈ usedVertices F) :
    (primalGraph F).Reachable a b := by
  obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨v, hv, hbv⟩ := Finset.mem_biUnion.mp hb
  let R (u : ↑F) := ∀ x ∈ u.val, (primalGraph F).Reachable a x
  have step (u v : ↑F) (e : (triangleDual F).Adj u v) (h : R u) : R v := by
    intro x hx
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (u.val ∩ v.val).card by rw [e.2]; decide)
    obtain ⟨hzu, hzv⟩ := Finset.mem_inter.mp hz
    exact (h z hzu).trans (same_triangle_reachable (t := v) hzv hx)
  have hru : R ⟨u, hu⟩ := fun _ h => same_triangle_reachable (t := ⟨u, hu⟩) hau h
  have hEq := constant_on_connected (triangleDual F) hD R (by
    intro x y e
    exact propext ⟨step x y e, step y x e.symm⟩) ⟨u, hu⟩ ⟨v, hv⟩
  exact (hEq ▸ hru) b hbv

private theorem used_component_of_same_reachable (F : Finset (Finset X))
    (hD : (triangleDual F).Connected) (P : SimpleGraph X) (hle : P ≤ primalGraph F)
    (hreach : P.Reachable = (primalGraph F).Reachable)
    (a : X) (hau : a ∈ usedVertices F) :
    (P.connectedComponentMk a).supp = (usedVertices F : Set X) := by
  let U : Set X := usedVertices F
  let C := P.connectedComponentMk a
  have hCa : a ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have walk_mem {u v : X} (p : P.Walk u v) : u ∈ U → v ∈ U := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun _ => ih (primal_adj_mem_used (hle e)).2
  change C.supp = U
  ext v
  constructor
  · intro hv
    obtain ⟨p⟩ := C.reachable_of_mem_supp hCa hv
    exact walk_mem p hau
  · intro hv
    have hrv : P.Reachable a v := by rw [hreach]; exact primal_reachable_used F hD hau hv
    exact (C.mem_supp_iff v).mpr (SimpleGraph.ConnectedComponent.sound hrv).symm

omit [DecidableEq X] in
private theorem component_forest_edge_count [Fintype X] (P : SimpleGraph X)
    (hP : P.IsAcyclic) (a : X) (U : Set X)
    (hC : (P.connectedComponentMk a).supp = U)
    (hSup : P.support ⊆ U) : Nat.card P.edgeSet + 1 = Nat.card U := by
  classical
  have hConn : (P.induce U).Connected := by
    rw [← hC]
    exact (P.connectedComponentMk a).connected_toSimpleGraph
  have hTree : (P.induce U).IsTree := ⟨hConn, hP.induce _⟩
  have hCount := (SimpleGraph.isTree_iff_connected_and_card.mp hTree).2
  have hE := SimpleGraph.card_edgeFinset_induce_of_support_subset hSup
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hE
  exact hE ▸ hCount

/-- The primal graph has one nontrivial component supported exactly on the used
labels. A spanning forest has the required tree edge count on that component. -/
theorem exists_primal_tree_on_used [Fintype X] (F : Finset (Finset X))
    (htri : ∀ t ∈ F, t.card = 3) (hD : (triangleDual F).Connected) :
    ∃ P : SimpleGraph X, P ≤ primalGraph F ∧ P.IsAcyclic ∧
      Nat.card P.edgeSet + 1 = (faces F 1).card := by
  classical
  obtain ⟨t⟩ := hD.nonempty
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < t.val.card by rw [htri _ t.property]; decide)
  have hau : a ∈ usedVertices F := Finset.mem_biUnion.mpr ⟨t.val, t.property, ha⟩
  obtain ⟨P, hle, hP, hreach⟩ := (primalGraph F).exists_isAcyclic_reachable_eq_le
  have hCU := used_component_of_same_reachable F hD P hle hreach a hau
  have hs : P.support ⊆ (usedVertices F : Set X) := by
    intro v hv
    obtain ⟨w, e⟩ := hv
    exact (primal_adj_mem_used (hle e)).1
  have hcard := component_forest_edge_count P hP a _ hCU hs
  exact ⟨P, hle, hP, hcard.trans ((Set.ncard_coe_finset (usedVertices F)).trans (usedVertices_card F))⟩

/-- The connected complementary dual of a modeled vertex link has exactly
the spanning-tree cardinality once the link Euler equation is invoked. -/
theorem exists_vertexLink_dualTree [Fintype X] (S : ClosedTriangulation X) (x : X) :
    ∃ P : SimpleGraph X, P ≤ primalGraph (vertexLinkFacets S x) ∧ P.IsAcyclic ∧
      (dualOutside (vertexLinkFacets S x) P).IsTree := by
  let F := vertexLinkFacets S x
  have ht : ∀ t ∈ F, t.card = 3 := vertexLink_facet_card S x
  have hd : (triangleDual F).Connected := vertexLink_dual_connected S x
  obtain ⟨P, hp, ha, hcard⟩ := exists_primal_tree_on_used F ht hd
  have hEuler : (faces F 1).card + F.card = (faces F 2).card + 2 := vertexLink_euler S x
  exact ⟨P, hp, ha,
    dualOutside_isTree_of_euler F ht (vertexLink_pair_incidence S x) P hp ha hd (by omega)⟩

#print axioms exists_vertexLink_dualTree

end TruthMines.ShortLinkReconstruction
