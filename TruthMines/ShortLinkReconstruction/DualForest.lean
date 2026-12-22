module

public import TruthMines.ShortLinkReconstruction.EndpointPropagation
public import TruthMines.ShortLinkReconstruction.CutBoundary

/-!
# A primal forest does not disconnect the complementary triangle dual
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

open scoped BigOperators

variable {X : Type*} [DecidableEq X]

def trianglesAtPair (F : Finset (Finset X)) (x y : X) : Finset (Finset X) :=
  F.filter (fun f => x ∈ f ∧ y ∈ f)

def triangleDual (F : Finset (Finset X)) : SimpleGraph ↑F where
  Adj t u := t ≠ u ∧ (t.val ∩ u.val).card = 2
  symm := ⟨by rintro t u ⟨h, hc⟩; exact ⟨h.symm, by simpa [Finset.inter_comm] using hc⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def dualOutside (F : Finset (Finset X)) (P : SimpleGraph X) : SimpleGraph ↑F where
  Adj t u := (triangleDual F).Adj t u ∧
    ¬ ∃ x y, P.Adj x y ∧ t.val ∩ u.val = {x, y}
  symm := ⟨by
    intro t u h
    exact ⟨h.1.symm, fun ⟨x, y, e, hxy⟩ => h.2 ⟨x, y, e, by simpa [Finset.inter_comm] using hxy⟩⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

theorem cut_boundary_adj_iff_card (F : Finset (Finset X)) {x y : X} (hne : x ≠ y) :
    (cutBoundaryGraph F).Adj x y ↔ ((trianglesAtPair F x y).card : ZMod 2) ≠ 0 := by
  classical
  change (∑ f ∈ F, boundaryContribution f x y) ≠ 0 ↔ _
  have hyx : y ≠ x := fun h => hne h.symm
  simp only [boundaryContribution, Finset.mem_erase]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp [trianglesAtPair, hyx]

theorem triangle_inter_pair {F : Finset (Finset X)}
    (htri : ∀ t ∈ F, t.card = 3) {u v : ↑F} (hne : u ≠ v)
    {x y : X} (hxy : x ≠ y) (hu : x ∈ u.val ∧ y ∈ u.val)
    (hv : x ∈ v.val ∧ y ∈ v.val) : u.val ∩ v.val = {x, y} := by
  have hsub : ({x, y} : Finset X) ⊆ u.val ∩ v.val := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hu.1, hv.1⟩
    · exact Finset.mem_inter.mpr ⟨hu.2, hv.2⟩
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  have hcard : ({x, y} : Finset X).card = 2 := by simp [hxy]
  rw [hcard]
  by_contra! hc
  have hl : u.val ∩ v.val = u.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [htri _ u.property]; omega)
  have hle : u.val ⊆ v.val := by rw [← hl]; exact Finset.inter_subset_right
  exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hle (by rw [htri _ u.property, htri _ v.property])))

theorem pair_graph_adj {P : SimpleGraph X} {x y a b : X}
    (h : {x, y} = ({a, b} : Finset X)) (e : P.Adj a b) : P.Adj x y := by
  have ha : a ∈ ({x, y} : Finset X) := by rw [h]; simp
  have hb : b ∈ ({x, y} : Finset X) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (e.ne rfl).elim
  · exact e
  · exact e.symm
  · exact (e.ne rfl).elim

/-- In a closed triangular surface, deleting from the dual all edges that
cross a primal forest leaves a connected graph. The proof uses no Euler
identity; Euler is needed only for this complement to be a tree. -/
theorem dualOutside_connected [Fintype X]
    (F : Finset (Finset X)) (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) (hP : P.IsAcyclic) (hD : (triangleDual F).Connected) :
    (dualOutside F P).Connected where
  nonempty := hD.nonempty
  preconnected := by
    classical
    intro a b
    let D := dualOutside F P
    let C := D.connectedComponentMk a
    let S : Finset (Finset X) := F.filter fun t => ∃ h : t ∈ F, (⟨t, h⟩ : ↑F) ∈ C.supp
    have memS (t : ↑F) : t.val ∈ S ↔ t ∈ C.supp := by
      constructor
      · intro h
        obtain ⟨_, h, ht⟩ := Finset.mem_filter.mp h
        exact ht
      · intro h
        exact Finset.mem_filter.mpr ⟨t.property, t.property, h⟩
    have hSub : S ⊆ F := Finset.filter_subset _ _
    have pairSub (x y : X) : trianglesAtPair S x y ⊆ trianglesAtPair F x y := by
      intro t ht
      obtain ⟨hs, hc⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hSub hs, hc⟩
    have cle : cutBoundaryGraph S ≤ P := by
      intro x y hxy
      by_contra hnot
      have hne := hxy.ne
      have hodd := (cut_boundary_adj_iff_card S hne).mp hxy
      have hpos : 0 < (trianglesAtPair S x y).card := by
        by_contra! h
        have h0 : (trianglesAtPair S x y).card = 0 := by omega
        exact hodd (by simp [h0])
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have hpairF := htwo x y hne ⟨u, pairSub x y hu⟩
      have hle := Finset.card_le_card (pairSub x y)
      have h1 : (trianglesAtPair S x y).card = 1 := by
        by_contra h
        have h2 : (trianglesAtPair S x y).card = 2 := by omega
        apply hodd
        rw [h2]
        decide
      have hnsub : ¬ trianglesAtPair F x y ⊆ trianglesAtPair S x y := by
        intro h
        have hh := Finset.card_le_card h
        omega
      obtain ⟨v, hv, hn⟩ := Finset.not_subset.mp hnsub
      have hU := Finset.mem_filter.mp hu
      have hV := Finset.mem_filter.mp hv
      let u' : ↑F := ⟨u, hSub hU.1⟩
      let v' : ↑F := ⟨v, hV.1⟩
      have huC : u' ∈ C.supp := (memS u').mp hU.1
      have hvC : v' ∉ C.supp := fun h => hn (Finset.mem_filter.mpr ⟨(memS v').mpr h, hV.2⟩)
      have huv : u' ≠ v' := fun h => hvC (h ▸ huC)
      have hr := triangle_inter_pair htri huv hne hU.2 hV.2
      have hd : D.Adj u' v' := by
        refine ⟨⟨huv, by rw [hr]; simp [hne]⟩, ?_⟩
        rintro ⟨p, q, ep, hs⟩
        exact hnot (pair_graph_adj (hr.symm.trans hs) ep)
      exact hvC (C.mem_supp_of_adj_mem_supp huC hd)
    have noCut : ∀ ⦃x y⦄, ¬ (cutBoundaryGraph S).Adj x y :=
      even_forest_edgeless _ (SimpleGraph.IsAcyclic.anti cle hP)
        (cut_boundary_graph_even S (fun t ht => htri t (hSub ht)))
    have stable : ∀ ⦃u v⦄, (triangleDual F).Adj u v → u ∈ C.supp → v ∈ C.supp := by
      intro u v e hu
      by_contra hv
      obtain ⟨x, y, hxy, hp⟩ := Finset.card_eq_two.mp e.2
      have hx : x ∈ u.val ∩ v.val := by rw [hp]; simp
      have hy : y ∈ u.val ∩ v.val := by rw [hp]; simp
      have hX := Finset.mem_inter.mp hx
      have hY := Finset.mem_inter.mp hy
      have huP : u.val ∈ trianglesAtPair F x y :=
        Finset.mem_filter.mpr ⟨u.property, hX.1, hY.1⟩
      have hvP : v.val ∈ trianglesAtPair F x y :=
        Finset.mem_filter.mpr ⟨v.property, hX.2, hY.2⟩
      have hpair : ({u.val, v.val} : Finset (Finset X)) = trianglesAtPair F x y := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact huP
          · exact hvP
        · rw [htwo x y hxy ⟨u.val, huP⟩]
          simp [show u.val ≠ v.val from fun h => e.1 (Subtype.ext h)]
      have hone : trianglesAtPair S x y = {u.val} := by
        ext t
        constructor
        · intro ht
          have hh := pairSub x y ht
          rw [← hpair] at hh
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl
          · simp
          · exact (hv ((memS v).mp (Finset.mem_filter.mp ht).1)).elim
        · intro ht
          simp only [Finset.mem_singleton] at ht
          subst t
          exact Finset.mem_filter.mpr ⟨(memS u).mpr hu, hX.1, hY.1⟩
      apply noCut
      apply (cut_boundary_adj_iff_card S hxy).mpr
      rw [hone, Finset.card_singleton]
      decide
    have hmem : (a ∈ C.supp) = (b ∈ C.supp) :=
      constant_on_connected (triangleDual F) hD (fun t => t ∈ C.supp)
        (by intro _ _ e; exact propext ⟨stable e, stable e.symm⟩) a b
    have ha : a ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    exact C.reachable_of_mem_supp ha (hmem ▸ ha)

#print axioms dualOutside_connected

end TruthMines.ShortLinkReconstruction
