module

public import TruthMines.ShortLinkReconstruction.VertexLink

/-!
# Counting the edges of the complementary dual
-/

@[expose] public section

open Sym2

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [DecidableEq X]

/-- The actual graph on the vertices of a finite list of triangles. Unused
labels are isolated. -/
def primalGraph (F : Finset (Finset X)) : SimpleGraph X where
  Adj a b := a ≠ b ∧ (trianglesAtPair F a b).Nonempty
  symm := ⟨by
    rintro a b ⟨hne, ⟨t, ht⟩⟩
    obtain ⟨ht, ha, hb⟩ := Finset.mem_filter.mp ht
    exact ⟨hne.symm, ⟨t, Finset.mem_filter.mpr ⟨ht, hb, ha⟩⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem pair_mem_faces_iff (F : Finset (Finset X)) {x y : X} (hne : x ≠ y) :
    ({x, y} : Finset X) ∈ faces F 2 ↔ (trianglesAtPair F x y).Nonempty := by
  constructor
  · intro h
    obtain ⟨t, ht, hr⟩ := Finset.mem_biUnion.mp h
    have hsub := (Finset.mem_powersetCard.mp hr).1
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hsub (by simp), hsub (by simp)⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨ht, hx, hy⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_biUnion.mpr
    refine ⟨t, ht, Finset.mem_powersetCard.mpr ⟨?_, by simp [hne]⟩⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy

/-- The shared primal pair of the two triangles of a dual edge. -/
def ridgeOfDualEdge (F : Finset (Finset X)) : Sym2 ↑F → Finset X :=
  Sym2.lift ⟨fun t u => t.val ∩ u.val, fun _ _ => Finset.inter_comm _ _⟩

private theorem ridgeOfDualEdge_mk (F : Finset (Finset X)) (t u : ↑F) :
    ridgeOfDualEdge F s(t, u) = t.val ∩ u.val := rfl

theorem shared_pair_incidence (F : Finset (Finset X))
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    {t u : ↑F} (htu : t ≠ u) {x y : X} (hxy : x ≠ y)
    (hr : t.val ∩ u.val = {x, y}) :
    trianglesAtPair F x y = {t.val, u.val} := by
  have hx : x ∈ t.val ∩ u.val := by rw [hr]; simp
  have hy : y ∈ t.val ∩ u.val := by rw [hr]; simp
  have ht : t.val ∈ trianglesAtPair F x y :=
    Finset.mem_filter.mpr ⟨t.property, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩
  have hu : u.val ∈ trianglesAtPair F x y :=
    Finset.mem_filter.mpr ⟨u.property, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  · rw [htwo x y hxy ⟨t.val, ht⟩]
    simp [show t.val ≠ u.val from fun h => htu (Subtype.ext h)]

private theorem ridgeOfDualEdge_inj (F : Finset (Finset X))
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) {e f : Sym2 ↑F}
    (he : e ∈ (dualOutside F P).edgeSet) (hf : f ∈ (dualOutside F P).edgeSet)
    (h : ridgeOfDualEdge F e = ridgeOfDualEdge F f) : e = f := by
  induction e using Sym2.ind with
  | h a b =>
    induction f using Sym2.ind with
    | h c d =>
      change (dualOutside F P).Adj a b at he
      change (dualOutside F P).Adj c d at hf
      obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp he.1.2
      have hr : a.val ∩ b.val = c.val ∩ d.val := h
      rw [hr] at hpair
      have hset₁ := shared_pair_incidence F htwo he.1.1 hxy (hr.trans hpair)
      have hset₂ := shared_pair_incidence F htwo hf.1.1 hxy hpair
      have hset : ({a.val, b.val} : Finset (Finset X)) = {c.val, d.val} :=
        hset₁.symm.trans hset₂
      have ha : a.val ∈ ({c.val, d.val} : Finset (Finset X)) := by rw [← hset]; simp
      have hb : b.val ∈ ({c.val, d.val} : Finset (Finset X)) := by rw [← hset]; simp
      have memPair {t : ↑F} : t.val ∈ ({c.val, d.val} : Finset (Finset X)) →
          t ∈ s(c, d) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
        rintro (h | h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      exact ((Sym2.mem_and_mem_iff he.1.1).mp ⟨memPair ha, memPair hb⟩).symm

/-- The face-edges not removed by the specified primal graph. -/
noncomputable def keptFaceEdges (F : Finset (Finset X)) (P : SimpleGraph X) : Finset (Finset X) := by
  classical
  exact (faces F 2).filter fun e => ¬ ∃ x y, P.Adj x y ∧ e = {x, y}

private theorem mem_keptFaceEdges (F : Finset (Finset X)) (P : SimpleGraph X) (e : Finset X) :
    e ∈ keptFaceEdges F P ↔ e ∈ faces F 2 ∧ ¬ ∃ x y, P.Adj x y ∧ e = {x, y} := by
  classical
  exact Finset.mem_filter

/-- A complementary dual edge corresponds to exactly one retained primal
edge, without an orientability hypothesis or a choice of facet order. -/
theorem dualOutside_card_edges
    (F : Finset (Finset X)) (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) :
    Nat.card (dualOutside F P).edgeSet = (keptFaceEdges F P).card := by
  classical
  let G := dualOutside F P
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card,
    ← Finset.card_image_of_injOn (f := ridgeOfDualEdge F)]
  · congr 1
    ext e
    constructor
    · intro he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      induction d using Sym2.ind with
      | h t u =>
        have h : G.Adj t u := SimpleGraph.mem_edgeFinset.mp hd
        apply (mem_keptFaceEdges F P _).mpr
        refine ⟨Finset.mem_biUnion.mpr ⟨t.val, t.property,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, h.1.2⟩⟩, h.2⟩
    · intro he
      obtain ⟨hie, hnot⟩ := (mem_keptFaceEdges F P _).mp he
      obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp hie
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp het).2
      obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp (htwo x y hne ((pair_mem_faces_iff F hne).mp hie))
      have hu := Finset.mem_filter.mp (show u ∈ trianglesAtPair F x y by simp [hpair])
      have hv := Finset.mem_filter.mp (show v ∈ trianglesAtPair F x y by simp [hpair])
      let a : ↑F := ⟨u, hu.1⟩
      let b : ↑F := ⟨v, hv.1⟩
      have hab : a ≠ b := fun h => huv (congrArg Subtype.val h)
      have hr : a.val ∩ b.val = {x, y} := triangle_inter_pair htri hab hne hu.2 hv.2
      have hG : G.Adj a b := by
        refine ⟨⟨hab, by rw [hr]; simp [hne]⟩, ?_⟩
        intro H
        apply hnot
        simpa [hr] using H
      exact Finset.mem_image.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hG,
        (ridgeOfDualEdge_mk F a b).trans hr⟩
  · intro e he f hf h
    exact ridgeOfDualEdge_inj F htwo P (SimpleGraph.mem_edgeFinset.mp he)
      (SimpleGraph.mem_edgeFinset.mp hf) h

/-- Removing the primal graph's edges subtracts exactly its edge count. -/
theorem keptFaceEdges_card_of_le [Fintype X] (F : Finset (Finset X))
    (P : SimpleGraph X) (hle : P ≤ primalGraph F) :
    (keptFaceEdges F P).card = (faces F 2).card - Nat.card P.edgeSet := by
  classical
  let removed := P.edgeFinset.image Sym2.toFinset
  have hr (e : Finset X) : e ∈ removed ↔ ∃ x y, P.Adj x y ∧ e = {x, y} := by
    constructor
    · intro he
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp he
      induction p using Sym2.ind with
      | h x y =>
        exact ⟨x, y, SimpleGraph.mem_edgeFinset.mp hp,
          heq.symm.trans Sym2.toFinset_mk_eq⟩
    · rintro ⟨x, y, hxy, rfl⟩
      exact Finset.mem_image.mpr ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy,
        Sym2.toFinset_mk_eq⟩
  have hk : keptFaceEdges F P = faces F 2 \ removed := by
    ext e
    rw [mem_keptFaceEdges, Finset.mem_sdiff, hr]
  have hs : removed ⊆ faces F 2 := by
    intro e he
    obtain ⟨x, y, hxy, rfl⟩ := (hr e).mp he
    exact (pair_mem_faces_iff F hxy.ne).mpr (hle hxy).2
  have hi : Set.InjOn Sym2.toFinset (↑P.edgeFinset : Set (Sym2 X)) := by
    intro a ha b hb h
    induction a using Sym2.ind with
    | h x y =>
      have hxy : P.Adj x y := SimpleGraph.mem_edgeFinset.mp ha
      have hx : x ∈ b := Sym2.mem_toFinset.mp (h ▸ Sym2.mem_toFinset.mpr (by simp))
      have hy : y ∈ b := Sym2.mem_toFinset.mp (h ▸ Sym2.mem_toFinset.mpr (by simp))
      exact ((Sym2.mem_and_mem_iff hxy.ne).mp ⟨hx, hy⟩).symm
  rw [hk, Finset.card_sdiff_of_subset hs]
  change _ - (P.edgeFinset.image Sym2.toFinset).card = _
  rw [Finset.card_image_of_injOn hi, P.edgeFinset_card, Nat.card_eq_fintype_card]

/-- Euler's identity makes a connected complementary dual into a tree when
the primal forest has the spanning-tree edge count on the used vertices. -/
theorem dualOutside_isTree_of_euler [Fintype X]
    (F : Finset (Finset X)) (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) (hle : P ≤ primalGraph F) (hP : P.IsAcyclic)
    (hD : (triangleDual F).Connected)
    (hEuler : Nat.card P.edgeSet + F.card = (faces F 2).card + 1) :
    (dualOutside F P).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨dualOutside_connected F htri htwo P hP hD, ?_⟩
  have hCardF : Nat.card (↑F) = F.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [dualOutside_card_edges F htri htwo P, keptFaceEdges_card_of_le F P hle, hCardF]
  obtain ⟨u⟩ := hD.nonempty
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨u.val, u.property⟩
  omega

#print axioms dualOutside_card_edges
#print axioms dualOutside_isTree_of_euler

end TruthMines.ShortLinkReconstruction
