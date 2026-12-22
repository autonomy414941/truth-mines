module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TruthMines.ShortLinkReconstruction.Statements

/-!
# Connected graph and recovered-edge propagation
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

/-- Abstract graph boundary propagation: an invariant of every adjacent pair
is constant on a nonempty connected graph. -/
theorem constant_on_connected {Y T : Type*} (G : SimpleGraph Y)
    (hG : G.Connected) (f : Y → T)
    (hstep : ∀ ⦃a b⦄, G.Adj a b → f a = f b) (a b : Y) : f a = f b := by
  obtain ⟨w⟩ := hG a b
  induction w with
  | nil => rfl
  | cons e _ ih => exact (hstep e).trans ih

/-- A nonempty subgraph that already provides both neighbours at each of its
vertices exhausts a connected graph of maximum degree two. -/
theorem exhausts_connected_degree_two {Y : Type*} (G : SimpleGraph Y) (hG : G.Connected)
    (S : Set Y) (a : Y) (ha : a ∈ S)
    (hdeg : ∀ ⦃x y z w⦄, y ≠ z → G.Adj x y → G.Adj x z → G.Adj x w → w = y ∨ w = z)
    (hS : ∀ ⦃x⦄, x ∈ S → ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) :
    S = Set.univ := by
  have propagate : ∀ ⦃x y⦄, G.Adj x y → x ∈ S → y ∈ S := by
    intro x y e hx
    obtain ⟨b, hb, c, hc, hbc, eb, ec⟩ := hS hx
    rcases hdeg hbc eb ec e with h | h
    · exact h ▸ hb
    · exact h ▸ hc
  have stable : ∀ ⦃x y⦄, G.Adj x y → (x ∈ S) = (y ∈ S) := by
    intro x y e
    exact propext ⟨propagate e, propagate e.symm⟩
  ext x
  constructor
  · intro _; exact Set.mem_univ x
  · intro _
    exact (constant_on_connected G hG (fun y => y ∈ S) stable a x) ▸ ha

/-- A marked edge star whose image all contains two fixed vertices fills
the target edge star. This uses the closed-ridge condition on both sides and
the target's edge-link connectivity, not any orientability hypothesis. -/
theorem recovered_fills_target_star {U V : Type*} [DecidableEq U] [DecidableEq V]
    (S : ClosedTriangulation U) (K : ClosedTriangulation V)
    (g : facetGraph S.facets ≃g facetGraph K.facets)
    (e : Finset U) (f : Finset V) (he : e.card = 2)
    (hf : f ∈ faces K.facets 2)
    (t0 : ↑S.facets) (ht0 : e ⊆ t0.val)
    (hmap : ∀ (t : ↑S.facets), e ⊆ t.val → f ⊆ (g t).val) :
    ∀ t : ↑S.facets, (e ⊆ t.val) ↔ f ⊆ (g t).val := by
  let P : Set ↑K.facets := {t | f ⊆ t.val}
  let G := (facetGraph K.facets).induce P
  let image : Set P := {t | e ⊆ (g.symm t.val).val}
  have hG : G.Connected := K.edgeLinkConnected f hf
  have hfcard : f.card = 2 := by
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_powersetCard.mp ht).2
  have hdegree : ∀ ⦃x y z w : P⦄, y ≠ z → G.Adj x y → G.Adj x z → G.Adj x w →
      w = y ∨ w = z := by
    intro x y z w hne hy hz hw
    have hne' : y.val ≠ z.val := fun h => hne (Subtype.ext h)
    rcases edge_star_max_two K f hfcard x.val y.val z.val w.val
      x.property y.property z.property w.property hne' hy hz hw with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hs : ∀ ⦃x : P⦄, x ∈ image → ∃ y ∈ image, ∃ z ∈ image,
      y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
    intro x hx
    obtain ⟨b, hb, c, hc, hbc, eb, ec⟩ := edge_star_two S e he (g.symm x.val) hx
    let y : P := ⟨g b, hmap b hb⟩
    let z : P := ⟨g c, hmap c hc⟩
    have hY : y ∈ image := by simpa [y, image] using hb
    have hZ : z ∈ image := by simpa [z, image] using hc
    have hn : y ≠ z := fun h => hbc (g.injective (congrArg Subtype.val h))
    have hAdjY : G.Adj x y := by
      change (facetGraph K.facets).Adj x.val (g b)
      simpa using (g.map_rel_iff.mpr eb)
    have hAdjZ : G.Adj x z := by
      change (facetGraph K.facets).Adj x.val (g c)
      simpa using (g.map_rel_iff.mpr ec)
    exact ⟨y, hY, z, hZ, hn, hAdjY, hAdjZ⟩
  let a : P := ⟨g t0, hmap t0 ht0⟩
  have ha : a ∈ image := by simpa [a, image] using ht0
  have hall := exhausts_connected_degree_two G hG image a ha hdegree hs
  intro t
  refine ⟨hmap t, fun h => ?_⟩
  let x : P := ⟨g t, h⟩
  have hx : x ∈ image := by rw [hall]; exact Set.mem_univ x
  simpa [x, image] using hx

/-- In the actual triangulation model, distinct recovered source edges
cannot have the same pair of target endpoints. -/
theorem recovered_injective {U V : Type*} [DecidableEq U] [DecidableEq V]
    (S : ClosedTriangulation U) (K : ClosedTriangulation V)
    (g : facetGraph S.facets ≃g facetGraph K.facets)
    (e e' : Finset U) (f : Finset V) (he : e.card = 2) (he' : e'.card = 2)
    (hf : f ∈ faces K.facets 2) (hthree : 3 ≤ (incident S.facets e).card)
    (t0 t1 : ↑S.facets) (ht0 : e ⊆ t0.val) (ht1 : e' ⊆ t1.val)
    (hm : ∀ (t : ↑S.facets), e ⊆ t.val → f ⊆ (g t).val)
    (hm' : ∀ (t : ↑S.facets), e' ⊆ t.val → f ⊆ (g t).val) : e = e' := by
  apply edge_eq_of_incident_eq S e e' he he' hthree
  ext t
  constructor
  · intro ht
    obtain ⟨htS, het⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htS,
      (recovered_fills_target_star S K g e' f he' hf t1 ht1 hm' ⟨t, htS⟩).mpr (hm ⟨t, htS⟩ het)⟩
  · intro ht
    obtain ⟨htS, het⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htS,
      (recovered_fills_target_star S K g e f he hf t0 ht0 hm ⟨t, htS⟩).mpr (hm' ⟨t, htS⟩ het)⟩

#print axioms exhausts_connected_degree_two
#print axioms recovered_fills_target_star
#print axioms recovered_injective

end TruthMines.ShortLinkReconstruction
