module

public import TruthMines.ShortLinkReconstruction.MajorityTransport

/-!
# Recovered endpoint orderings that persist along a source edge star
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

omit [Fintype V] in
noncomputable def phasedPair {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (side : ↑S.facets → Bool)
    (t : ↑S.facets) (a b : ↑t.val) : V × V :=
  let A := (canonicalCorner g t a).val
  let B := (canonicalCorner g t b).val
  if side t then (A, B) else (B, A)

theorem live_edge_phase_pair {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (side : ↑S.facets → Bool)
    (hB : ∀ ⦃t s⦄, (facetGraph S.facets).Adj t s → side t ≠ side s)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (a b : U) (hab : a ≠ b) (he : ({a,b} : Finset U) ∈ faces S.facets 2)
    (hLive : (edgeCarrier g {a,b}).Nonempty) :
    ∃ (p q : V), p ≠ q ∧ edgeCarrier g {a,b} = {p,q} ∧
      ∀ (t : ↑S.facets) (ha : a ∈ t.val) (hb : b ∈ t.val),
        phasedPair g side t ⟨a, ha⟩ ⟨b, hb⟩ = (p,q) := by
  classical
  let e : Finset U := {a,b}
  let R : Set ↑S.facets := {t | e ⊆ t.val}
  let G := (facetGraph S.facets).induce R
  let obs (t : ↑R) := phasedPair g side t.val ⟨a, t.property (by simp [e])⟩ ⟨b, t.property (by simp [e])⟩
  have hScope (t : ↑S.facets) (ha : a ∈ t.val) (hb : b ∈ t.val) : e ⊆ t.val := by
    intro x hx
    rcases (by simpa only [e, Finset.mem_insert, Finset.mem_singleton] using hx : x = a ∨ x = b)
      with rfl | rfl <;> assumption
  have hStep ⦃t s : ↑R⦄ (h : G.Adj t s) : obs t = obs s := by
    have htA : a ∈ t.val.val := t.property (by simp [e])
    have htB : b ∈ t.val.val := t.property (by simp [e])
    have hsA : a ∈ s.val.val := s.property (by simp [e])
    have hsB : b ∈ s.val.val := s.property (by simp [e])
    obtain ⟨hA, hC⟩ := live_edge_transposes g hFS ⟨side, hB⟩ hSplit a b hab hLive h htA hsA htB hsB
    have hne := hB h
    change (canonicalCorner g t.val ⟨a, htA⟩).val = (canonicalCorner g s.val ⟨b, hsB⟩).val at hA
    change (canonicalCorner g t.val ⟨b, htB⟩).val = (canonicalCorner g s.val ⟨a, hsA⟩).val at hC
    change phasedPair g side t.val ⟨a, htA⟩ ⟨b, htB⟩ =
      phasedPair g side s.val ⟨a, hsA⟩ ⟨b, hsB⟩
    cases ht : side t.val <;> cases hs : side s.val
    · exact (hne (ht.trans hs.symm)).elim
    · simp [phasedPair, ht, hs, hA, hC]
    · simp [phasedPair, ht, hs, hA, hC]
    · exact (hne (ht.trans hs.symm)).elim
  obtain ⟨t, ht, htE⟩ := Finset.mem_biUnion.mp he
  let t₀ : ↑R := ⟨⟨t, ht⟩, (Finset.mem_powersetCard.mp htE).1⟩
  let p := (obs t₀).1
  let q := (obs t₀).2
  have hCard := split_live_edge_recovered g hFS ⟨side, hB⟩ hSplit e he hLive
  let a₀ : ↑t₀.val.val := ⟨a, t₀.property (by simp [e])⟩
  let b₀ : ↑t₀.val.val := ⟨b, t₀.property (by simp [e])⟩
  have hNe : (canonicalCorner g t₀.val a₀).val ≠ (canonicalCorner g t₀.val b₀).val := fun h =>
    hab (congrArg Subtype.val ((canonicalCorner g t₀.val).injective (Subtype.ext h)))
  have hC := edgeCarrier_eq_canonical_pair g t₀.val a₀ b₀
    (fun h => hab (congrArg Subtype.val h)) hCard
  refine ⟨p, q, ?_, ?_, ?_⟩
  · change (phasedPair g side t₀.val a₀ b₀).1 ≠ (phasedPair g side t₀.val a₀ b₀).2
    cases h : side t₀.val
    · simpa [phasedPair, h] using hNe.symm
    · simpa [phasedPair, h] using hNe
  · change edgeCarrier g {a,b} =
      {(phasedPair g side t₀.val a₀ b₀).1, (phasedPair g side t₀.val a₀ b₀).2}
    change edgeCarrier g {a,b} = _ at hC
    cases h : side t₀.val
    · simp only [phasedPair, h, Bool.false_eq_true, ↓reduceIte]
      exact hC.trans (Finset.pair_comm _ _)
    · simpa [phasedPair, h] using hC
  · intro t ha hb
    exact constant_on_connected G (S.edgeLinkConnected e he) obs hStep ⟨t, hScope t ha hb⟩ t₀

#print axioms live_edge_phase_pair

end TruthMines.ShortLinkReconstruction
