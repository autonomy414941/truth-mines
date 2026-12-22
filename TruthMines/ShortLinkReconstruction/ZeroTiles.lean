module

public import TruthMines.ShortLinkReconstruction.CarrierZeroForce
public import TruthMines.ShortLinkReconstruction.EulerDegrees
public import TruthMines.ShortLinkReconstruction.RadialPropagation

/-!
# Global two-and-two splitting from a zero-carrier edge
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

/-- The marked local pairs with zero carrier. -/
noncomputable def zeroPairs {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) : Finset (Finset U) := by
  classical
  exact (t.val.powersetCard 2).filter fun e => edgeCarrier g e = ∅

/-- The marked local pairs with a nonempty carrier. -/
noncomputable def livePairs {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) : Finset (Finset U) := by
  classical
  exact (t.val.powersetCard 2).filter fun e => edgeCarrier g e ≠ ∅

theorem mem_zeroPairs {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (e : Finset U) :
    e ∈ zeroPairs g t ↔ e ⊆ t.val ∧ e.card = 2 ∧ edgeCarrier g e = ∅ := by
  classical
  simp only [zeroPairs, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

theorem mem_livePairs {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (e : Finset U) :
    e ∈ livePairs g t ↔ e ⊆ t.val ∧ e.card = 2 ∧ edgeCarrier g e ≠ ∅ := by
  classical
  simp only [livePairs, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

omit [Fintype V] in
theorem tetra_pair_is_edge (S : ClosedTriangulation U) (t : ↑S.facets) (e : Finset U)
    (he : e.card = 2) (ht : e ⊆ t.val) : e ∈ faces S.facets 2 :=
  Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_powersetCard.mpr ⟨ht, he⟩⟩

omit [Fintype V] in
theorem tetra_pair_complement_card (S : ClosedTriangulation U) (t : ↑S.facets) (e : Finset U)
    (he : e.card = 2) (ht : e ⊆ t.val) : (t.val \ e).card = 2 := by
  rw [Finset.card_sdiff_of_subset ht, S.tetCard _ t.property, he]

omit [Fintype V] in
theorem finset_complement_involution (t e : Finset U) (he : e ⊆ t) : t \ (t \ e) = e := by
  ext x
  simp only [Finset.mem_sdiff]
  have h := fun hx : x ∈ e => he hx
  tauto

theorem opposite_zero_mem {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (t : ↑S.facets) (e : Finset U) (h : e ∈ zeroPairs g t) :
    t.val \ e ∈ zeroPairs g t := by
  obtain ⟨hs, hc, hZero⟩ := (mem_zeroPairs g t e).mp h
  exact (mem_zeroPairs g t _).mpr ⟨Finset.sdiff_subset, tetra_pair_complement_card S t e hc hs,
    marked_zero_opposite_edge g hFS e (tetra_pair_is_edge S t e hc hs) hZero t hs⟩

theorem opposite_live_mem {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (t : ↑S.facets) (e : Finset U) (h : e ∈ livePairs g t) :
    t.val \ e ∈ livePairs g t := by
  obtain ⟨hs, hc, hLive⟩ := (mem_livePairs g t e).mp h
  have h' := tetra_pair_complement_card S t e hc hs
  refine (mem_livePairs g t _).mpr ⟨Finset.sdiff_subset, h', fun hZero => ?_⟩
  have hz := opposite_zero_mem g hFS t (t.val \ e)
    ((mem_zeroPairs g t _).mpr ⟨Finset.sdiff_subset, h', hZero⟩)
  rw [finset_complement_involution t.val e hs] at hz
  exact hLive ((mem_zeroPairs g t e).mp hz).2.2

theorem zero_tile_two_pairs {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (t : ↑S.facets) (h : (zeroPairs g t).Nonempty) : 4 ≤ (zeroPairs g t).card := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨hs, hc, hZero⟩ := (mem_zeroPairs g t e).mp he
  have heF := tetra_pair_is_edge S t e hc hs
  have hSix : (incident S.facets e).card = 6 := by
    rcases hFS e heF with h4 | h6
    · have hh := marked_four_edge_carrier g e heF h4
      simp [hZero] at hh
    · exact h6
  obtain ⟨T, L, hM, hT, hScope⟩ := marked_zero_edge_rolling g e heF hSix hZero
  obtain ⟨i, hi⟩ := (hScope (g t)).mpr (by simpa using hs)
  let p := (g.symm (T i)).val ∩ (g.symm (T (i + 1))).val
  have hp : p.card = 3 := (g.symm.map_rel_iff.mpr ((hT i (i + 1)).mpr (Or.inr rfl))).2
  have hEP : e ⊆ p := Finset.subset_inter ((hScope _).mp ⟨i, rfl⟩)
    ((hScope _).mp ⟨i + 1, rfl⟩)
  have hpc : (p \ e).card = 1 := by rw [Finset.card_sdiff_of_subset hEP, hp, hc]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hpc]; decide : 0 < (p \ e).card)
  obtain ⟨hxP, hxe⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ e := by simp [hAB]
  have hb : b ∈ e := by simp [hAB]
  have hRad := rolling_radial_one_zero g hFS a b x hab T L hM hT
    (fun s => by rw [← hAB]; exact hScope s) i hxP (by rwa [← hAB])
  have hXT : x ∈ t.val := by
    have hh := (Finset.mem_inter.mp hxP).1
    rw [hi, g.symm_apply_apply] at hh
    exact hh
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ e, edgeCarrier g {x, y} = ∅ := by
    rcases hRad with h | h
    · exact ⟨a, ha, h⟩
    · exact ⟨b, hb, h⟩
  let f : Finset U := {x, y}
  have hfC : f.card = 2 := by simp [f, show x ≠ y from fun h => hxe (h.symm ▸ hy)]
  have hfT : f ⊆ t.val := by
    intro z hz
    rcases (by simpa only [f, Finset.mem_insert, Finset.mem_singleton] using hz : z = x ∨ z = y) with
      rfl | rfl
    · exact hXT
    · exact hs hy
  have hf : f ∈ zeroPairs g t := (mem_zeroPairs g t f).mpr ⟨hfT, hfC, hxy⟩
  have hX : x ∈ f := by simp [f]
  have hY : y ∈ f := by simp [f]
  let ec := t.val \ e
  let fc := t.val \ f
  have eNe : e ≠ ec := fun h => (Finset.mem_sdiff.mp (h ▸ ha)).2 ha
  have fNe : f ≠ fc := fun h => (Finset.mem_sdiff.mp (h ▸ hX)).2 hX
  have efNe : e ≠ f := fun h => hxe (h.symm ▸ hX)
  have ecfNe : ec ≠ f := fun h => (Finset.mem_sdiff.mp (h.symm ▸ hY)).2 hy
  have efcNe : e ≠ fc := fun h => (Finset.mem_sdiff.mp (h ▸ hy)).2 hY
  have ecfcNe : ec ≠ fc := by
    intro h
    have e' := congrArg (fun q : Finset U => t.val \ q) h
    exact efNe (by simpa only [ec, fc, finset_complement_involution _ _ hs,
      finset_complement_involution _ _ hfT] using e')
  let Z : Finset (Finset U) := {e, ec, f, fc}
  have hsub : Z ⊆ zeroPairs g t := by
    intro q hq
    rcases (by simpa only [Z, Finset.mem_insert, Finset.mem_singleton] using hq :
      q = e ∨ q = ec ∨ q = f ∨ q = fc) with rfl | rfl | rfl | rfl
    · exact he
    · exact opposite_zero_mem g hFS t e he
    · exact hf
    · exact opposite_zero_mem g hFS t f hf
  have h4 : Z.card = 4 := by simp [Z, eNe, fNe, efNe, ecfNe, efcNe, ecfcNe]
  exact h4 ▸ Finset.card_le_card hsub

theorem tile_pair_card_sum {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) :
    (zeroPairs g t).card + (livePairs g t).card = 6 := by
  classical
  have h : zeroPairs g t ∪ livePairs g t = t.val.powersetCard 2 := by
    ext e
    simp only [Finset.mem_union, mem_zeroPairs, mem_livePairs, Finset.mem_powersetCard]
    tauto
  have hd : Disjoint (zeroPairs g t) (livePairs g t) := Finset.disjoint_left.mpr
    (fun e he hf => ((mem_livePairs g t e).mp hf).2.2 ((mem_zeroPairs g t e).mp he).2.2)
  rw [← Finset.card_union_of_disjoint hd, h, Finset.card_powersetCard, S.tetCard _ t.property]
  decide

/-- If one edge has zero carrier, every source tetrahedron has exactly two
live pairs, and they are opposite. -/
theorem all_tetrahedra_split_two_two [Fintype U] {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (e : Finset U) (he : e ∈ faces S.facets 2) (heZ : edgeCarrier g e = ∅) :
    ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f} := by
  classical
  obtain ⟨q, hq, hqe⟩ := Finset.mem_biUnion.mp he
  let z : ↑S.facets := ⟨q, hq⟩
  have hz0 : (zeroPairs g z).Nonempty := ⟨e, (mem_zeroPairs g z e).mpr
    ⟨(Finset.mem_powersetCard.mp hqe).1, (Finset.mem_powersetCard.mp hqe).2, heZ⟩⟩
  let Active (t : ↑S.facets) : Prop := (zeroPairs g t).Nonempty
  have aStep ⦃t s : ↑S.facets⦄ (h : (facetGraph S.facets).Adj t s) (hT : Active t) : Active s := by
    let r := t.val ∩ s.val
    have hC := zero_tile_two_pairs g hFS t hT
    have hSum := tile_pair_card_sum g t
    by_contra hN
    have hsub : r.powersetCard 2 ⊆ livePairs g t := by
      intro f hf
      obtain ⟨hr, hc⟩ := Finset.mem_powersetCard.mp hf
      have ht : f ⊆ t.val := hr.trans Finset.inter_subset_left
      have hs : f ⊆ s.val := hr.trans Finset.inter_subset_right
      exact (mem_livePairs g t f).mpr ⟨ht, hc, fun h0 =>
        hN ⟨f, (mem_zeroPairs g s f).mpr ⟨hs, hc, h0⟩⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, show r.card = 3 from h.2] at hle
    change 3 ≤ (livePairs g t).card at hle
    omega
  have active_all (t : ↑S.facets) : Active t :=
    constant_on_connected (facetGraph S.facets) S.connected Active
      (fun {_ _} h => propext ⟨aStep h, aStep h.symm⟩) z t ▸ hz0
  have cardLiveLe (t : ↑S.facets) : (livePairs g t).card ≤ 2 := by
    have h := zero_tile_two_pairs g hFS t (active_all t)
    have h' := tile_pair_card_sum g t
    omega
  let Live (t : ↑S.facets) : Prop := (livePairs g t).Nonempty
  have lStep ⦃t s : ↑S.facets⦄ (h : (facetGraph S.facets).Adj t s) (ht : Live t) : Live s := by
    obtain ⟨f, hf⟩ := ht
    have hfc := opposite_live_mem g hFS t f hf
    obtain ⟨a, ha⟩ := facet_ridge_omitted_corner S h
    have hF (j : Finset U) (hj : j ∈ livePairs g t) (hn : a.val ∉ j) : j ∈ livePairs g s := by
      obtain ⟨hs, hc, hz⟩ := (mem_livePairs g t j).mp hj
      refine (mem_livePairs g s j).mpr ⟨?_, hc, hz⟩
      intro y hy
      have hh : y ∈ t.val.erase a.val := Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hy), hs hy⟩
      exact (Finset.mem_inter.mp (ha.symm ▸ hh)).2
    by_cases hap : a.val ∈ f
    · exact ⟨t.val \ f, hF _ hfc (fun h' => (Finset.mem_sdiff.mp h').2 hap)⟩
    · exact ⟨f, hF f hf hap⟩
  have zL : ∃ t : ↑S.facets, Live t := by
    have hq4 : q.card = 4 := S.tetCard _ hq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hq4]; decide : 0 < q.card)
    have h := vertex_link_six_four S hFS x
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [h]; decide : 0 <
      (((vertexLinkFacets S x).biUnion id).filter fun y => (incident S.facets {x, y}).card = 4).card)
    obtain ⟨hyL, hyC⟩ := Finset.mem_filter.mp hy
    obtain ⟨s, hs, hys⟩ := Finset.mem_biUnion.mp hyL
    obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp hs
    rw [← eq] at hys
    have hYW := (Finset.mem_erase.mp hys).2
    have hXW : x ∈ w := (Finset.mem_filter.mp hw).2 (by simp)
    have hW : ({x, y} : Finset U) ⊆ w := by
      intro a ha
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = x ∨ a = y) with rfl | rfl <;> assumption
    let w' : ↑S.facets := ⟨w, (Finset.mem_filter.mp hw).1⟩
    have hec : ({x, y} : Finset U).card = 2 := by simp [(Finset.mem_erase.mp hys).1.symm]
    have h4 := marked_four_edge_carrier g {x, y} (tetra_pair_is_edge S w' _ hec hW) hyC
    refine ⟨w', ({x,y} : Finset U), (mem_livePairs g w' _).mpr ⟨hW, hec, fun h0 => ?_⟩⟩
    simp [h0] at h4
  obtain ⟨w, hw⟩ := zL
  intro t
  have hT : Live t := constant_on_connected (facetGraph S.facets) S.connected Live
    (fun {_ _} h => propext ⟨lStep h, lStep h.symm⟩) w t ▸ hw
  obtain ⟨f, hf⟩ := hT
  have hfc := opposite_live_mem g hFS t f hf
  have hec := (mem_livePairs g t f).mp hf
  have hne : f ≠ t.val \ f := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hec.2.1]; decide : 0 < f.card)
    exact fun h => (Finset.mem_sdiff.mp (h ▸ ha)).2 ha
  refine ⟨f, hf, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
      a = f ∨ a = t.val \ f) with rfl | rfl
    · exact hf
    · exact hfc
  · simpa [hne] using cardLiveLe t

#print axioms zero_tile_two_pairs
#print axioms all_tetrahedra_split_two_two

end TruthMines.ShortLinkReconstruction
