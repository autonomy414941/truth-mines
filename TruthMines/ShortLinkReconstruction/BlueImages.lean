module

public import TruthMines.ShortLinkReconstruction.BlueRings

/-!
# The three live edge images around a blue vertex are fixed at each interface
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V] [Fintype U]

omit [Fintype U] in
theorem phase_functions {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (side : ↑S.facets → Bool) (hB : ∀ ⦃t s⦄, (facetGraph S.facets).Adj t s → side t ≠ side s)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f}) (u : U) :
    ∃ p q : U → V, ∀ r : U, ({u,r} : Finset U) ∈ faces S.facets 2 → (edgeCarrier g {u,r}).Nonempty →
      edgeCarrier g {u,r} = {p r,q r} ∧
      ∀ (t : ↑S.facets) (hu : u ∈ t.val) (hr : r ∈ t.val),
        phasedPair g side t ⟨u, hu⟩ ⟨r, hr⟩ = (p r, q r) := by
  classical
  obtain ⟨w, hw⟩ := K.nonempty
  obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [K.tetCard w hw]; decide : 0 < w.card)
  have ex (r : U) : ∃ p q : V, ({u,r} : Finset U) ∈ faces S.facets 2 → (edgeCarrier g {u,r}).Nonempty →
      edgeCarrier g {u,r} = {p,q} ∧ ∀ (t : ↑S.facets) (hu : u ∈ t.val) (hr : r ∈ t.val),
        phasedPair g side t ⟨u, hu⟩ ⟨r, hr⟩ = (p,q) := by
    by_cases h : ({u,r} : Finset U) ∈ faces S.facets 2 ∧ (edgeCarrier g {u,r}).Nonempty
    · have hneq : u ≠ r := by
        obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp h.1
        have hc := (Finset.mem_powersetCard.mp ht).2
        intro e
        simp [e] at hc
      obtain ⟨p,q,_,hp,hq⟩ := live_edge_phase_pair g hFS side hB hSplit u r hneq h.1 h.2
      exact ⟨p,q,fun _ _ => ⟨hp,hq⟩⟩
    · exact ⟨v,v,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose p q h using ex
  exact ⟨p,q,h⟩

/-- The live neighbors of the original vertex on triangles through a
fixed zero edge of its link. -/
noncomputable def blueReds {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (u b : U) : Finset U := by
  classical
  exact Finset.univ.filter fun r =>
    ({u,b,r} : Finset U) ∈ faces S.facets 3 ∧ (edgeCarrier g {u,r}).Nonempty

noncomputable def blueImages {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (u b : U) : Finset (Finset V) :=
  (blueReds g u b).image fun r => edgeCarrier g {u,r}

theorem mem_blueReds {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (u b r : U) :
    r ∈ blueReds g u b ↔ ({u,b,r} : Finset U) ∈ faces S.facets 3 ∧
      (edgeCarrier g {u,r}).Nonempty := by
  classical
  simp only [blueReds, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem even_hex_near_odd : ∀ i : Fin 6, i.val % 2 = 0 →
    (i - 1).val % 2 = 1 ∧ (i + 1).val % 2 = 1 := by decide

private theorem odd_hex_positions : ∀ i : Fin 6, i.val % 2 = 1 → i = 1 ∨ i = 3 ∨ i = 5 := by decide

/-- The two known live labels on a blue ridge, together with the ridge
orientation, fix all three live edge images around either blue endpoint. -/
theorem blue_images_from_ordered_face {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (side : ↑S.facets → Bool) (hB : ∀ ⦃t s⦄, (facetGraph S.facets).Adj t s → side t ≠ side s)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (u b c a d : U) (hub : u ≠ b) (hcu : c ≠ u) (hcb : c ≠ b)
    (hau : a ≠ u) (hab : a ≠ b) (hac : a ≠ c) (hdu : d ≠ u) (hdb : d ≠ b) (hdc : d ≠ c)
    (hBzero : edgeCarrier g {u,b} = ∅) (hCzero : edgeCarrier g {u,c} = ∅)
    {t s : ↑S.facets} (hAdj : (facetGraph S.facets).Adj t s)
    (hT : t.val = {u,b,c,a}) (hS : s.val = {u,b,c,d}) (hSide : side t = true)
    (p q : U → V) (hPhase : ∀ r : U, ({u,r} : Finset U) ∈ faces S.facets 2 →
      (edgeCarrier g {u,r}).Nonempty → edgeCarrier g {u,r} = {p r,q r} ∧
      ∀ (t : ↑S.facets) (hu : u ∈ t.val) (hr : r ∈ t.val),
        phasedPair g side t ⟨u,hu⟩ ⟨r,hr⟩ = (p r,q r)) :
    blueImages g u b = {edgeCarrier g {u,a}, edgeCarrier g {u,d}, {q a,p d}} := by
  classical
  have hSub (r : U) : ({u,b,c} : Finset U) ⊆ {u,b,c,r} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  obtain ⟨Q,L,hQ0,hQ1,hL0,hR,hOut,hScope,hRed,hParity,hFix⟩ :=
    blue_ring_coordinates g hFS side hB hSplit u b c hub hcu hcb hBzero hCzero hAdj
      (by rw [hT]; exact hSub _) (by rw [hS]; exact hSub _) hSide
  have hU (i : Fin 6) : u ∈ (Q i).val := by rw [hR]; simp
  have hLneU (i : Fin 6) : L i ≠ u := fun h => hOut i (h.symm ▸ (by simp : u ∈ ({u,b} : Finset U)))
  have hLneB (i : Fin 6) : L i ≠ b := fun h => hOut i (h.symm ▸ (by simp : b ∈ ({u,b} : Finset U)))
  have ha : a = L 5 := by
    have hh : a ∈ (Q 0).val := by rw [hQ0, hT]; simp
    rw [hR, hL0, show (0 : Fin 6) - 1 = 5 by decide] at hh
    simpa [hau, hab, hac] using hh
  have hd : d = L 1 := by
    have hh : d ∈ (Q 1).val := by rw [hQ1, hS]; simp
    rw [hR, show (1 : Fin 6) - 1 = 0 by decide, hL0] at hh
    simpa [hdu, hdb, hdc] using hh
  have hBlueReds : blueReds g u b = {L 1,L 3,L 5} := by
    ext z
    rw [mem_blueReds]
    constructor
    · rintro ⟨hF, hLive⟩
      obtain ⟨r, hr, hrz⟩ := Finset.mem_biUnion.mp hF
      obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp hrz
      have hneU : z ≠ u := by
        intro e
        subst z
        have hrepl : ({u,b,u} : Finset U) = {u,b} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hrepl] at hCard
        have hn : ({u,b} : Finset U).card ≤ 2 := by
          by_cases e' : u = b <;> simp [e']
        omega
      have hneB : z ≠ b := by intro e; simp [e, hub] at hCard
      have heSub : ({u,b} : Finset U) ⊆ r := by
        intro x hx
        apply hSub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      obtain ⟨i, hi⟩ := (hScope ⟨r,hr⟩).mpr heSub
      have hh : z ∈ (Q i).val := by rw [hi]; exact hSub (by simp)
      rw [hR] at hh
      have hz : z = L (i - 1) ∨ z = L i := by simpa [hneU, hneB] using hh
      have hIdx : ∃ j : Fin 6, z = L j := hz.elim (fun e => ⟨i - 1, e⟩) (fun e => ⟨i,e⟩)
      obtain ⟨j, rfl⟩ := hIdx
      rcases odd_hex_positions j ((hRed j).mp hLive) with rfl | rfl | rfl <;> simp
    · intro h
      have hIn (i : Fin 6) (hi : i.val % 2 = 1) :
          ({u,b,L i} : Finset U) ∈ faces S.facets 3 ∧ (edgeCarrier g {u,L i}).Nonempty := by
        refine ⟨Finset.mem_biUnion.mpr ⟨(Q i).val, (Q i).property, Finset.mem_powersetCard.mpr
          ⟨?_, by simp [hub, (hLneU i).symm, (hLneB i).symm]⟩⟩, (hRed i).mpr hi⟩
        intro x hx
        rw [hR]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
        tauto
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hIn 1 (by decide)
      · exact hIn 3 (by decide)
      · exact hIn 5 (by decide)
  have hPhaseAt (i j : Fin 6) (hi : i.val % 2 = 1) (hj : L i ∈ (Q j).val) :
      edgeCarrier g {u,L i} = {p (L i),q (L i)} ∧
      phasedPair g side (Q j) ⟨u,hU j⟩ ⟨L i,hj⟩ = (p (L i),q (L i)) := by
    have hs : ({u,L i} : Finset U) ⊆ (Q j).val := by
      intro x hx
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx :
        x = u ∨ x = L i) with rfl | rfl
      · exact hU j
      · exact hj
    have he := tetra_pair_is_edge S (Q j) _ (by simp [(hLneU i).symm]) hs
    exact ⟨(hPhase _ he ((hRed i).mpr hi)).1, (hPhase _ he ((hRed i).mpr hi)).2 _ _ _⟩
  have hArrow (i : Fin 6) (hi : i.val % 2 = 0) : p (L (i - 1)) = q (L (i + 1)) := by
    have hP := (even_hex_near_odd i hi).1
    have hS' := (even_hex_near_odd i hi).2
    have h₀ : side (Q i) = true := by rw [hParity]; simp [hi]
    have h₁ : side (Q (i + 1)) = false := by rw [hParity]; simp [hS']
    have hl : L (i - 1) ∈ (Q i).val := by rw [hR]; simp
    have hr : L (i + 1) ∈ (Q (i + 1)).val := by rw [hR]; simp
    have hp0 := congrArg Prod.fst (hPhaseAt (i - 1) i hP hl).2
    have hp1 := congrArg Prod.snd (hPhaseAt (i + 1) (i + 1) hS' hr).2
    have hp0' : (canonicalCorner g (Q i) ⟨u,hU i⟩).val = p (L (i - 1)) := by
      simpa [phasedPair, h₀] using hp0
    have hp1' : (canonicalCorner g (Q (i + 1)) ⟨u,hU (i+1)⟩).val = q (L (i + 1)) := by
      simpa [phasedPair, h₁] using hp1
    exact hp0'.symm.trans ((hFix i (hU i) (hU (i + 1)) hi).trans hp1')
  have h13 : p (L 1) = q (L 3) := hArrow 2 (by decide)
  have h35 : p (L 3) = q (L 5) := hArrow 4 (by decide)
  have hM3 : L (3 : Fin 6) ∈ (Q 3).val := by rw [hR]; simp
  have hFin : edgeCarrier g {u,L 3} = {q a,p d} := by
    rw [(hPhaseAt 3 3 (by decide) hM3).1, h13.symm, h35, ha, hd]
  rw [blueImages, hBlueReds, Finset.image_insert, Finset.image_insert, Finset.image_singleton, hFin, ← ha, ← hd]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

#print axioms phase_functions
#print axioms blue_images_from_ordered_face

end TruthMines.ShortLinkReconstruction
