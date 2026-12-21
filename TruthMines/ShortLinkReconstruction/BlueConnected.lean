module

public import TruthMines.ShortLinkReconstruction.BlueImages

/-!
# The bound of three propagates throughout the original vertex link
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V] [Fintype U]

omit [Fintype U] [Fintype V] in
theorem facet_neighbour_through_ridge (S : ClosedTriangulation U)
    (t : ↑S.facets) (r : Finset U) (hr : r ⊆ t.val) (hc : r.card = 3) :
    ∃ s : ↑S.facets, (facetGraph S.facets).Adj t s ∧ t.val ∩ s.val = r := by
  have h1 : (t.val \ r).card = 1 := by
    rw [Finset.card_sdiff_of_subset hr, S.tetCard _ t.property, hc]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have h : a ∈ t.val \ r := by simp [ha]
  obtain ⟨ht, hon⟩ := Finset.mem_sdiff.mp h
  have eq : r = t.val.erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hon (e ▸ hx), hr hx⟩
    · rw [Finset.card_erase_of_mem ht, S.tetCard _ t.property, hc]
  obtain ⟨s, hs, he⟩ := neighbour_at_corner S t a ht
  exact ⟨s, hs, he.trans eq.symm⟩

/-- The two blue vertices of a source link triangle see the same set of
at most three live images. The comparison uses the same ordered ridge
on both ends, so their third pairs agree as well. -/
theorem blue_images_same_in_facet {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (side : ↑S.facets → Bool) (hB : ∀ ⦃t s⦄, (facetGraph S.facets).Adj t s → side t ≠ side s)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (u b c : U) (hbu : b ≠ u) (hcu : c ≠ u) (hbc : b ≠ c)
    (hBzero : edgeCarrier g {u,b} = ∅) (hCzero : edgeCarrier g {u,c} = ∅)
    (t : ↑S.facets) (hu : u ∈ t.val) (hb : b ∈ t.val) (hc : c ∈ t.val) :
    blueImages g u b = blueImages g u c ∧ (blueImages g u b).card ≤ 3 := by
  classical
  let r : Finset U := {u,b,c}
  have hr : r ⊆ t.val := by
    intro x hx
    simp only [r, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hrC : r.card = 3 := by simp [r, hbu.symm, hcu.symm, hbc]
  obtain ⟨s,hAdj,hR⟩ := facet_neighbour_through_ridge S t r hr hrC
  have hu' : u ∈ s.val := (Finset.mem_inter.mp (hR.symm ▸ (by simp [r] : u ∈ r))).2
  have hb' : b ∈ s.val := (Finset.mem_inter.mp (hR.symm ▸ (by simp [r] : b ∈ r))).2
  have hc' : c ∈ s.val := (Finset.mem_inter.mp (hR.symm ▸ (by simp [r] : c ∈ r))).2
  obtain ⟨a, _, hau, hab, hac, _, _, hT⟩ := split_corner_two_zero g hFS t (hSplit t)
    u b c hu hb hc hbu hcu hbc hBzero hCzero
  obtain ⟨d, _, hdu, hdb, hdc, _, _, hS⟩ := split_corner_two_zero g hFS s (hSplit s)
    u b c hu' hb' hc' hbu hcu hbc hBzero hCzero
  obtain ⟨p,q,hPhase⟩ := phase_functions g hFS side hB hSplit u
  have prove_ordered {t s : ↑S.facets} {a d : U} (hAdj : (facetGraph S.facets).Adj t s)
      (hst : side t = true) (haU : a ≠ u) (haB : a ≠ b) (haC : a ≠ c)
      (hdU : d ≠ u) (hdB : d ≠ b) (hdC : d ≠ c)
      (ht : t.val = {u,b,c,a}) (hs : s.val = {u,b,c,d}) :
      blueImages g u b = blueImages g u c ∧ (blueImages g u b).card ≤ 3 := by
    have swap (z : U) : ({u,b,c,z} : Finset U) = {u,c,b,z} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hBimg := blue_images_from_ordered_face g hFS side hB hSplit u b c a d hbu.symm hcu hbc.symm
      haU haB haC hdU hdB hdC hBzero hCzero hAdj ht hs hst p q hPhase
    have hCimg := blue_images_from_ordered_face g hFS side hB hSplit u c b a d hcu.symm hbu hbc
      haU haC haB hdU hdC hdB hCzero hBzero hAdj (ht.trans (swap a)) (hs.trans (swap d)) hst p q hPhase
    refine ⟨hBimg.trans hCimg.symm, ?_⟩
    rw [hBimg]
    calc
      _ ≤ ({edgeCarrier g {u,d}, {q a,p d}} : Finset (Finset V)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({({q a,p d} : Finset V)} : Finset (Finset V)).card + 1 + 1 := by
        gcongr
        exact Finset.card_insert_le _ _
      _ = 3 := by simp
  cases h : side t
  · have hh : side s = true := by
      have hn := hB hAdj
      cases e : side s <;> simp_all
    exact prove_ordered hAdj.symm hh hdu hdb hdc hau hab hac hS hT
  · exact prove_ordered hAdj h hau hab hac hdu hdb hdc hT hS

/-- Every live edge through an original vertex is seen in one common set
of at most three target pairs, by connectivity of its facet star. -/
theorem common_blue_image_set {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (u : U) :
    ∃ I : Finset (Finset V), I.card ≤ 3 ∧ ∀ r : U, ({u,r} : Finset U) ∈ faces S.facets 2 →
      (edgeCarrier g {u,r}).Nonempty → edgeCarrier g {u,r} ∈ I := by
  classical
  obtain ⟨side,hsB⟩ := hB
  let R : Set ↑S.facets := {t | ({u} : Finset U) ⊆ t.val}
  let G := (facetGraph S.facets).induce R
  have hConn : G.Connected := S.vertexLinkConnected u
  have hU (t : ↑R) : u ∈ t.val.val := Finset.singleton_subset_iff.mp t.property
  have pick₂ (t : ↑R) : ∃ b c : U, b ∈ t.val.val ∧ c ∈ t.val.val ∧
      b ≠ u ∧ c ≠ u ∧ b ≠ c ∧ edgeCarrier g {u,b} = ∅ ∧ edgeCarrier g {u,c} = ∅ := by
    obtain ⟨a,ha,hau,_,hUnique⟩ := split_corner_has_one_live g hFS t.val (hSplit _) u (hU t)
    have hA : a ∈ t.val.val.erase u := Finset.mem_erase.mpr ⟨hau,ha⟩
    have hC : ((t.val.val.erase u).erase a).card = 2 := by
      rw [Finset.card_erase_of_mem hA, Finset.card_erase_of_mem (hU t), S.tetCard _ t.val.property]
    obtain ⟨b,c,hbc,hbc'⟩ := Finset.card_eq_two.mp hC
    have hB : b ∈ (t.val.val.erase u).erase a := by simp [hbc']
    have hC : c ∈ (t.val.val.erase u).erase a := by simp [hbc']
    obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hB
    obtain ⟨hca,hc⟩ := Finset.mem_erase.mp hC
    obtain ⟨hbu,hbt⟩ := Finset.mem_erase.mp hb
    obtain ⟨hcu,hct⟩ := Finset.mem_erase.mp hc
    exact ⟨b,c,hbt,hct,hbu,hcu,hbc, Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hba ((hUnique b hbt hbu).mp h)), Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hca ((hUnique c hct hcu).mp h))⟩
  have pick (t : ↑R) : ∃ b ∈ t.val.val, b ≠ u ∧ edgeCarrier g {u,b} = ∅ := by
    obtain ⟨b,_,hb,_,hbu,_,_,hBz,_⟩ := pick₂ t
    exact ⟨b,hb,hbu,hBz⟩
  let B (t : ↑R) := (pick t).choose
  have hBspec (t : ↑R) : B t ∈ t.val.val ∧ B t ≠ u ∧ edgeCarrier g {u,B t} = ∅ := (pick t).choose_spec
  let obs (t : ↑R) := blueImages g u (B t)
  have same (t : ↑R) (b : U) (hb : b ∈ t.val.val) (hbu : b ≠ u) (hZ : edgeCarrier g {u,b} = ∅) :
      obs t = blueImages g u b := by
    obtain ⟨hBt,hBu,hBZ⟩ := hBspec t
    by_cases e : B t = b
    · simp [obs, e]
    · exact (blue_images_same_in_facet g hFS side hsB hSplit u (B t) b hBu hbu e hBZ hZ t.val
        (hU t) hBt hb).1
  have card_obs (t : ↑R) : (obs t).card ≤ 3 := by
    obtain ⟨b,c,hb,hc,hbu,hcu,hbc,hBz,hCz⟩ := pick₂ t
    rw [same t b hb hbu hBz]
    exact (blue_images_same_in_facet g hFS side hsB hSplit u b c hbu hcu hbc hBz hCz t.val (hU t) hb hc).2
  have step ⦃t s : ↑R⦄ (hts : G.Adj t s) : obs t = obs s := by
    let A := t.val.val ∩ s.val.val
    have hAu : u ∈ A := Finset.mem_inter.mpr ⟨hU t,hU s⟩
    obtain ⟨a,ha,hau,_,hUnique⟩ := split_corner_has_one_live g hFS t.val (hSplit _) u (hU t)
    have hC : (A.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem hAu, show A.card = 3 from hts.2]
    have hPos : 0 < ((A.erase u).erase a).card := by
      by_cases h : a ∈ A.erase u
      · rw [Finset.card_erase_of_mem h,hC]
        decide
      · rw [Finset.erase_eq_of_notMem h,hC]
        decide
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hPos
    obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbu,hbs⟩ := Finset.mem_erase.mp hb
    obtain ⟨ht,hs⟩ := Finset.mem_inter.mp hbs
    have hZ : edgeCarrier g {u,b} = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hba ((hUnique b ht hbu).mp h))
    exact (same t b ht hbu hZ).trans (same s b hs hbu hZ).symm
  obtain ⟨t₀,h₀,hu₀⟩ := S.usesAll u
  let t' : ↑R := ⟨⟨t₀,h₀⟩,Finset.singleton_subset_iff.mpr hu₀⟩
  refine ⟨obs t',card_obs t',?_⟩
  intro a ha hLive
  obtain ⟨t,ht,haF⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨hSub,hc⟩ := Finset.mem_powersetCard.mp haF
  have htu : u ∈ t := hSub (by simp)
  have hta : a ∈ t := hSub (by simp)
  let t'' : ↑R := ⟨⟨t,ht⟩,Finset.singleton_subset_iff.mpr htu⟩
  obtain ⟨hBt,hBu,hBZ⟩ := hBspec t''
  have haU : a ≠ u := by intro e; simp [e] at hc
  have haB : a ≠ B t'' := fun e => (Finset.nonempty_iff_ne_empty.mp hLive) (e.symm ▸ hBZ)
  have hF : ({u,B t'',a} : Finset U) ∈ faces S.facets 3 := by
    refine Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_powersetCard.mpr ⟨?_,by simp [hBu.symm,haU.symm,haB.symm]⟩⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact htu
    · exact hBt
    · exact hta
  have hr : a ∈ blueReds g u (B t'') := (mem_blueReds g _ _ _).mpr ⟨hF,hLive⟩
  have hIn : edgeCarrier g {u,a} ∈ obs t'' := Finset.mem_image.mpr ⟨a,hr,rfl⟩
  exact constant_on_connected G hConn obs step t'' t' ▸ hIn

#print axioms blue_images_same_in_facet
#print axioms common_blue_image_set

end TruthMines.ShortLinkReconstruction
