module

public import TruthMines.ShortLinkReconstruction.EdgeTransport
public import TruthMines.ShortLinkReconstruction.ZeroTiles

/-!
# The forced majority transposition in the two-and-two regime
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

theorem zero_edge_radial_fixes_minority {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (a b x : U) (hab : a ≠ b) (hxe : x ∉ ({a, b} : Finset U))
    {t s : ↑S.facets} (h : (facetGraph S.facets).Adj t s)
    (haT : a ∈ t.val) (haS : a ∈ s.val) (hbT : b ∈ t.val) (hbS : b ∈ s.val)
    (hxT : x ∈ t.val) (hxS : x ∈ s.val)
    (hZero : edgeCarrier g {a, b} = ∅) (hRad : (edgeCarrier g {x, a}).Nonempty) :
    (canonicalCorner g t ⟨b, hbT⟩).val = (canonicalCorner g s ⟨b, hbS⟩).val := by
  classical
  let e : Finset U := {a, b}
  have hsub (z : ↑S.facets) (ha : a ∈ z.val) (hb : b ∈ z.val) : e ⊆ z.val := by
    intro y hy
    rcases (by simpa only [e, Finset.mem_insert, Finset.mem_singleton] using hy :
      y = a ∨ y = b) with rfl | rfl <;> assumption
  have he : e ∈ faces S.facets 2 := tetra_pair_is_edge S t e (by simp [e, hab]) (hsub t haT hbT)
  have hSix : (incident S.facets e).card = 6 := by
    rcases hFS e he with h4 | h6
    · have h' := marked_four_edge_carrier g e he h4
      simp [e, hZero] at h'
    · exact h6
  obtain ⟨T, L, hM, hT, hScope⟩ := marked_zero_edge_rolling g e he hSix hZero
  have hFix (i j : Fin 6) (hjNext : j = i + 1) {u w : ↑S.facets}
      (hi : T i = g u) (hj : T j = g w) (xU : x ∈ u.val) (xW : x ∈ w.val)
      (bU : b ∈ u.val) (bW : b ∈ w.val) :
      (canonicalCorner g u ⟨b, bU⟩).val = (canonicalCorner g w ⟨b, bW⟩).val := by
    subst j
    have hi' : g.symm (T i) = u := (congrArg g.symm hi).trans (g.symm_apply_apply u)
    have hj' : g.symm (T (i + 1)) = w := (congrArg g.symm hj).trans (g.symm_apply_apply w)
    subst u
    subst w
    exact rolling_carried_radial_fixes_corner g hFS a b x hab T L hM hT hScope i
      (Finset.mem_inter.mpr ⟨xU, xW⟩) hxe hRad bU bW
  obtain ⟨i, hi⟩ := (hScope (g t)).mpr (by simpa using hsub t haT hbT)
  obtain ⟨j, hj⟩ := (hScope (g s)).mpr (by simpa using hsub s haS hbS)
  have h' : (facetGraph K.facets).Adj (T i) (T j) := by rw [hi, hj]; exact g.map_rel_iff.mpr h
  rcases (hT i j).mp h' with hm | hp
  · exact (hFix j i (by rw [hm, hex_prev_succ]) hj hi hxS hxT hbS hbT).symm
  · exact hFix i j hp hi hj hxT hxS hbT hbS

omit [Fintype V] in
theorem localImage_eq_triple {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (a b c : ↑t.val) :
    localImage g t {a.val, b.val, c.val} =
      {(canonicalCorner g t a).val, (canonicalCorner g t b).val, (canonicalCorner g t c).val} := by
  ext z
  rw [mem_localImage]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨d, h | h | h, rfl⟩
    · exact Or.inl (congrArg (fun q => (canonicalCorner g t q).val) (Subtype.ext h))
    · exact Or.inr (Or.inl (congrArg (fun q => (canonicalCorner g t q).val) (Subtype.ext h)))
    · exact Or.inr (Or.inr (congrArg (fun q => (canonicalCorner g t q).val) (Subtype.ext h)))
  · rintro (h | h | h)
    · exact ⟨a, Or.inl rfl, h.symm⟩
    · exact ⟨b, Or.inr (Or.inl rfl), h.symm⟩
    · exact ⟨c, Or.inr (Or.inr rfl), h.symm⟩

/-- A face with a live majority pair and zero-carrier minority pairs is
transported by the majority transposition. -/
theorem majority_transposition {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    {t s : ↑S.facets} (hAdj : (facetGraph S.facets).Adj t s)
    (a b c : U) (hR : t.val ∩ s.val = {a,b,c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hLive : (edgeCarrier g {a,b}).Nonempty) (hZero : edgeCarrier g {a,c} = ∅)
    (haT : a ∈ t.val) (haS : a ∈ s.val) (hbT : b ∈ t.val) (hbS : b ∈ s.val)
    (hcT : c ∈ t.val) (hcS : c ∈ s.val) :
    (canonicalCorner g t ⟨a, haT⟩).val = (canonicalCorner g s ⟨b, hbS⟩).val ∧
    (canonicalCorner g t ⟨b, hbT⟩).val = (canonicalCorner g s ⟨a, haS⟩).val ∧
    (canonicalCorner g t ⟨c, hcT⟩).val = (canonicalCorner g s ⟨c, hcS⟩).val := by
  classical
  let a₀ := (canonicalCorner g t ⟨a, haT⟩).val
  let b₀ := (canonicalCorner g t ⟨b, hbT⟩).val
  let c₀ := (canonicalCorner g t ⟨c, hcT⟩).val
  let a₁ := (canonicalCorner g s ⟨a, haS⟩).val
  let b₁ := (canonicalCorner g s ⟨b, hbS⟩).val
  let c₁ := (canonicalCorner g s ⟨c, hcS⟩).val
  have hEqC : c₀ = c₁ := zero_edge_radial_fixes_minority g hFS a c b hac (by simp [hab.symm, hbc])
    hAdj haT haS hcT hcS hbT hbS hZero (by simpa only [Finset.pair_comm] using hLive)
  have hst : localImage g t {a,b,c} = localImage g s {a,b,c} := by
    rw [← hR, localImage_ridge g hAdj, Finset.inter_comm t.val s.val, localImage_ridge g hAdj.symm,
      Finset.inter_comm]
  have hSet : ({a₀,b₀,c₀} : Finset V) = {a₁,b₁,c₁} :=
    (localImage_eq_triple g t ⟨a, haT⟩ ⟨b, hbT⟩ ⟨c, hcT⟩).symm.trans
      (hst.trans (localImage_eq_triple g s ⟨a, haS⟩ ⟨b, hbS⟩ ⟨c, hcS⟩))
  have hTSub : ({a,c} : Finset U) ⊆ t.val := by
    intro z hz
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz : z = a ∨ z = c)
      with rfl | rfl <;> assumption
  have hSSub : ({a,c} : Finset U) ⊆ s.val := by
    intro z hz
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz : z = a ∨ z = c)
      with rfl | rfl <;> assumption
  have hMov := (marked_edge_changes_iff_unrecovered g hFS hB {a,c}
    (tetra_pair_is_edge S t _ (by simp [hac]) hTSub) hAdj hTSub hSSub).mpr (by simp [hZero])
  have haChange : a₁ ≠ a₀ := by
    intro e
    apply hMov
    have h1 := localImage_eq_pair g t ⟨a, haT⟩ ⟨c, hcT⟩
    have h2 := localImage_eq_pair g s ⟨a, haS⟩ ⟨c, hcS⟩
    change localImage g t {a,c} = ({a₀,c₀} : Finset V) at h1
    change localImage g s {a,c} = ({a₁,c₁} : Finset V) at h2
    rw [h1, h2, e, hEqC]
  have haC : a₁ ≠ c₀ := by
    rw [hEqC]
    exact fun h => hac (congrArg Subtype.val ((canonicalCorner g s).injective (Subtype.ext h)))
  have hbC : b₁ ≠ c₀ := by
    rw [hEqC]
    exact fun h => hbc (congrArg Subtype.val ((canonicalCorner g s).injective (Subtype.ext h)))
  have hbA : b₁ ≠ a₁ :=
    fun h => hab (congrArg Subtype.val ((canonicalCorner g s).injective (Subtype.ext h.symm)))
  have haMem : a₁ ∈ ({a₀,b₀,c₀} : Finset V) := by rw [hSet]; simp
  have hbMem : b₁ ∈ ({a₀,b₀,c₀} : Finset V) := by rw [hSet]; simp
  have h₁ : a₁ = b₀ := by
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using haMem :
      a₁ = a₀ ∨ a₁ = b₀ ∨ a₁ = c₀) with h | h | h
    · exact (haChange h).elim
    · exact h
    · exact (haC h).elim
  have h₂ : b₁ = a₀ := by
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hbMem :
      b₁ = a₀ ∨ b₁ = b₀ ∨ b₁ = c₀) with h | h | h
    · exact h
    · exact (hbA (h.trans h₁.symm)).elim
    · exact (hbC h).elim
  exact ⟨h₂.symm, h₁.symm, hEqC⟩

theorem live_pairs_opposite_from_one {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (e : Finset U)
    (hSplit : ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f}) (he : e ∈ livePairs g t) :
    livePairs g t = {e, t.val \ e} := by
  obtain ⟨f, hf, hF⟩ := hSplit
  have hfSub := ((mem_livePairs g t f).mp hf).1
  rw [hF] at he
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using he :
    e = f ∨ e = t.val \ f) with rfl | rfl
  · exact hF
  · rw [hF, finset_complement_involution _ _ hfSub, Finset.pair_comm]

/-- In a globally split comparison, a live edge has its two endpoints
exchanged at every containing face, and its image pair is recovered. -/
theorem live_edge_transposes {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (a b : U) (hab : a ≠ b) (hLive : (edgeCarrier g {a,b}).Nonempty)
    {t s : ↑S.facets} (hAdj : (facetGraph S.facets).Adj t s)
    (haT : a ∈ t.val) (haS : a ∈ s.val) (hbT : b ∈ t.val) (hbS : b ∈ s.val) :
    (canonicalCorner g t ⟨a, haT⟩).val = (canonicalCorner g s ⟨b, hbS⟩).val ∧
      (canonicalCorner g t ⟨b, hbT⟩).val = (canonicalCorner g s ⟨a, haS⟩).val := by
  classical
  let e : Finset U := {a,b}
  let r := t.val ∩ s.val
  have hSub : e ⊆ r := by
    intro z hz
    rcases (by simpa only [e, Finset.mem_insert, Finset.mem_singleton] using hz : z = a ∨ z = b) with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨haT, haS⟩
    · exact Finset.mem_inter.mpr ⟨hbT, hbS⟩
  have he : e.card = 2 := by simp [e, hab]
  have hR : r.card = 3 := hAdj.2
  have hOne : (r \ e).card = 1 := by rw [Finset.card_sdiff_of_subset hSub, hR, he]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hOne
  have hcr : c ∈ r \ e := by simp [hc]
  obtain ⟨hcr', hce⟩ := Finset.mem_sdiff.mp hcr
  have hR' : r = ({a,b,c} : Finset U) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
        z = a ∨ z = b ∨ z = c) with h | h | h
      · exact h.symm ▸ hSub (by simp [e])
      · exact h.symm ▸ hSub (by simp [e])
      · exact h.symm ▸ hcr'
    · rw [hR]
      simp [hab, show a ≠ c from fun h => hce (h ▸ (show a ∈ e by simp [e])),
        show b ≠ c from fun h => hce (h ▸ (show b ∈ e by simp [e]))]
  have eLive : e ∈ livePairs g t := (mem_livePairs g t e).mpr
    ⟨hSub.trans Finset.inter_subset_left, he, Finset.nonempty_iff_ne_empty.mp hLive⟩
  have hLiveEq := live_pairs_opposite_from_one g t e (hSplit t) eLive
  have hC0 : edgeCarrier g {a,c} = ∅ := by
    by_contra hn
    have hA : ({a,c} : Finset U) ∈ livePairs g t := (mem_livePairs g t _).mpr
      ⟨by
        intro z hz
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
          z = a ∨ z = c) with rfl | rfl
        · exact haT
        · exact (Finset.mem_inter.mp hcr').1,
        by simp [show a ≠ c from fun e' => hce (e' ▸ (show a ∈ e by simp [e]))], hn⟩
    rw [hLiveEq] at hA
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hA :
      ({a,c} : Finset U) = e ∨ ({a,c} : Finset U) = t.val \ e) with h | h
    · exact hce (h ▸ (by simp : c ∈ ({a,c} : Finset U)))
    · exact (Finset.mem_sdiff.mp (h ▸ (by simp : a ∈ ({a,c} : Finset U)))).2 (by simp [e])
  have hTrans := majority_transposition g hFS hB hAdj a b c hR' hab
    (fun e' => hce (e' ▸ (show a ∈ e by simp [e])))
    (fun e' => hce (e' ▸ (show b ∈ e by simp [e]))) hLive hC0
    haT haS hbT hbS (Finset.mem_inter.mp hcr').1 (Finset.mem_inter.mp hcr').2
  exact ⟨hTrans.1, hTrans.2.1⟩

theorem split_live_edge_recovered {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (e : Finset U) (he : e ∈ faces S.facets 2) (hLive : (edgeCarrier g e).Nonempty) :
    (edgeCarrier g e).card = 2 := by
  classical
  obtain ⟨t, ht, heT⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hSub, hc⟩ := Finset.mem_powersetCard.mp heT
  obtain ⟨a,b,hab,hE⟩ := Finset.card_eq_two.mp hc
  let R : Set ↑S.facets := {q | e ⊆ q.val}
  let G := (facetGraph S.facets).induce R
  let obs (q : ↑R) := localImage g q.val e
  let q₀ : ↑R := ⟨⟨t, ht⟩, hSub⟩
  have hStep ⦃u w : ↑R⦄ (h : G.Adj u w) : obs u = obs w := by
    have haU : a ∈ u.val.val := u.property (by simp [hE])
    have haW : a ∈ w.val.val := w.property (by simp [hE])
    have hbU : b ∈ u.val.val := u.property (by simp [hE])
    have hbW : b ∈ w.val.val := w.property (by simp [hE])
    obtain ⟨hA, hB⟩ := live_edge_transposes g hFS hB hSplit a b hab (by rwa [← hE]) h haU haW hbU hbW
    change (canonicalCorner g u.val ⟨a, haU⟩).val = (canonicalCorner g w.val ⟨b, hbW⟩).val at hA
    change (canonicalCorner g u.val ⟨b, hbU⟩).val = (canonicalCorner g w.val ⟨a, haW⟩).val at hB
    change localImage g u.val e = localImage g w.val e
    rw [hE, localImage_eq_pair g u.val ⟨a, haU⟩ ⟨b, hbU⟩, localImage_eq_pair g w.val ⟨a, haW⟩ ⟨b, hbW⟩,
      hA, hB, Finset.pair_comm]
  have heq : edgeCarrier g e = obs q₀ := by
    apply Finset.Subset.antisymm (edgeCarrier_subset_localImage g e hc q₀.val q₀.property)
    intro v hv
    apply (mem_edgeCarrier g e v).mpr
    intro q hq
    let q' : ↑R := ⟨q, hq⟩
    have hC : obs q₀ = obs q' := constant_on_connected G (S.edgeLinkConnected e he) obs hStep q₀ q'
    change localImage g q₀.val e = localImage g q e at hC
    change v ∈ localImage g q₀.val e at hv
    have hv' : v ∈ localImage g q e := hC ▸ hv
    obtain ⟨z, _, rfl⟩ := (mem_localImage g q e v).mp hv'
    exact (canonicalCorner g q z).property
  rw [heq]
  exact (localImage_card g q₀.val q₀.property).trans hc

#print axioms zero_edge_radial_fixes_minority
#print axioms majority_transposition
#print axioms split_live_edge_recovered

end TruthMines.ShortLinkReconstruction
