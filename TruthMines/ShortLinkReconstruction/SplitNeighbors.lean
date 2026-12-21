module

public import TruthMines.ShortLinkReconstruction.MajorityTransport

/-!
# One live neighbor and two zero-carrier neighbors at a split corner
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

theorem split_corner_has_one_live {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (t : ↑S.facets) (hSplit : ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (u : U) (hu : u ∈ t.val) :
    ∃ a ∈ t.val, a ≠ u ∧
      (edgeCarrier g {u,a}).Nonempty ∧
      ∀ b ∈ t.val, b ≠ u → ((edgeCarrier g {u,b}).Nonempty ↔ b = a) := by
  classical
  have hex : ∃ f ∈ livePairs g t, u ∈ f := by
    obtain ⟨f, hf, _⟩ := hSplit
    by_cases huf : u ∈ f
    · exact ⟨f, hf, huf⟩
    · exact ⟨t.val \ f, opposite_live_mem g hFS t f hf, Finset.mem_sdiff.mpr ⟨hu, huf⟩⟩
  obtain ⟨f, hf, huf⟩ := hex
  obtain ⟨hsub, hfC, hLive⟩ := (mem_livePairs g t f).mp hf
  have hc : (f.erase u).card = 1 := by rw [Finset.card_erase_of_mem huf, hfC]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  have haE : a ∈ f.erase u := by simp [ha]
  obtain ⟨han, haf⟩ := Finset.mem_erase.mp haE
  have hF : f = {u,a} := by
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hb
      by_cases h : b = u
      · exact Or.inl h
      · have h' := Finset.mem_erase.mpr ⟨h, hb⟩
        rw [ha, Finset.mem_singleton] at h'
        exact Or.inr h'
    · exact fun h => h.elim (fun e => e.symm ▸ huf) (fun e => e.symm ▸ haf)
  have hP := live_pairs_opposite_from_one g t f hSplit hf
  refine ⟨a, hsub haf, han, Finset.nonempty_iff_ne_empty.mpr (hF ▸ hLive), ?_⟩
  intro b hb hbu
  constructor
  · intro h
    have he : ({u,b} : Finset U) ∈ livePairs g t := (mem_livePairs g t _).mpr ⟨by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption, by simp [hbu.symm], Finset.nonempty_iff_ne_empty.mp h⟩
    rw [hP] at he
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using he :
      ({u,b} : Finset U) = f ∨ ({u,b} : Finset U) = t.val \ f) with h | h
    · have h' : b ∈ ({u,a} : Finset U) := by rw [← hF, ← h]; simp
      exact (Finset.mem_insert.mp h').elim (fun e => (hbu e).elim) Finset.mem_singleton.mp
    · exact ((Finset.mem_sdiff.mp (h ▸ (by simp : u ∈ ({u,b} : Finset U)))).2 huf).elim
  · rintro rfl
    exact Finset.nonempty_iff_ne_empty.mpr (hF ▸ hLive)

/-- A split tetrahedron with two specified zero neighbors has exactly one
other vertex. That other vertex is a live neighbor, and the two zeros
form the opposite live pair. -/
theorem split_corner_two_zero {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (t : ↑S.facets)
    (hSplit : ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (u b c : U) (hu : u ∈ t.val) (hb : b ∈ t.val) (hc : c ∈ t.val)
    (hbu : b ≠ u) (hcu : c ≠ u) (hbc : b ≠ c)
    (hB : edgeCarrier g {u,b} = ∅) (hC : edgeCarrier g {u,c} = ∅) :
    ∃ r ∈ t.val, r ≠ u ∧ r ≠ b ∧ r ≠ c ∧
      (edgeCarrier g {u,r}).Nonempty ∧ (edgeCarrier g {b,c}).Nonempty ∧ t.val = {u,b,c,r} := by
  classical
  obtain ⟨a, ha, hau, hLive, hunique⟩ := split_corner_has_one_live g hFS t hSplit u hu
  have hab : a ≠ b := fun h => (Finset.nonempty_iff_ne_empty.mp hLive) (h.symm ▸ hB)
  have hac : a ≠ c := fun h => (Finset.nonempty_iff_ne_empty.mp hLive) (h.symm ▸ hC)
  have hTet : t.val = {u,b,c,a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [S.tetCard _ t.property]
      simp [hbu.symm, hcu.symm, hau.symm, hbc, hab.symm, hac.symm]
  let e : Finset U := {u,a}
  have he : e ∈ livePairs g t := (mem_livePairs g t e).mpr
    ⟨by
      intro z hz
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption, by simp [e, hau.symm],
      Finset.nonempty_iff_ne_empty.mp hLive⟩
  have hef := opposite_live_mem g hFS t e he
  have hE : t.val \ e = ({b,c} : Finset U) := by
    ext y
    simp only [hTet, e, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    have h1 : y = b → y ≠ u ∧ y ≠ a := fun h => ⟨h.trans_ne hbu, h.trans_ne hab.symm⟩
    have h2 : y = c → y ≠ u ∧ y ≠ a := fun h => ⟨h.trans_ne hcu, h.trans_ne hac.symm⟩
    tauto
  rw [hE] at hef
  exact ⟨a, ha, hau, hab, hac, hLive, Finset.nonempty_iff_ne_empty.mpr ((mem_livePairs g t _).mp hef).2.2, hTet⟩

#print axioms split_corner_has_one_live
#print axioms split_corner_two_zero

end TruthMines.ShortLinkReconstruction
