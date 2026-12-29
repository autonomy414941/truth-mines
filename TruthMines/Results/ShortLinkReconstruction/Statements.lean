module

public import TruthMines.Results.ShortLinkReconstruction.Statement

/-!
# Basic combinatorial lemmas for closed triangulations
-/
@[expose] public section

namespace TruthMines.Results.ShortLinkReconstruction

open Finset

variable {V : Type*} [DecidableEq V]

/-- Two different 2-faces cannot have the same list of at least three incident
facets: their union contains a triangle, which has only two incident facets. -/
theorem edge_eq_of_incident_eq (S : ClosedTriangulation V) (e f : Finset V)
    (he : e.card = 2) (hf : f.card = 2) (hthree : 3 ≤ (incident S.facets e).card)
    (hinc : incident S.facets e = incident S.facets f) : e = f := by
  by_contra hne
  have hnot : ¬ f ⊆ e := by
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by rw [he, hf])).symm
  obtain ⟨x, hxf, hxe⟩ := Finset.not_subset.mp hnot
  let r := insert x e
  have hrc : r.card = 3 := by simp [r, hxe, he]
  have hrall : incident S.facets e ⊆ incident S.facets r := by
    intro t ht
    have ht' : t ∈ incident S.facets f := hinc ▸ ht
    rcases Finset.mem_filter.mp ht with ⟨hfac, hsub⟩
    have hxt := (Finset.mem_filter.mp ht').2 hxf
    refine Finset.mem_filter.mpr ⟨hfac, ?_⟩
    intro a ha
    simp only [r, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact hxt
    · exact hsub ha
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hthree)
  have htr := Finset.mem_filter.mp (hrall ht)
  have hr : r ∈ faces S.facets 3 :=
    Finset.mem_biUnion.mpr ⟨t, htr.1, Finset.mem_powersetCard.mpr ⟨htr.2, hrc⟩⟩
  have hle := Finset.card_le_card hrall
  rw [S.closedRidges r hr] at hle
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (le_trans hthree hle)

theorem ridge_neighbour_inj (S : ClosedTriangulation V) (t y z : ↑S.facets)
    (hy : (facetGraph S.facets).Adj t y) (hz : (facetGraph S.facets).Adj t z)
    (hr : t.val ∩ y.val = t.val ∩ z.val) : y = z := by
  let r := t.val ∩ y.val
  have hrS : r ∈ faces S.facets 3 :=
    Finset.mem_biUnion.mpr ⟨t.val, t.property,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hy.2⟩⟩
  have hym : y.val ∈ incident S.facets r :=
    Finset.mem_filter.mpr ⟨y.property, Finset.inter_subset_right⟩
  have htm : t.val ∈ incident S.facets r :=
    Finset.mem_filter.mpr ⟨t.property, Finset.inter_subset_left⟩
  have hzm : z.val ∈ incident S.facets r := Finset.mem_filter.mpr ⟨z.property, by
    rw [show r = t.val ∩ z.val from hr]
    exact Finset.inter_subset_right⟩
  have hty : t.val ≠ y.val := fun h => hy.1 (Subtype.ext h)
  have hpair : ({t.val, y.val} : Finset (Finset V)) = incident S.facets r := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact htm
      · exact hym
    · rw [S.closedRidges r hrS]
      simp [hty]
  rw [← hpair] at hzm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
  rcases hzm with h | h
  · exact (hz.1 (Subtype.ext h.symm)).elim
  · exact Subtype.ext h.symm

/-- Every simplex in the dual of an edge star has at most two neighbours.
The map to the unique omitted corner lands in the complement of the edge. -/
theorem edge_star_max_two (S : ClosedTriangulation V) (e : Finset V) (he : e.card = 2)
    (t y z w : ↑S.facets) (ht : e ⊆ t.val)
    (hye : e ⊆ y.val) (hze : e ⊆ z.val) (hwe : e ⊆ w.val)
    (hyz : y ≠ z)
    (hy : (facetGraph S.facets).Adj t y) (hz : (facetGraph S.facets).Adj t z)
    (hw : (facetGraph S.facets).Adj t w) : w = y ∨ w = z := by
  classical
  have omitted (b : ↑S.facets) (hb : (facetGraph S.facets).Adj t b) (he' : e ⊆ b.val) :
      ∃ v ∈ t.val \ e, t.val ∩ b.val = t.val.erase v := by
    let r := t.val ∩ b.val
    have hrsub : r ⊆ t.val := Finset.inter_subset_left
    have hrone : (t.val \ r).card = 1 := by
      rw [Finset.card_sdiff_of_subset hrsub, S.tetCard t.val t.property,
        show r.card = 3 from hb.2]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hrone
    have hm : v ∈ t.val \ r := by simp [hv]
    have hvr := Finset.mem_sdiff.mp hm
    have heR : e ⊆ r := fun a ha => Finset.mem_inter.mpr ⟨ht ha, he' ha⟩
    refine ⟨v, Finset.mem_sdiff.mpr ⟨hvr.1, fun h => hvr.2 (heR h)⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact Finset.mem_erase.mpr ⟨fun h => hvr.2 (h ▸ ha), hrsub ha⟩
    · rw [Finset.card_erase_of_mem hvr.1, S.tetCard t.val t.property,
        show r.card = 3 from hb.2]
  obtain ⟨a, ham, ha⟩ := omitted y hy hye
  obtain ⟨b, hbm, hb⟩ := omitted z hz hze
  obtain ⟨c, hcm, hc⟩ := omitted w hw hwe
  have hab : a ≠ b := fun h => hyz (ridge_neighbour_inj S t y z hy hz (by rw [ha, hb, h]))
  by_cases hca : c = a
  · exact Or.inl (ridge_neighbour_inj S t w y hw hy (by rw [hc, ha, hca]))
  by_cases hcb : c = b
  · exact Or.inr (ridge_neighbour_inj S t w z hw hz (by rw [hc, hb, hcb]))
  have hin : ({c, a, b} : Finset V) ⊆ t.val \ e := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hn := Finset.card_le_card hin
  rw [Finset.card_sdiff_of_subset ht, S.tetCard t.val t.property, he] at hn
  simp [hca, hcb, hab] at hn

theorem neighbour_at_corner (S : ClosedTriangulation V)
    (t : ↑S.facets) (a : V) (ha : a ∈ t.val) :
    ∃ y : ↑S.facets,
      (facetGraph S.facets).Adj t y ∧ t.val ∩ y.val = t.val.erase a := by
  let r := t.val.erase a
  have hrc : r.card = 3 := by rw [show r = t.val.erase a from rfl,
    Finset.card_erase_of_mem ha, S.tetCard t.val t.property]
  have hrt : r ⊆ t.val := Finset.erase_subset _ _
  have hr : r ∈ faces S.facets 3 :=
    Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_powersetCard.mpr ⟨hrt, hrc⟩⟩
  have ht : t.val ∈ incident S.facets r := Finset.mem_filter.mpr ⟨t.property, hrt⟩
  have hpos : 0 < ((incident S.facets r).erase t.val).card := by
    rw [Finset.card_erase_of_mem ht, S.closedRidges r hr]
    decide
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  have hbt : b ≠ t.val := (Finset.mem_erase.mp hb).1
  have hbi := Finset.mem_filter.mp (Finset.mem_erase.mp hb).2
  have hlow : r ⊆ t.val ∩ b := fun a h => Finset.mem_inter.mpr ⟨hrt h, hbi.2 h⟩
  have hcard : (t.val ∩ b).card ≤ 3 := by
    by_contra! hbig
    have hsame : t.val ∩ b = t.val := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
      rw [S.tetCard t.val t.property]
      omega)
    have htB : t.val ⊆ b := by
      rw [← hsame]
      exact Finset.inter_subset_right
    have hab : t.val = b :=
      Finset.eq_of_subset_of_card_le htB (by rw [S.tetCard t.val t.property, S.tetCard b hbi.1])
    exact hbt hab.symm
  have hr_eq : r = t.val ∩ b := Finset.eq_of_subset_of_card_le hlow (hrc ▸ hcard)
  exact ⟨⟨b, hbi.1⟩, ⟨fun h => hbt (congrArg Subtype.val h).symm, hr_eq ▸ hrc⟩, hr_eq.symm⟩

/-- Every edge-star facet has two distinct neighbours within that star. -/
theorem edge_star_two (S : ClosedTriangulation V) (e : Finset V) (he : e.card = 2)
    (t : ↑S.facets) (ht : e ⊆ t.val) :
    ∃ y : ↑S.facets, e ⊆ y.val ∧ ∃ z : ↑S.facets, e ⊆ z.val ∧
      y ≠ z ∧ (facetGraph S.facets).Adj t y ∧ (facetGraph S.facets).Adj t z := by
  have hcard : (t.val \ e).card = 2 := by
    rw [Finset.card_sdiff_of_subset ht, S.tetCard t.val t.property, he]
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ t.val \ e := by simp [hset]
  have hb : b ∈ t.val \ e := by simp [hset]
  obtain ⟨y, hY, hrY⟩ := neighbour_at_corner S t a (Finset.mem_sdiff.mp ha).1
  obtain ⟨z, hZ, hrZ⟩ := neighbour_at_corner S t b (Finset.mem_sdiff.mp hb).1
  have inY : e ⊆ y.val := by
    intro q hq
    have hin : q ∈ t.val ∩ y.val := by
      rw [hrY]
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hq), ht hq⟩
    exact (Finset.mem_inter.mp hin).2
  have inZ : e ⊆ z.val := by
    intro q hq
    have hin : q ∈ t.val ∩ z.val := by
      rw [hrZ]
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hq), ht hq⟩
    exact (Finset.mem_inter.mp hin).2
  have hne : y ≠ z := by
    intro h
    have hR : t.val.erase a = t.val.erase b := by rw [← hrY, ← hrZ, h]
    have hmem : a ∈ t.val.erase b := Finset.mem_erase.mpr ⟨hab, (Finset.mem_sdiff.mp ha).1⟩
    have hn : a ∈ t.val.erase a := hR.symm ▸ hmem
    exact (Finset.mem_erase.mp hn).1 rfl
  exact ⟨y, inY, z, inZ, hne, hY, hZ⟩


end TruthMines.Results.ShortLinkReconstruction
