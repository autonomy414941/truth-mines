module

public import TruthMines.ShortLinkReconstruction.EdgeTransport
public import TruthMines.ShortLinkReconstruction.LocalDirections

/-!
# Realizing the local orientation constraints in an actual marked face
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem corner_pair_is_edge (S : ClosedTriangulation U) (t : ↑S.facets) (a b : ↑t.val)
    (hab : a ≠ b) : ({a.val, b.val} : Finset U) ∈ faces S.facets 2 := by
  refine Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact a.property
    · exact b.property
  · simp [show a.val ≠ b.val from fun h => hab (Subtype.ext h)]

/-- An unrecovered, nonzero-carrier edge is directed toward its unique
carrier in the local corner coordinates. -/
noncomputable def actualDirection {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (a b : ↑t.val) : Fin 3 := by
  classical
  exact if a = b then 0 else if (edgeCarrier g {a.val, b.val}).card = 2 then 0 else
    if (canonicalCorner g t b).val ∈ edgeCarrier g {a.val, b.val} then 1 else 2

theorem actual_direction_zero_iff {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets)
    (a b : ↑t.val) (hab : a ≠ b) :
    actualDirection g t a b = 0 ↔ (edgeCarrier g {a.val, b.val}).card = 2 := by
  classical
  unfold actualDirection
  simp only [ite_eq_right hab]
  split
  · tauto
  · rename_i h
    split <;> simp [h]

theorem actual_arrow_mem {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets)
    (a b : ↑t.val) (h : actualDirection g t a b = 1) :
    a ≠ b ∧ (edgeCarrier g {a.val, b.val}).card ≠ 2 ∧
      (canonicalCorner g t b).val ∈ edgeCarrier g {a.val, b.val} := by
  classical
  unfold actualDirection at h
  split at h
  · contradiction
  · rename_i hne
    split at h
    · contradiction
    · rename_i hn
      split at h
      · exact ⟨hne, hn, by assumption⟩
      · contradiction

theorem actual_direction_flip {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty)
    (t : ↑S.facets) (a b : ↑t.val) (hab : a ≠ b) :
    actualDirection g t a b = flipDirection (actualDirection g t b a) := by
  classical
  let E : Finset U := {a.val, b.val}
  let C := edgeCarrier g E
  have he := corner_pair_is_edge S t a b hab
  have hcd : C.card ≤ 2 := marked_edge_carrier_le_two g hFS E he
  have hp := Finset.card_pos.mpr (hNZ E he)
  have hs : ({b.val, a.val} : Finset U) = E := by
    ext x
    simp only [E, Finset.mem_insert, Finset.mem_singleton, or_comm]
  unfold actualDirection
  rw [hs]
  change (if a = b then 0 else if C.card = 2 then 0 else
    if (canonicalCorner g t b).val ∈ C then 1 else 2) =
    flipDirection (if b = a then 0 else if C.card = 2 then 0 else
      if (canonicalCorner g t a).val ∈ C then 1 else 2)
  by_cases h2 : C.card = 2
  · simp [hab, hab.symm, h2, flipDirection]
  change 0 < C.card at hp
  have h1 : C.card = 1 := by omega
  have hSub : C ⊆ ({(canonicalCorner g t a).val, (canonicalCorner g t b).val} : Finset V) := by
    rw [← localImage_eq_pair]
    apply edgeCarrier_subset_localImage
    · simp [E, show a.val ≠ b.val from fun e => hab (Subtype.ext e)]
    · intro x hx
      rcases (by simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hx :
        x = a.val ∨ x = b.val) with rfl | rfl
      · exact a.property
      · exact b.property
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  have hm : v ∈ ({(canonicalCorner g t a).val, (canonicalCorner g t b).val} : Finset V) :=
    hSub (by simp [hv])
  have hne : (canonicalCorner g t a).val ≠ (canonicalCorner g t b).val :=
    fun h => hab ((canonicalCorner g t).injective (Subtype.ext h))
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm :
    v = (canonicalCorner g t a).val ∨ v = (canonicalCorner g t b).val) with e | e
  · have hCa : (canonicalCorner g t a).val ∈ C := by simp [hv, e]
    have hCb : (canonicalCorner g t b).val ∉ C := by simp [hv, e, hne.symm]
    simp [hab, hab.symm, h2, hCa, hCb, flipDirection]
  · have hCb : (canonicalCorner g t b).val ∈ C := by simp [hv, e]
    have hCa : (canonicalCorner g t a).val ∉ C := by simp [hv, e, hne]
    simp [hab, hab.symm, h2, hCa, hCb, flipDirection]

/-- Every triangle of an actual tetrahedron has an allowed local arrow
configuration, assuming all marked edge carriers are nonempty. -/
theorem actual_face_direction_shape {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty)
    (t : ↑S.facets) (a b c : ↑t.val) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    FaceDirectionShape (actualDirection g t) a b c := by
  classical
  let A : Fin 3 → ↑t.val := ![a, b, c]
  let r : Finset U := {a.val, b.val, c.val}
  have rSub : r ⊆ t.val := by
    intro x hx
    simp only [r, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Subtype.property _
  have rCard : r.card = 3 := by
    simp [r, show a.val ≠ b.val from fun h => hab (Subtype.ext h),
      show a.val ≠ c.val from fun h => hac (Subtype.ext h),
      show b.val ≠ c.val from fun h => hbc (Subtype.ext h)]
  have ho : (t.val \ r).card = 1 := by
    rw [Finset.card_sdiff_of_subset rSub, S.tetCard _ t.property, rCard]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ho
  have hxo : x ∈ t.val \ r := by simp [hx]
  obtain ⟨hxt, hxr⟩ := Finset.mem_sdiff.mp hxo
  have he : r = t.val.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => hxr (e ▸ hy), rSub hy⟩
    · rw [Finset.card_erase_of_mem hxt, S.tetCard _ t.property, rCard]
  obtain ⟨s, hAdj, hr⟩ := neighbour_at_corner S t x hxt
  have hR : t.val ∩ s.val = r := hr.trans he.symm
  have hAm (i : Fin 3) : (A i).val ∈ r := by fin_cases i <;> simp [A, r]
  have hAI : Function.Injective A := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [A, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  let B (i : Fin 3) : ↑s.val :=
    ⟨(A i).val, (Finset.mem_inter.mp (hR.symm ▸ hAm i)).2⟩
  let l : Fin 3 ↪ V := (⟨A, hAI⟩ : Fin 3 ↪ ↑t.val).trans (cornerEmbedding g t)
  let m (i : Fin 3) : V := (canonicalCorner g s (B i)).val
  have hMI : Function.Injective m := by
    intro i j h
    have hb : B i = B j := (canonicalCorner g s).injective (Subtype.ext h)
    exact hAI (Subtype.ext (congrArg (fun b : ↑s.val => b.val) hb))
  have hReach (i : Fin 3) : ∃ j : Fin 3, l j = m i := by
    have hm : m i ∈ (g s).val ∩ (g t).val := by
      rw [← localImage_ridge g hAdj.symm, Finset.inter_comm s.val t.val, hR, mem_localImage]
      exact ⟨B i, hAm i, rfl⟩
    rw [Finset.inter_comm, ← localImage_ridge g hAdj, hR, mem_localImage] at hm
    obtain ⟨z, hz, hzi⟩ := hm
    have hZ : z.val = a.val ∨ z.val = b.val ∨ z.val = c.val := by
      simpa only [r, Finset.mem_insert, Finset.mem_singleton] using hz
    rcases hZ with h | h | h
    · exact ⟨0, (congrArg (fun z => (canonicalCorner g t z).val) (Subtype.ext h.symm)).trans hzi⟩
    · exact ⟨1, (congrArg (fun z => (canonicalCorner g t z).val) (Subtype.ext h.symm)).trans hzi⟩
    · exact ⟨2, (congrArg (fun z => (canonicalCorner g t z).val) (Subtype.ext h.symm)).trans hzi⟩
  let f (i : Fin 3) := (hReach i).choose
  have hf (i : Fin 3) : l (f i) = m i := (hReach i).choose_spec
  have hFI : Function.Injective f := fun i j h => hMI ((hf i).symm.trans ((congrArg l h).trans (hf j)))
  have align (i j : Fin 3) (hn : i ≠ j) :
      actualDirection g t (A i) (A j) = facePermDirection f i j := by
    let E : Finset U := {(A i).val, (A j).val}
    let C := edgeCarrier g E
    have heF : E ∈ faces S.facets 2 := corner_pair_is_edge S t (A i) (A j) (fun h => hn (hAI h))
    have hec : E.card = 2 := by simp [E, show (A i).val ≠ (A j).val from fun h => hn (hAI (Subtype.ext h))]
    have hTSub : E ⊆ t.val := by
      intro z hz
      rcases (by simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hz :
        z = (A i).val ∨ z = (A j).val) with rfl | rfl <;> exact Subtype.property _
    have hSSub : E ⊆ s.val := by
      intro z hz
      rcases (by simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hz :
        z = (A i).val ∨ z = (A j).val) with h | h
      · exact h.symm ▸ (B i).property
      · exact h.symm ▸ (B j).property
    have hOld : localImage g t E = ({i, j} : Finset (Fin 3)).map l := by
      rw [show E = {(A i).val, (A j).val} from rfl, localImage_eq_pair]
      rw [Finset.map_insert, Finset.map_singleton]
      rfl
    have hNew : localImage g s E = ({f i, f j} : Finset (Fin 3)).map l := by
      rw [show E = {(B i).val, (B j).val} from rfl, localImage_eq_pair]
      rw [Finset.map_insert, Finset.map_singleton, hf, hf]
    have hE : C.card = 2 ↔ ({i, j} : Finset (Fin 3)) = {f i, f j} := by
      have h := (not_congr (marked_edge_changes_iff_unrecovered g hFS hB E heF hAdj hTSub hSSub)).symm
      simpa only [not_not, hOld, hNew, Finset.map_inj] using h
    by_cases h2 : C.card = 2
    · simp [actualDirection, facePermDirection, show A i ≠ A j from fun h => hn (hAI h),
        show (edgeCarrier g {(A i).val, (A j).val}).card = 2 from h2, hE.mp h2]
    have hNot : ¬ ({i, j} : Finset (Fin 3)) = {f i, f j} := fun e => h2 (hE.mpr e)
    have hCard := marked_edge_carrier_le_two g hFS E heF
    have hPos := Finset.card_pos.mpr (hNZ E heF)
    change C.card ≤ 2 at hCard
    change 0 < C.card at hPos
    have hOne : C.card = 1 := by omega
    have hRCard : ((localImage g t E) ∩ (localImage g s E)).card ≤ 1 := by
      have h1 := localImage_card g t hTSub
      have h2 := localImage_card g s hSSub
      rw [hec] at h1 h2
      by_contra! h
      have eq : localImage g t E ∩ localImage g s E = localImage g t E :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h1]; omega)
      have hl : localImage g t E ⊆ localImage g s E := by rw [← eq]; exact Finset.inter_subset_right
      have heq := Finset.eq_of_subset_of_card_le hl (by rw [h1, h2])
      rw [hOld, hNew, Finset.map_inj] at heq
      exact hNot heq
    have hInt : C = localImage g t E ∩ localImage g s E := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter (edgeCarrier_subset_localImage g E hec t hTSub)
        (edgeCarrier_subset_localImage g E hec s hSSub)) (by rw [hOne]; exact hRCard)
    have hlmem : l j ∈ C ↔ j ∈ ({f i, f j} : Finset (Fin 3)) := by
      rw [hInt, hOld, hNew, Finset.mem_inter]
      have hm : l j ∈ ({i, j} : Finset (Fin 3)).map l := Finset.mem_map.mpr ⟨j, by simp, rfl⟩
      simp
    have hm' : ((canonicalCorner g t (A j)).val ∈ edgeCarrier g {(A i).val, (A j).val}) ↔
        j ∈ ({f i, f j} : Finset (Fin 3)) := hlmem
    by_cases hm : j ∈ ({f i, f j} : Finset (Fin 3))
    · simp [actualDirection, facePermDirection, show A i ≠ A j from fun h => hn (hAI h),
        show (edgeCarrier g {(A i).val, (A j).val}).card ≠ 2 from h2, hNot, hm, hm'.mpr hm]
    · have hf' : (canonicalCorner g t (A j)).val ∉ edgeCarrier g {(A i).val, (A j).val} :=
        fun h => hm (hm'.mp h)
      simp [actualDirection, facePermDirection, show A i ≠ A j from fun h => hn (hAI h),
        show (edgeCarrier g {(A i).val, (A j).val}).card ≠ 2 from h2, hNot, hm, hf']
  have h := face_permutation_direction_shape f hFI
  simp only [FaceDirectionShape, ← align 0 1 (by decide), ← align 1 2 (by decide), ← align 2 0 (by decide),
    ← align 1 0 (by decide), ← align 2 1 (by decide), ← align 0 2 (by decide)] at h
  simpa [FaceDirectionShape, A] using h

#print axioms actual_direction_flip
#print axioms actual_face_direction_shape

end TruthMines.ShortLinkReconstruction
