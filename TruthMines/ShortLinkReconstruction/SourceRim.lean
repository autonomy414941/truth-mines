module

public import TruthMines.ShortLinkReconstruction.MarkedCycles
public import TruthMines.ShortLinkReconstruction.BandTransport

/-!
# Six distinct rim vertices surrounding a genuine source edge
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

theorem source_six_edge_rim {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U)
    (he : e ∈ faces S.facets 2) (hn : (incident S.facets e).card = 6) :
    ∃ (Q : Fin 6 ↪ ↑S.facets) (L : Fin 6 ↪ U),
      (∀ i, (Q i).val = e ∪ {L (i - 1), L i}) ∧
      (∀ i, L i ∉ e) ∧
      (∀ i j, (facetGraph S.facets).Adj (Q i) (Q j) ↔ j = i - 1 ∨ j = i + 1) ∧
      ∀ t : ↑S.facets, t ∈ Set.range Q ↔ e ⊆ t.val := by
  classical
  obtain ⟨T, hT, hScope⟩ := marked_edge_cycle g e he 6 (by decide) hn
  let Q := T.trans g.symm.toEquiv.toEmbedding
  have hQ i : Q i = g.symm (T i) := rfl
  have hAQ (i j : Fin 6) : (facetGraph S.facets).Adj (Q i) (Q j) ↔ j = i - 1 ∨ j = i + 1 := by
    rw [hQ, hQ, g.symm.map_rel_iff, hT, cycle_succ_six, cycle_pred_six]
  have hEq (t : ↑S.facets) : t ∈ Set.range Q ↔ e ⊆ t.val := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (hScope _).mp ⟨i, rfl⟩
    · intro ht
      obtain ⟨i, hi⟩ := (hScope (g t)).mpr (by simpa only [g.symm_apply_apply] using ht)
      exact ⟨i, (congrArg g.symm hi).trans (g.symm_apply_apply t)⟩
  have heQ (i : Fin 6) : e ⊆ (Q i).val := (hEq _).mp ⟨i, rfl⟩
  have heC : e.card = 2 := by
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp ht).2
  let R (i : Fin 6) := (Q i).val \ e
  have hRC (i : Fin 6) : (R i).card = 2 := by
    rw [show R i = (Q i).val \ e from rfl, Finset.card_sdiff_of_subset (heQ i), S.tetCard _ (Q i).property, heC]
  have rEq (i j : Fin 6) : R i ∩ R j = ((Q i).val ∩ (Q j).val) \ e := by
    ext x
    simp only [R, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hRIC (i j : Fin 6) : (R i ∩ R j).card = ((Q i).val ∩ (Q j).val).card - 2 := by
    rw [rEq, Finset.card_sdiff_of_subset (Finset.subset_inter (heQ i) (heQ j)), heC]
  have hAdj (i : Fin 6) : (R i ∩ R (i + 1)).card = 1 := by
    rw [hRIC, show ((Q i).val ∩ (Q (i + 1)).val).card = 3 from ((hAQ i _).mpr (Or.inr rfl)).2]
  have hFar (i j : Fin 6) (h₁ : i ≠ j) (h₂ : j ≠ i + 1) (h₃ : j ≠ i - 1) : Disjoint (R i) (R j) := by
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    have hf := nonadjacent_facets_inter_card_le_two S (fun h => h₁ (Q.injective h))
      (fun h => ((hAQ i j).mp h).elim h₃ h₂)
    rw [hRIC, Nat.sub_eq_zero_of_le hf]
  obtain ⟨L, hL⟩ := hexagon_pair_normal_form R hRC hAdj hFar
  refine ⟨Q, L, ?_, ?_, hAQ, hEq⟩
  · intro i
    rw [← hL]
    ext x
    simp only [R, Finset.mem_union, Finset.mem_sdiff]
    have hh := fun hx : x ∈ e => heQ i hx
    tauto
  · intro i hi
    have hx : L i ∈ R i := by simp [hL]
    exact (Finset.mem_sdiff.mp hx).2 hi

theorem hex_reflect_involutive : ∀ j i : Fin 6, j - (j - i) = i := by decide

def hexReflect (j : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun i := j - i
  invFun i := j - i
  left_inv := hex_reflect_involutive j
  right_inv := hex_reflect_involutive j

private theorem hex_reflect_offsets : ∀ j i : Fin 6,
    (j - 1) - (i - 1) = j - i ∧ (j - 1) - i = (j - i) - 1 ∧ j - (i + 1) = (j - i) - 1 := by decide

private theorem hex_reflect_ends : ∀ j : Fin 6, j - 0 = j := by decide
private theorem hex_shift_ends : ∀ j : Fin 6, 0 + j = j ∧ 1 + j = j + 1 := by decide

/-- Reindex the source rim so that any chosen ordered adjacent pair starts it. -/
theorem source_six_rim_start {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (e : Finset U)
    (he : e ∈ faces S.facets 2) (hn : (incident S.facets e).card = 6)
    {t s : ↑S.facets} (hT : e ⊆ t.val) (hS : e ⊆ s.val) (hAdj : (facetGraph S.facets).Adj t s) :
    ∃ (Q : Fin 6 ↪ ↑S.facets) (L : Fin 6 ↪ U),
      Q 0 = t ∧ Q 1 = s ∧
      (∀ i, (Q i).val = e ∪ {L (i - 1), L i}) ∧
      (∀ i, L i ∉ e) ∧ (∀ i, (facetGraph S.facets).Adj (Q i) (Q (i + 1))) ∧
      ∀ z : ↑S.facets, z ∈ Set.range Q ↔ e ⊆ z.val := by
  obtain ⟨Q, L, hR, hN, hA, hScope⟩ := source_six_edge_rim g e he hn
  obtain ⟨j, hj⟩ := (hScope t).mpr hT
  obtain ⟨k, hk⟩ := (hScope s).mpr hS
  have hAQ : (facetGraph S.facets).Adj (Q j) (Q k) := by rwa [hj, hk]
  rcases (hA j k).mp hAQ with h | h
  · let D := hexReflect j
    let E := hexReflect (j - 1)
    let Q' := D.toEmbedding.trans Q
    let L' := E.toEmbedding.trans L
    refine ⟨Q', L', ?_, ?_, ?_, fun i => hN ((j - 1) - i), ?_, ?_⟩
    · change Q (j - 0) = t
      rw [hex_reflect_ends, hj]
    · change Q (j - 1) = s
      rw [← h, hk]
    · intro i
      change (Q (j - i)).val = e ∪ {L ((j - 1) - (i - 1)), L ((j - 1) - i)}
      rw [hR, (hex_reflect_offsets j i).1, (hex_reflect_offsets j i).2.1, Finset.pair_comm]
    · intro i
      change (facetGraph S.facets).Adj (Q (j - i)) (Q (j - (i + 1)))
      exact (hA _ _).mpr (Or.inl (hex_reflect_offsets j i).2.2)
    · intro z
      rw [← hScope]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨D i, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨o, ho⟩ := D.surjective i
        exact ⟨o, congrArg Q ho⟩
  · let D := hexShift j
    let Q' := D.toEmbedding.trans Q
    let L' := D.toEmbedding.trans L
    refine ⟨Q', L', ?_, ?_, ?_, fun i => hN (i + j), ?_, ?_⟩
    · change Q (0 + j) = t
      rw [(hex_shift_ends j).1, hj]
    · change Q (1 + j) = s
      rw [(hex_shift_ends j).2, ← h, hk]
    · intro i
      change (Q (i + j)).val = e ∪ {L ((i - 1) + j), L (i + j)}
      rw [hR, hex_shift_prev]
    · intro i
      change (facetGraph S.facets).Adj (Q (i + j)) (Q ((i + 1) + j))
      exact (hA _ _).mpr (Or.inr (hex_shift_next i j))
    · intro z
      rw [← hScope]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨D i, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨o, ho⟩ := D.surjective i
        exact ⟨o, congrArg Q ho⟩

#print axioms source_six_rim_start

#print axioms source_six_edge_rim

end TruthMines.ShortLinkReconstruction
