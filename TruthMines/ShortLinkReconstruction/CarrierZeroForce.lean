module

public import TruthMines.ShortLinkReconstruction.RollingCutGeometry

/-!
# Opposite-edge propagation from a carrier-zero marked link
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- A circuit visiting the rolling strip at exactly one node crosses one
of the tetrahedral boundaries exactly once. -/
theorem rolling_single_visit_odd {I : Type*} [Fintype I]
    (K : ClosedTriangulation V) (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (s : I ≃ I) (Q : I → ↑K.facets) (hInj : Function.Injective Q)
    (hStep : ∀ i, (facetGraph K.facets).Adj (Q i) (Q (s i)))
    (p : I) (hMeet : ∀ j, Q j ∈ Set.range T ↔ j = p) (hNe : s.symm p ≠ s p) :
    ∃ k : Fin 3, (∑ j : I, if (Q j).val ∩ (Q (s j)).val ⊆ (rollingBoundary k).map L
      then (1 : ZMod 2) else 0) = 1 := by
  classical
  obtain ⟨i, hi⟩ := (hMeet p).mpr rfl
  have hf : s p ≠ p := by
    intro h
    have hh : s.symm p = p := (congrArg s.symm h).symm.trans (s.symm_apply_apply p)
    exact hNe (hh.trans h.symm)
  have hb : s.symm p ≠ p := by
    intro h
    apply hf
    exact (congrArg s h).symm.trans (s.apply_symm_apply p)
  have hOut₁ : Q (s p) ∉ Set.range T := fun h => hf ((hMeet _).mp h)
  have hOut₂ : Q (s.symm p) ∉ Set.range T := fun h => hb ((hMeet _).mp h)
  have ha₁ := hStep p
  have ha₂ := hStep (s.symm p)
  rw [s.apply_symm_apply] at ha₂
  obtain ⟨k, pYes, pNo⟩ := rolling_two_crossings_distinct K T L hM hT i hOut₁ hOut₂
    (hi ▸ ha₁) (hi ▸ ha₂.symm) (fun e => hNe (hInj e).symm)
  refine ⟨k, ?_⟩
  let M := (rollingBoundary k).map L
  have hpYes : (Q p).val ∩ (Q (s p)).val ⊆ M := hi ▸ pYes
  have hpNo : ¬ (Q (s.symm p)).val ∩ (Q p).val ⊆ M := by
    rw [Finset.inter_comm, ← hi]
    exact pNo
  calc
    _ = if (Q p).val ∩ (Q (s p)).val ⊆ M then (1 : ZMod 2) else 0 := by
      apply Finset.sum_eq_single p
      · intro j _ hj
        by_cases h : (Q j).val ∩ (Q (s j)).val ⊆ M
        · rcases rolling_crossing_has_one_inside K T L hM hT (hStep j) k h with hJ | hS
          · exact (hj ((hMeet j).mp hJ.1)).elim
          · have hEq : j = s.symm p := by rw [← (hMeet (s j)).mp hS.1, s.symm_apply_apply]
            rw [hEq, s.apply_symm_apply] at h
            exact (hpNo h).elim
        · change (if (Q j).val ∩ (Q (s j)).val ⊆ M then (1 : ZMod 2) else 0) = 0
          simp [h]
      · simp
    _ = 1 := by simp [hpYes]

/-- The edge opposite a zero-carrier edge in any incident tetrahedron
also has zero carrier. The opposite edge's link meets the rolling strip
in exactly that tetrahedron. -/
theorem marked_zero_opposite_edge [Fintype V]
    {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (e : Finset U) (he : e ∈ faces S.facets 2) (heZero : edgeCarrier g e = ∅)
    (t : ↑S.facets) (ht : e ⊆ t.val) :
    edgeCarrier g (t.val \ e) = ∅ := by
  classical
  have hec : e.card = 2 := by
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp hu).2
  have heSix : (incident S.facets e).card = 6 := by
    rcases hFS e he with h4 | h6
    · have h := marked_four_edge_carrier g e he h4
      simp [heZero] at h
    · exact h6
  obtain ⟨T, L, hM, hT, hScope⟩ := marked_zero_edge_rolling g e he heSix heZero
  let f := t.val \ e
  have hfC : f.card = 2 := by
    rw [show f = t.val \ e from rfl, Finset.card_sdiff_of_subset ht, S.tetCard _ t.property, hec]
  have hfT : f ⊆ t.val := Finset.sdiff_subset
  have hf : f ∈ faces S.facets 2 :=
    Finset.mem_biUnion.mpr ⟨t.val, t.property, Finset.mem_powersetCard.mpr ⟨hfT, hfC⟩⟩
  let n := (incident S.facets f).card
  have hn : 3 ≤ n := by rcases hFS f hf with h | h <;> change (incident S.facets f).card ≥ 3 <;> omega
  obtain ⟨Q, hQ, hQScope⟩ := marked_edge_cycle g f hf n hn rfl
  obtain ⟨p, hp⟩ := (hQScope (g t)).mpr (by simpa using hfT)
  have hMeet (j : Fin n) : Q j ∈ Set.range T ↔ j = p := by
    constructor
    · intro h
      have hE := (hScope _).mp h
      have hF := (hQScope _).mp ⟨j, rfl⟩
      have hSub : t.val ⊆ (g.symm (Q j)).val := by
        intro x hx
        by_cases hxe : x ∈ e
        · exact hE hxe
        · exact hF (Finset.mem_sdiff.mpr ⟨hx, hxe⟩)
      have hEq : t = g.symm (Q j) := Subtype.ext (Finset.eq_of_subset_of_card_le hSub (by
        rw [S.tetCard _ t.property, S.tetCard _ (g.symm (Q j)).property]))
      apply Q.injective
      rw [hp, hEq, g.apply_symm_apply]
    · intro h
      rw [h, hp, hScope, g.symm_apply_apply]
      exact ht
  let s := cycleEquiv n
  have hStep (i : Fin n) : (facetGraph K.facets).Adj (Q i) (Q (s i)) :=
    (hQ i (s i)).mpr (Or.inr rfl)
  obtain ⟨k, hOdd⟩ := rolling_single_visit_odd K T L hM hT s Q Q.injective hStep p hMeet
    (cycle_neighbours_distinct hn p)
  change edgeCarrier g f = ∅
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hCar : ∀ i, v ∈ (Q i).val := (edgeCarrier_iff_marked_cycle g f Q hQScope v).mp hv
  have hEven := carried_cycle_tetra_boundary_even K ((rollingBoundary k).map L)
    (by rw [Finset.card_map, rolling_boundary_card]) (rolling_boundary_actual_faces K T L hM k)
    s Q hStep v hCar
  exact (by decide : (1 : ZMod 2) ≠ 0) (hOdd.symm.trans hEven)

#print axioms rolling_single_visit_odd
#print axioms marked_zero_opposite_edge

end TruthMines.ShortLinkReconstruction
