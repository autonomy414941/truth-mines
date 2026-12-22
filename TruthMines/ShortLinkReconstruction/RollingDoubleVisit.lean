module

public import TruthMines.ShortLinkReconstruction.RollingCutGeometry

/-!
# A two-node interval of a carried circuit respects a rolling boundary
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype V]

theorem rolling_carried_double_visit_matching {I : Type*} [Fintype I]
    (K : ClosedTriangulation V) (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (s : I ≃ I) (Q : I → ↑K.facets) (hStep : ∀ j, (facetGraph K.facets).Adj (Q j) (Q (s j)))
    (p : I) (i : Fin 6) (hp : Q p = T i) (hq : Q (s p) = T (i + 1))
    (hMeet : ∀ j, Q j ∈ Set.range T ↔ j = p ∨ j = s p) (hNe : s.symm p ≠ s p)
    (v : V) (hCar : ∀ j, v ∈ (Q j).val) :
    ∃ (k : Fin 3),
      (T i).val ∩ (Q (s.symm p)).val ⊆ (rollingBoundary k).map L ∧
      (T (i + 1)).val ∩ (Q (s (s p))).val ⊆ (rollingBoundary k).map L := by
  classical
  have hMove : s p ≠ p := fun e => (hStep p).ne (congrArg Q e.symm)
  have hPrev : s.symm p ≠ p := fun e => hMove ((congrArg s e).symm.trans (s.apply_symm_apply p))
  have hNext : s (s p) ≠ p := fun e => hNe ((s.symm_apply_apply (s p)).symm.trans (congrArg s.symm e) |>.symm)
  have hNext' : s (s p) ≠ s p := fun e => hMove (s.injective e)
  have hOut₀ : Q (s.symm p) ∉ Set.range T := fun h => ((hMeet _).mp h).elim hPrev hNe
  have hOut₁ : Q (s (s p)) ∉ Set.range T := fun h => ((hMeet _).mp h).elim hNext hNext'
  have hA₀ := hStep (s.symm p)
  rw [s.apply_symm_apply, hp] at hA₀
  obtain ⟨b, hb⟩ := rolling_outside_ridge_is_port K T L hM hT i (Q (s.symm p)) hOut₀ hA₀.symm
  obtain ⟨k, hk⟩ := rolling_port_has_boundary i b
  let M := (rollingBoundary k).map L
  have hFirst : (T i).val ∩ (Q (s.symm p)).val ⊆ M := by
    change (T i).val ∩ (Q (s.symm p)).val ⊆ (rollingBoundary k).map L
    rw [hb, finset_map_subset_relabel]
    exact hk
  refine ⟨k, hFirst, ?_⟩
  by_contra hNo
  have hEven := carried_cycle_tetra_boundary_even K M
    (by simp [M, rolling_boundary_card]) (rolling_boundary_actual_faces K T L hM k) s Q hStep v hCar
  have hOne : (∑ j : I, if (Q j).val ∩ (Q (s j)).val ⊆ M then (1 : ZMod 2) else 0) = 1 := by
    calc
      _ = if (Q (s.symm p)).val ∩ (Q (s (s.symm p))).val ⊆ M then (1 : ZMod 2) else 0 := by
        apply Finset.sum_eq_single (s.symm p)
        · intro j _ hj
          by_cases h : (Q j).val ∩ (Q (s j)).val ⊆ M
          · exfalso
            rcases rolling_crossing_has_one_inside K T L hM hT (hStep j) k h with hJ | hS
            · rcases (hMeet j).mp hJ.1 with rfl | hJP
              · exact hJ.2 ((hMeet (s j)).mpr (Or.inr rfl))
              · rw [hJP, hq] at h
                exact hNo h
            · rcases (hMeet (s j)).mp hS.1 with hEq | hEq
              · exact hj (s.injective (hEq.trans (s.apply_symm_apply p).symm))
              · exact hS.2 ((hMeet j).mpr (Or.inl (s.injective hEq)))
          · simp [h]
        · simp
      _ = 1 := by
        rw [s.apply_symm_apply, hp, Finset.inter_comm]
        simp [hFirst]
  exact (by decide : (1 : ZMod 2) ≠ 0) (hOne.symm.trans hEven)

/-- For a carried radial edge at an interface, its two outgoing ridges
belong to the same cut sphere. The endpoints of both outgoing adjacencies
are tracked as actual marked facets. -/
theorem rolling_radial_cut_match {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    {e : Finset U} (he : e.card = 2)
    (T : Fin 6 → ↑K.facets) (L : Fin 6 ↪ V)
    (hM : ∀ i, (T i).val = (rollingFacet i).map L)
    (hT : ∀ i j, (facetGraph K.facets).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1)
    (hScope : ∀ t : ↑K.facets, t ∈ Set.range T ↔ e ⊆ (g.symm t).val)
    (i : Fin 6) (x y : U)
    (hx : x ∈ (g.symm (T i)).val ∩ (g.symm (T (i + 1))).val) (hxe : x ∉ e) (hye : y ∈ e)
    (hC : (edgeCarrier g {x, y}).Nonempty) :
    ∃ (a b : ↑K.facets) (k : Fin 3),
      (facetGraph K.facets).Adj (T i) a ∧ (facetGraph K.facets).Adj (T (i + 1)) b ∧
      a ∉ Set.range T ∧ b ∉ Set.range T ∧
      ({x, y} : Finset U) ⊆ (g.symm a).val ∧ ({x, y} : Finset U) ⊆ (g.symm b).val ∧
      (T i).val ∩ a.val ⊆ (rollingBoundary k).map L ∧
      (T (i + 1)).val ∩ b.val ⊆ (rollingBoundary k).map L := by
  classical
  let A := g.symm (T i)
  let B := g.symm (T (i + 1))
  let r := A.val ∩ B.val
  have hab : (facetGraph S.facets).Adj A B := g.symm.map_rel_iff.mpr
    ((hT i (i + 1)).mpr (Or.inr rfl))
  have heA : e ⊆ A.val := (hScope (T i)).mp ⟨i, rfl⟩
  have heB : e ⊆ B.val := (hScope (T (i + 1))).mp ⟨i + 1, rfl⟩
  have rEq : r = insert x e := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact Finset.mem_inter.mpr ⟨heA hz, heB hz⟩
    · rw [show r.card = 3 from hab.2, Finset.card_insert_of_notMem hxe, he]
  let f : Finset U := {x, y}
  have hxy : x ≠ y := fun e => hxe (e.symm ▸ hye)
  have fR : f ⊆ r := by
    intro z hz
    rw [rEq]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hye]
  have fA : f ⊆ A.val := fR.trans Finset.inter_subset_left
  have fB : f ⊆ B.val := fR.trans Finset.inter_subset_right
  have hf : f ∈ faces S.facets 2 :=
    Finset.mem_biUnion.mpr ⟨A.val, A.property, Finset.mem_powersetCard.mpr ⟨fA, by simp [f, hxy]⟩⟩
  let n := (incident S.facets f).card
  have hn : 3 ≤ n := by rcases hFS f hf with h | h <;> change (incident S.facets f).card ≥ 3 <;> omega
  obtain ⟨Q, hQ, hQScope⟩ := marked_edge_cycle g f hf n hn rfl
  obtain ⟨p, hp⟩ := (hQScope (T i)).mpr fA
  obtain ⟨q, hq⟩ := (hQScope (T (i + 1))).mpr fB
  obtain ⟨s, hs, hStep, hNe⟩ : ∃ s : Fin n ≃ Fin n, s p = q ∧
      (∀ j, (facetGraph K.facets).Adj (Q j) (Q (s j))) ∧ (∀ j, s.symm j ≠ s j) := by
    have hh : (facetGraph K.facets).Adj (Q p) (Q q) := by
      rw [hp, hq]
      exact (hT i (i + 1)).mpr (Or.inr rfl)
    rcases (hQ p q).mp hh with h | h
    · exact ⟨(cycleEquiv n).symm, h.symm, fun j => (hQ j _).mpr (Or.inl rfl),
        fun j => (cycle_neighbours_distinct hn j).symm⟩
    · exact ⟨cycleEquiv n, h.symm, fun j => (hQ j _).mpr (Or.inr rfl),
        cycle_neighbours_distinct hn⟩
  have hq' : Q (s p) = T (i + 1) := by rw [hs, hq]
  have hMeet (j : Fin n) : Q j ∈ Set.range T ↔ j = p ∨ j = s p := by
    constructor
    · intro hj
      let t := g.symm (Q j)
      have eT : e ⊆ t.val := (hScope (Q j)).mp hj
      have fT : f ⊆ t.val := (hQScope (Q j)).mp ⟨j, rfl⟩
      have rT : r ⊆ t.val := by
        rw [rEq]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact fT (by simp [f])
        · exact eT hz
      rcases facet_dual_incident_ridge S hab t rT with hA | hB
      · left
        apply Q.injective
        rw [hp]
        exact (g.apply_symm_apply (Q j)).symm.trans
          ((congrArg g hA).trans (g.apply_symm_apply (T i)))
      · right
        apply Q.injective
        rw [hq']
        exact (g.apply_symm_apply (Q j)).symm.trans
          ((congrArg g hB).trans (g.apply_symm_apply (T (i + 1))))
    · rintro (rfl | h)
      · exact ⟨i, hp.symm⟩
      · exact ⟨i + 1, ((congrArg Q h).trans hq').symm⟩
  obtain ⟨v, hv⟩ := hC
  have hCar : ∀ j, v ∈ (Q j).val :=
    (edgeCarrier_iff_marked_cycle g f Q hQScope v).mp hv
  obtain ⟨k, hka, hkb⟩ := rolling_carried_double_visit_matching K T L hM hT s Q hStep p i hp hq'
    hMeet (hNe p) v hCar
  have hPa := hStep (s.symm p)
  rw [s.apply_symm_apply, hp] at hPa
  have hPb := hStep (s p)
  rw [hq'] at hPb
  have hMove : s p ≠ p := fun e => (hStep p).ne (congrArg Q e.symm)
  have hPrev : s.symm p ≠ p := by
    intro h
    exact hMove ((congrArg s h).symm.trans (s.apply_symm_apply p))
  have hNext : s (s p) ≠ p := fun e => hNe p
    ((s.symm_apply_apply (s p)).symm.trans (congrArg s.symm e) |>.symm)
  have hNext' : s (s p) ≠ s p := fun e => hMove (s.injective e)
  exact ⟨Q (s.symm p), Q (s (s p)), k, hPa.symm, hPb,
    (fun h => ((hMeet _).mp h).elim hPrev (hNe p)),
    (fun h => ((hMeet _).mp h).elim hNext hNext'),
    (hQScope _).mp ⟨_, rfl⟩, (hQScope _).mp ⟨_, rfl⟩, hka, hkb⟩

#print axioms rolling_carried_double_visit_matching
#print axioms rolling_radial_cut_match

end TruthMines.ShortLinkReconstruction
