import TruthMines.TutteFiveFlowConjecture.SnarkSimplicity

/-!
# Exact Girth `5` of `flowSnark b` (`b : ℕ`)

Proves `flowSnark_hasGirthAtLeast_five` (ruling out closed distinct-edge trails of lengths
`1, 2, 3, 4`) and `flowSnark_not_hasGirthAtLeast_six` (exhibiting an explicit `5`-cycle).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Girth At Least `5` of `flowSnark b` (`b : ℕ`)**:
no member `flowSnark b` contains a self-loop, parallel edge pair, `3`-cycle, or `4`-cycle. -/
theorem flowSnark_hasGirthAtLeast_five (b : ℕ) :
    HasGirthAtLeast (flowSnark b) 5 := by
  intro m hm1 hm5 htrail
  rcases htrail with ⟨hm_nz, v, cEdge, he_inj, hcycle⟩
  have : NeZero m := hm_nz
  have hsymm_step : ∀ (e : SnarkE b) (x y : SnarkV b),
      (((flowSnark b).src e = x ∧ (flowSnark b).dst e = y) ∨
       ((flowSnark b).src e = y ∧ (flowSnark b).dst e = x)) ↔
      (((flowSnark b).src e = y ∧ (flowSnark b).dst e = x) ∨
       ((flowSnark b).src e = x ∧ (flowSnark b).dst e = y)) := fun _ _ _ => by tauto
  have hz3_prev_ne : ∀ x : ZMod 3, x - 1 ≠ x := by decide
  have hz4_prev_ne : ∀ x : ZMod 4, x - 1 ≠ x := by decide
  have hz3_next_ne : ∀ x : ZMod 3, x + 1 ≠ x := by decide
  have hz4_next_ne : ∀ x : ZMod 4, x + 1 ≠ x := by decide
  have hz3_p2 : ∀ x : ZMod 3, x + 2 = x - 1 := by decide
  have hz4_p21 : ∀ x : ZMod 4, (x + 2) + 1 = x - 1 := by decide
  have hz4_m2_ne_m1 : ∀ x : ZMod 4, x - 2 ≠ x - 1 := by decide
  have hz4_m2_eq_p2 : ∀ x : ZMod 4, x - 2 = x + 2 := by decide
  have hz4_p2_ne_p1 : ∀ x : ZMod 4, x + 2 ≠ x + 1 := by decide
  have hno_spoke_wire :
      m = 3 ∨ m = 4 → ∀ j₀ : ZMod m,
        (∀ c, cEdge j₀ ≠ .spoke c) ∧ (∀ c j t, cEdge j₀ ≠ .wire c j t) := by
    intro hm34 j₀
    have hj_prev_ne : j₀ - 1 ≠ j₀ := by
      rcases hm34 with rfl | rfl
      · exact hz3_prev_ne j₀
      · exact hz4_prev_ne j₀
    have hj_next_ne : j₀ + 1 ≠ j₀ := by
      rcases hm34 with rfl | rfl
      · exact hz3_next_ne j₀
      · exact hz4_next_ne j₀
    have hsep_contra :
        ∀ {tagL tagR : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin b)},
          tagL ≠ tagR →
          (isInternalLocal b (v (j₀ - 1)) ∧ gadgetTag b (v (j₀ - 1)) = tagL) →
          (isInternalLocal b (v (j₀ + 2)) ∧ gadgetTag b (v (j₀ + 2)) = tagR) →
          False := by
      intro tagL tagR htag_ne ⟨hintL, htagL⟩ ⟨_, htagR⟩
      rcases hm34 with rfl | rfl
      · rw [hz3_p2 j₀, htagL] at htagR
        exact htag_ne htagR
      · have hstep2 := hcycle (j₀ + 2)
        rw [hz4_p21 j₀] at hstep2
        have hsame := same_gadgetTag_of_edge_isInternalLocal b (cEdge (j₀ + 2))
          ((hsymm_step _ _ _).mp hstep2) hintL
        rw [htagL, htagR] at hsame
        exact htag_ne hsame
    constructor
    · intro c hsp
      have hstep0 := hcycle j₀
      rw [hsp] at hstep0
      dsimp [flowSnark] at hstep0
      have hhub_edge : ∀ (e : SnarkE b) (u : SnarkV b),
          e ≠ .spoke c →
          (((flowSnark b).src e = .hub ∧ (flowSnark b).dst e = u) ∨
           ((flowSnark b).src e = u ∧ (flowSnark b).dst e = .hub)) →
          ∃ c' : Fin 3, c' ≠ c ∧ e = .spoke c' ∧ u = .corner c' 8 := by
        intro e u hne hst
        cases e with
        | spoke c' =>
          have hne_c : c' ≠ c := fun h => hne (congrArg SnarkE.spoke h)
          rcases hst with ⟨_, rfl⟩ | ⟨_, hd⟩
          · exact ⟨c', hne_c, rfl, rfl⟩
          · simp [flowSnark] at hd
        | cInt _ _ =>
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | bInt _ _ _ =>
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | wire _ _ _ =>
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · dsimp [flowSnark, wireSrc] at hs; split_ifs at hs
          · dsimp [flowSnark, wireDst] at hd; split_ifs at hd
      have hprev_step : ((flowSnark b).src (cEdge (j₀ - 1)) = v j₀ ∧
          (flowSnark b).dst (cEdge (j₀ - 1)) = v (j₀ - 1)) ∨
          ((flowSnark b).src (cEdge (j₀ - 1)) = v (j₀ - 1) ∧
          (flowSnark b).dst (cEdge (j₀ - 1)) = v j₀) := by
        have h := hcycle (j₀ - 1)
        have h1 : j₀ - 1 + 1 = j₀ := by ring
        rw [h1] at h
        exact (hsymm_step _ _ _).mp h
      have hnext_step : ((flowSnark b).src (cEdge (j₀ + 1)) = v (j₀ + 1) ∧
          (flowSnark b).dst (cEdge (j₀ + 1)) = v (j₀ + 2)) ∨
          ((flowSnark b).src (cEdge (j₀ + 1)) = v (j₀ + 2) ∧
          (flowSnark b).dst (cEdge (j₀ + 1)) = v (j₀ + 1)) := by
        have h := hcycle (j₀ + 1)
        have h1 : j₀ + 1 + 1 = j₀ + 2 := by ring
        rwa [h1] at h
      have hne_prev : cEdge (j₀ - 1) ≠ .spoke c :=
        fun h => hj_prev_ne (he_inj (h.trans hsp.symm))
      have hne_next : cEdge (j₀ + 1) ≠ .spoke c :=
        fun h => hj_next_ne (he_inj (h.trans hsp.symm))
      rcases hstep0 with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
      · rcases hhub_edge (cEdge (j₀ - 1)) (v (j₀ - 1)) hne_prev (hv0.symm ▸ hprev_step) with
          ⟨c', hc'_ne, hsp', hv_prev⟩
        have hR := internal_neighbor_of_corner8 b c (cEdge (j₀ + 1)) hne_next (hv1.symm ▸ hnext_step)
        rcases hm34 with rfl | rfl
        · rw [hz3_p2 j₀, hv_prev] at hR
          simp [isInternalLocal] at hR
        · have hstep_p2 : ((flowSnark b).src (cEdge (j₀ - 2)) = v (j₀ - 1) ∧
              (flowSnark b).dst (cEdge (j₀ - 2)) = v (j₀ - 2)) ∨
              ((flowSnark b).src (cEdge (j₀ - 2)) = v (j₀ - 2) ∧
              (flowSnark b).dst (cEdge (j₀ - 2)) = v (j₀ - 1)) := by
            have h := hcycle (j₀ - 2)
            have h1 : j₀ - 2 + 1 = j₀ - 1 := by ring
            rw [h1] at h
            exact (hsymm_step _ _ _).mp h
          have hne_sp' : cEdge (j₀ - 2) ≠ .spoke c' :=
            fun h => hz4_m2_ne_m1 j₀ (he_inj (h.trans hsp'.symm))
          have hL := internal_neighbor_of_corner8 b c' (cEdge (j₀ - 2)) hne_sp' (hv_prev ▸ hstep_p2)
          rw [hz4_m2_eq_p2 j₀, hR.2] at hL
          simp at hL
          exact hc'_ne hL.2.symm
      · rcases hhub_edge (cEdge (j₀ + 1)) (v (j₀ + 2)) hne_next (hv0.symm ▸ hnext_step) with
          ⟨c', hc'_ne, hsp', hv_next⟩
        have hL := internal_neighbor_of_corner8 b c (cEdge (j₀ - 1)) hne_prev (hv1.symm ▸ hprev_step)
        rcases hm34 with rfl | rfl
        · rw [← hz3_p2 j₀, hv_next] at hL
          simp [isInternalLocal] at hL
        · have hstep2 : ((flowSnark b).src (cEdge (j₀ + 2)) = v (j₀ + 2) ∧
              (flowSnark b).dst (cEdge (j₀ + 2)) = v (j₀ - 1)) ∨
              ((flowSnark b).src (cEdge (j₀ + 2)) = v (j₀ - 1) ∧
              (flowSnark b).dst (cEdge (j₀ + 2)) = v (j₀ + 2)) := by
            have h := hcycle (j₀ + 2)
            rwa [hz4_p21 j₀] at h
          have hne_sp' : cEdge (j₀ + 2) ≠ .spoke c' :=
            fun h => hz4_p2_ne_p1 j₀ (he_inj (h.trans hsp'.symm))
          have hR := internal_neighbor_of_corner8 b c' (cEdge (j₀ + 2)) hne_sp' (hv_next ▸ hstep2)
          rw [hL.2] at hR
          simp at hR
          exact hc'_ne hR.2.symm
    · intro c j t hw
      have hstep0 := hcycle j₀
      rw [hw] at hstep0
      dsimp [flowSnark] at hstep0
      have hprev_step : ((flowSnark b).src (cEdge (j₀ - 1)) = v j₀ ∧
          (flowSnark b).dst (cEdge (j₀ - 1)) = v (j₀ - 1)) ∨
          ((flowSnark b).src (cEdge (j₀ - 1)) = v (j₀ - 1) ∧
          (flowSnark b).dst (cEdge (j₀ - 1)) = v j₀) := by
        have h := hcycle (j₀ - 1)
        have h1 : j₀ - 1 + 1 = j₀ := by ring
        rw [h1] at h
        exact (hsymm_step _ _ _).mp h
      have hnext_step : ((flowSnark b).src (cEdge (j₀ + 1)) = v (j₀ + 1) ∧
          (flowSnark b).dst (cEdge (j₀ + 1)) = v (j₀ + 2)) ∨
          ((flowSnark b).src (cEdge (j₀ + 1)) = v (j₀ + 2) ∧
          (flowSnark b).dst (cEdge (j₀ + 1)) = v (j₀ + 1)) := by
        have h := hcycle (j₀ + 1)
        have h1 : j₀ + 1 + 1 = j₀ + 2 := by ring
        rwa [h1] at h
      have hne_prev : cEdge (j₀ - 1) ≠ .wire c j t :=
        fun h => hj_prev_ne (he_inj (h.trans hw.symm))
      have hne_next : cEdge (j₀ + 1) ≠ .wire c j t :=
        fun h => hj_next_ne (he_inj (h.trans hw.symm))
      have htag_ne := gadgetTag_wireSrc_ne_wireDst b c j t
      rcases hstep0 with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
      · exact hsep_contra htag_ne
          (internal_neighbor_of_wireSrc b c j t (cEdge (j₀ - 1)) hne_prev (hv0.symm ▸ hprev_step))
          (internal_neighbor_of_wireDst b c j t (cEdge (j₀ + 1)) hne_next (hv1.symm ▸ hnext_step))
      · exact hsep_contra htag_ne.symm
          (internal_neighbor_of_wireDst b c j t (cEdge (j₀ - 1)) hne_prev (hv1.symm ▸ hprev_step))
          (internal_neighbor_of_wireSrc b c j t (cEdge (j₀ + 1)) hne_next (hv0.symm ▸ hnext_step))
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · have h01 : (0 : ZMod 1) + 1 = 0 := by decide
    rcases hcycle 0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [h01] at hd
      exact flowSnark_loopless b (cEdge 0) (hs.trans hd.symm)
    · rw [h01] at hs
      exact flowSnark_loopless b (cEdge 0) (hs.trans hd.symm)
  · have h0 : ((flowSnark b).src (cEdge 0) = v 0 ∧ (flowSnark b).dst (cEdge 0) = v 1) ∨
        ((flowSnark b).src (cEdge 0) = v 1 ∧ (flowSnark b).dst (cEdge 0) = v 0) := hcycle 0
    have h1 : ((flowSnark b).src (cEdge 1) = v 1 ∧ (flowSnark b).dst (cEdge 1) = v 0) ∨
        ((flowSnark b).src (cEdge 1) = v 0 ∧ (flowSnark b).dst (cEdge 1) = v 1) := by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hcycle 1
    have hpar : ((flowSnark b).src (cEdge 0) = (flowSnark b).src (cEdge 1) ∧
        (flowSnark b).dst (cEdge 0) = (flowSnark b).dst (cEdge 1)) ∨
        ((flowSnark b).src (cEdge 0) = (flowSnark b).dst (cEdge 1) ∧
        (flowSnark b).dst (cEdge 0) = (flowSnark b).src (cEdge 1)) := by
      rcases h0 with ⟨s0, d0⟩ | ⟨s0, d0⟩ <;> rcases h1 with ⟨s1, d1⟩ | ⟨s1, d1⟩
      · exact Or.inr ⟨s0.trans d1.symm, d0.trans s1.symm⟩
      · exact Or.inl ⟨s0.trans s1.symm, d0.trans d1.symm⟩
      · exact Or.inl ⟨s0.trans s1.symm, d0.trans d1.symm⟩
      · exact Or.inr ⟨s0.trans d1.symm, d0.trans s1.symm⟩
    have heq := he_inj (flowSnark_no_parallel_edges b hpar)
    exact (by decide : (0 : ZMod 2) ≠ 1) heq
  · have hnsw := hno_spoke_wire (Or.inl rfl)
    cases h0 : cEdge 0 with
    | spoke c => exact (hnsw 0).1 c h0
    | wire c j t => exact (hnsw 0).2 c j t h0
    | cInt c e₀ =>
      have hex_loc : ∀ j : ZMod 3, ∃ u : Fin 9, v j = .corner c u := by
        have hstep0 := hcycle 0; rw [h0] at hstep0; dsimp [flowSnark] at hstep0
        have hu01 : (∃ u : Fin 9, v 0 = .corner c u) ∧ (∃ u : Fin 9, v 1 = .corner c u) := by
          rcases hstep0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · exact ⟨⟨_, hs.symm⟩, ⟨_, by simpa using hd.symm⟩⟩
          · exact ⟨⟨_, hd.symm⟩, ⟨_, by simpa using hs.symm⟩⟩
        have hstep1 := hcycle 1
        have hu2 : ∃ u : Fin 9, v 2 = .corner c u := by
          rcases hu01.2 with ⟨u₁, hu₁⟩
          cases h1 : cEdge 1 with
          | spoke c' => exact False.elim ((hnsw 1).1 c' h1)
          | wire c' j' t' => exact False.elim ((hnsw 1).2 c' j' t' h1)
          | bInt c' i' _ =>
            rw [h1, hu₁] at hstep1
            rcases hstep1 with ⟨hs, _⟩ | ⟨_, hd⟩
            · simp [flowSnark] at hs
            · simp [flowSnark] at hd
          | cInt c' e₁ =>
            rw [h1, hu₁] at hstep1; dsimp [flowSnark] at hstep1
            rcases hstep1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · simp at hs; exact ⟨cDst e₁, by simpa using (hs.1 ▸ hd).symm⟩
            · simp at hd; exact ⟨cSrc e₁, by simpa using (hd.1 ▸ hs).symm⟩
        intro j; fin_cases j
        · exact hu01.1
        · exact hu01.2
        · exact hu2
      let u : ZMod 3 → Fin 9 := fun j => Classical.choose (hex_loc j)
      have hu_eq : ∀ j : ZMod 3, v j = .corner c (u j) :=
        fun j => Classical.choose_spec (hex_loc j)
      have hadj : ∀ j : ZMod 3, cAdjBool (u j) (u (j + 1)) = true := by
        intro j
        have hst := hcycle j
        rw [hu_eq j, hu_eq (j + 1)] at hst
        cases hj : cEdge j with
        | spoke c' => exact False.elim ((hnsw j).1 c' hj)
        | wire c' j' t' => exact False.elim ((hnsw j).2 c' j' t' hj)
        | bInt _ _ _ =>
          rw [hj] at hst
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | cInt c' e' =>
          rw [hj] at hst; dsimp [flowSnark] at hst
          rcases hst with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp at hs hd
          · exact cAdjBool_of_edge e' _ _ (Or.inl ⟨hs.2, hd.2⟩)
          · exact cAdjBool_of_edge e' _ _ (Or.inr ⟨hs.2, hd.2⟩)
      have hfalse := cNoTriangle_bool (u 0) (u 1) (u 2) (hadj 0) (hadj 1)
      have htrue : cAdjBool (u 2) (u 0) = true := by simpa using hadj 2
      rw [htrue] at hfalse; simp at hfalse
    | bInt c i e₀ =>
      have hex_loc : ∀ j : ZMod 3, ∃ u : Fin 8, v j = .block c i u := by
        have hstep0 := hcycle 0; rw [h0] at hstep0; dsimp [flowSnark] at hstep0
        have hu01 : (∃ u : Fin 8, v 0 = .block c i u) ∧ (∃ u : Fin 8, v 1 = .block c i u) := by
          rcases hstep0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · exact ⟨⟨_, hs.symm⟩, ⟨_, by simpa using hd.symm⟩⟩
          · exact ⟨⟨_, hd.symm⟩, ⟨_, by simpa using hs.symm⟩⟩
        have hstep1 := hcycle 1
        have hu2 : ∃ u : Fin 8, v 2 = .block c i u := by
          rcases hu01.2 with ⟨u₁, hu₁⟩
          cases h1 : cEdge 1 with
          | spoke c' => exact False.elim ((hnsw 1).1 c' h1)
          | wire c' j' t' => exact False.elim ((hnsw 1).2 c' j' t' h1)
          | cInt c' _ =>
            rw [h1, hu₁] at hstep1
            rcases hstep1 with ⟨hs, _⟩ | ⟨_, hd⟩
            · simp [flowSnark] at hs
            · simp [flowSnark] at hd
          | bInt c' i' e₁ =>
            rw [h1, hu₁] at hstep1; dsimp [flowSnark] at hstep1
            rcases hstep1 with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · simp at hs; exact ⟨xDst e₁, by simpa using (hs.1 ▸ hs.2.1 ▸ hd).symm⟩
            · simp at hd; exact ⟨xSrc e₁, by simpa using (hd.1 ▸ hd.2.1 ▸ hs).symm⟩
        intro j; fin_cases j
        · exact hu01.1
        · exact hu01.2
        · exact hu2
      let u : ZMod 3 → Fin 8 := fun j => Classical.choose (hex_loc j)
      have hu_eq : ∀ j : ZMod 3, v j = .block c i (u j) :=
        fun j => Classical.choose_spec (hex_loc j)
      have hadj : ∀ j : ZMod 3, xAdjBool (u j) (u (j + 1)) = true := by
        intro j
        have hst := hcycle j
        rw [hu_eq j, hu_eq (j + 1)] at hst
        cases hj : cEdge j with
        | spoke c' => exact False.elim ((hnsw j).1 c' hj)
        | wire c' j' t' => exact False.elim ((hnsw j).2 c' j' t' hj)
        | cInt _ _ =>
          rw [hj] at hst
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | bInt c' i' e' =>
          rw [hj] at hst; dsimp [flowSnark] at hst
          rcases hst with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp at hs hd
          · exact xAdjBool_of_edge e' _ _ (Or.inl ⟨hs.2.2, hd.2.2⟩)
          · exact xAdjBool_of_edge e' _ _ (Or.inr ⟨hs.2.2, hd.2.2⟩)
      have hfalse := xNoTriangle_bool (u 0) (u 1) (u 2) (hadj 0) (hadj 1)
      have htrue : xAdjBool (u 2) (u 0) = true := by simpa using hadj 2
      rw [htrue] at hfalse; simp at hfalse
  · have hnsw := hno_spoke_wire (Or.inr rfl)
    have hz4_ne1 : ∀ x : ZMod 4, x ≠ x + 1 := by decide
    have hv_opp_ne : ∀ j : ZMod 4, v j ≠ v (j + 2) := by
      intro j hveq
      have h0 := hcycle j
      have h1 := hcycle (j + 1)
      have hadd2 : j + 1 + 1 = j + 2 := by ring
      rw [hadd2, ← hveq] at h1
      have hpar : ((flowSnark b).src (cEdge j) = (flowSnark b).src (cEdge (j + 1)) ∧
          (flowSnark b).dst (cEdge j) = (flowSnark b).dst (cEdge (j + 1))) ∨
          ((flowSnark b).src (cEdge j) = (flowSnark b).dst (cEdge (j + 1)) ∧
          (flowSnark b).dst (cEdge j) = (flowSnark b).src (cEdge (j + 1))) := by
        rcases h0 with ⟨s0, d0⟩ | ⟨s0, d0⟩ <;> rcases h1 with ⟨s1, d1⟩ | ⟨s1, d1⟩
        · exact Or.inr ⟨s0.trans d1.symm, d0.trans s1.symm⟩
        · exact Or.inl ⟨s0.trans s1.symm, d0.trans d1.symm⟩
        · exact Or.inl ⟨s0.trans s1.symm, d0.trans d1.symm⟩
        · exact Or.inr ⟨s0.trans d1.symm, d0.trans s1.symm⟩
      exact hz4_ne1 j (he_inj (flowSnark_no_parallel_edges b hpar))
    cases h0 : cEdge 0 with
    | spoke c => exact (hnsw 0).1 c h0
    | wire c j t => exact (hnsw 0).2 c j t h0
    | cInt c e₀ =>
      have hstep_loc : ∀ j : ZMod 4, (∃ u : Fin 9, v j = .corner c u) →
          ∃ u' : Fin 9, v (j + 1) = .corner c u' := by
        intro j ⟨u₀, hu₀⟩
        have hst := hcycle j
        cases hj : cEdge j with
        | spoke c' => exact False.elim ((hnsw j).1 c' hj)
        | wire c' j' t' => exact False.elim ((hnsw j).2 c' j' t' hj)
        | bInt _ _ _ =>
          rw [hj, hu₀] at hst
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | cInt c' e' =>
          rw [hj, hu₀] at hst; dsimp [flowSnark] at hst
          rcases hst with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · simp at hs; exact ⟨cDst e', (hs.1 ▸ hd).symm⟩
          · simp at hd; exact ⟨cSrc e', (hd.1 ▸ hs).symm⟩
      have hex0 : ∃ u : Fin 9, v 0 = .corner c u := by
        have hst0 := hcycle 0; rw [h0] at hst0; dsimp [flowSnark] at hst0
        rcases hst0 with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact ⟨_, hs.symm⟩
        · exact ⟨_, hd.symm⟩
      have hex1 := hstep_loc 0 hex0
      have hex2 := hstep_loc 1 hex1
      have hex3 := hstep_loc 2 hex2
      have hex_loc : ∀ j : ZMod 4, ∃ u : Fin 9, v j = .corner c u := by
        intro j; fin_cases j
        · exact hex0
        · exact hex1
        · exact hex2
        · exact hex3
      let u : ZMod 4 → Fin 9 := fun j => Classical.choose (hex_loc j)
      have hu_eq : ∀ j : ZMod 4, v j = .corner c (u j) :=
        fun j => Classical.choose_spec (hex_loc j)
      have hadj : ∀ j : ZMod 4, cAdjBool (u j) (u (j + 1)) = true := by
        intro j
        have hst := hcycle j
        rw [hu_eq j, hu_eq (j + 1)] at hst
        cases hj : cEdge j with
        | spoke c' => exact False.elim ((hnsw j).1 c' hj)
        | wire c' j' t' => exact False.elim ((hnsw j).2 c' j' t' hj)
        | bInt _ _ _ =>
          rw [hj] at hst
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | cInt c' e' =>
          rw [hj] at hst; dsimp [flowSnark] at hst
          rcases hst with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp at hs hd
          · exact cAdjBool_of_edge e' _ _ (Or.inl ⟨hs.2, hd.2⟩)
          · exact cAdjBool_of_edge e' _ _ (Or.inr ⟨hs.2, hd.2⟩)
      have hc_symm : ∀ a d : Fin 9, cAdjBool a d = cAdjBool d a := by decide
      have h02 : (0 : ZMod 4) + 2 = 2 := by decide
      have h13 : (1 : ZMod 4) + 2 = 3 := by decide
      have hu02_ne : u 0 ≠ u 2 := fun h =>
        hv_opp_ne 0 (by rw [h02, hu_eq 0, hu_eq 2]; exact congrArg (SnarkV.corner c) h)
      have hu13_ne : u 1 ≠ u 3 := fun h =>
        hv_opp_ne 1 (by rw [h13, hu_eq 1, hu_eq 3]; exact congrArg (SnarkV.corner c) h)
      have hge2 := two_le_cCommonNbrs_of_two hu13_ne
        (hadj 0) (by rw [hc_symm]; exact hadj 1)
        (by rw [hc_symm]; simpa using hadj 3) (hadj 2)
      have hle1 := cNoFourCycle_bool (u 0) (u 2) hu02_ne
      omega
    | bInt c i e₀ =>
      have hstep_loc : ∀ j : ZMod 4, (∃ u : Fin 8, v j = .block c i u) →
          ∃ u' : Fin 8, v (j + 1) = .block c i u' := by
        intro j ⟨u₀, hu₀⟩
        have hst := hcycle j
        cases hj : cEdge j with
        | spoke c' => exact False.elim ((hnsw j).1 c' hj)
        | wire c' j' t' => exact False.elim ((hnsw j).2 c' j' t' hj)
        | cInt _ _ =>
          rw [hj, hu₀] at hst
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | bInt c' i' e' =>
          rw [hj, hu₀] at hst; dsimp [flowSnark] at hst
          rcases hst with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · simp at hs; exact ⟨xDst e', (hs.1 ▸ hs.2.1 ▸ hd).symm⟩
          · simp at hd; exact ⟨xSrc e', (hd.1 ▸ hd.2.1 ▸ hs).symm⟩
      have hex0 : ∃ u : Fin 8, v 0 = .block c i u := by
        have hst0 := hcycle 0; rw [h0] at hst0; dsimp [flowSnark] at hst0
        rcases hst0 with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact ⟨_, hs.symm⟩
        · exact ⟨_, hd.symm⟩
      have hex1 := hstep_loc 0 hex0
      have hex2 := hstep_loc 1 hex1
      have hex3 := hstep_loc 2 hex2
      have hex_loc : ∀ j : ZMod 4, ∃ u : Fin 8, v j = .block c i u := by
        intro j; fin_cases j
        · exact hex0
        · exact hex1
        · exact hex2
        · exact hex3
      let u : ZMod 4 → Fin 8 := fun j => Classical.choose (hex_loc j)
      have hu_eq : ∀ j : ZMod 4, v j = .block c i (u j) :=
        fun j => Classical.choose_spec (hex_loc j)
      have hadj : ∀ j : ZMod 4, xAdjBool (u j) (u (j + 1)) = true := by
        intro j
        have hst := hcycle j
        rw [hu_eq j, hu_eq (j + 1)] at hst
        cases hj : cEdge j with
        | spoke c' => exact False.elim ((hnsw j).1 c' hj)
        | wire c' j' t' => exact False.elim ((hnsw j).2 c' j' t' hj)
        | cInt _ _ =>
          rw [hj] at hst
          rcases hst with ⟨hs, _⟩ | ⟨_, hd⟩
          · simp [flowSnark] at hs
          · simp [flowSnark] at hd
        | bInt c' i' e' =>
          rw [hj] at hst; dsimp [flowSnark] at hst
          rcases hst with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp at hs hd
          · exact xAdjBool_of_edge e' _ _ (Or.inl ⟨hs.2.2, hd.2.2⟩)
          · exact xAdjBool_of_edge e' _ _ (Or.inr ⟨hs.2.2, hd.2.2⟩)
      have hx_symm : ∀ a d : Fin 8, xAdjBool a d = xAdjBool d a := by decide
      have h02 : (0 : ZMod 4) + 2 = 2 := by decide
      have h13 : (1 : ZMod 4) + 2 = 3 := by decide
      have hu02_ne : u 0 ≠ u 2 := fun h =>
        hv_opp_ne 0 (by rw [h02, hu_eq 0, hu_eq 2]; exact congrArg (SnarkV.block c i) h)
      have hu13_ne : u 1 ≠ u 3 := fun h =>
        hv_opp_ne 1 (by rw [h13, hu_eq 1, hu_eq 3]; exact congrArg (SnarkV.block c i) h)
      have hge2 := two_le_xCommonNbrs_of_two hu13_ne
        (hadj 0) (by rw [hx_symm]; exact hadj 1)
        (by rw [hx_symm]; simpa using hadj 3) (hadj 2)
      have hle1 := xNoFourCycle_bool (u 0) (u 2) hu02_ne
      omega

/-- **Exact Girth `5` Sharpness (`¬ HasGirthAtLeast (flowSnark b) 6`)**:
every `flowSnark b` (`b : ℕ`) contains an explicit `5`-cycle `0 — 1 — 5 — 7 — 4 — 0` inside
`corner 0`. -/
theorem flowSnark_not_hasGirthAtLeast_six (b : ℕ) :
    ¬ HasGirthAtLeast (flowSnark b) 6 := by
  intro hg6
  refine hg6 5 (by norm_num) (by norm_num) ?_
  let vLoc : ZMod 5 → Fin 9
    | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 7 | 4 => 4
  let eLoc : ZMod 5 → Fin 11
    | 0 => 0 | 1 => 5 | 2 => 8 | 3 => 9 | 4 => 4
  have heLoc_inj : Function.Injective eLoc := by decide
  have he_inj : Function.Injective (fun j : ZMod 5 => (SnarkE.cInt 0 (eLoc j) : SnarkE b)) := by
    intro j₁ j₂ h
    simp only [SnarkE.cInt.injEq, true_and] at h
    exact heLoc_inj h
  have hloc_cycle : ∀ j : ZMod 5,
      (cSrc (eLoc j) = vLoc j ∧ cDst (eLoc j) = vLoc (j + 1)) ∨
      (cSrc (eLoc j) = vLoc (j + 1) ∧ cDst (eLoc j) = vLoc j) := by decide
  refine ⟨inferInstance, fun j => .corner 0 (vLoc j), fun j => .cInt 0 (eLoc j), he_inj, ?_⟩
  intro j
  simpa [flowSnark] using hloc_cycle j

end TruthMines.TutteFiveFlowConjecture
