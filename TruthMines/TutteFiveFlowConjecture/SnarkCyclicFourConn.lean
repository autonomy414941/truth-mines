import TruthMines.TutteFiveFlowConjecture.SnarkRingTracks

/-!
# Quasi-`4`-Edge-Connectivity and Cyclic `4`-Edge-Connectivity of `flowSnark b`

Proves `flowSnark_card_le_one_of_cutEdges_le_three`, `flowSnark_three_le_cutEdges_of_nonempty_proper`,
and `flowSnark_isCyclicallyFourEdgeConnected` for every `b : ℕ`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Quasi-`4`-Edge-Connectivity of `flowSnark b` (`b : ℕ`)**:
every vertex cut `S ⊆ SnarkV b` of `flowSnark b` crossed by at most `3` edges is trivial (`S` or
`V \ S` has cardinality at most `1`). -/
theorem flowSnark_card_le_one_of_cutEdges_le_three
    (b : ℕ) (S : Finset (SnarkV b))
    (hcut : (cutEdges (flowSnark b) S).card ≤ 3) :
    S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1 := by
  suffices hhub_out :
      ∀ T : Finset (SnarkV b), SnarkV.hub ∉ T →
        (cutEdges (flowSnark b) T).card ≤ 3 →
        T.card ≤ 1 ∨ (Finset.univ \ T).card ≤ 1 by
    by_cases hh : SnarkV.hub ∉ S
    · exact hhub_out S hh hcut
    · push Not at hh
      let Sc : Finset (SnarkV b) := Finset.univ \ S
      have hh_c : SnarkV.hub ∉ Sc := by simp [Sc, hh]
      have hcut_eq : cutEdges (flowSnark b) Sc = cutEdges (flowSnark b) S := by
        ext e
        simp only [mem_cutEdges_iff, CrossesCut, Sc, Finset.mem_sdiff, Finset.mem_univ,
          true_and, not_not]
        tauto
      have hSc_compl : Finset.univ \ Sc = S := by
        ext w; simp [Sc]
      rcases hhub_out Sc hh_c (hcut_eq ▸ hcut) with h1 | h2
      · exact Or.inr h1
      · rw [hSc_compl] at h2; exact Or.inl h2
  intro T hhub hT_cut
  let Mc : Fin 3 → Fin 9 → Bool := fun c v => decide (SnarkV.corner c v ∈ T)
  let Mb : Fin 3 → Fin b → Fin 8 → Bool := fun c i v => decide (SnarkV.block c i v ∈ T)
  have hcInt_bit : ∀ (c : Fin 3) (e : Fin 11),
      cutBit b T (.cInt c e) = b2n (Mc c (cSrc e) != Mc c (cDst e)) := fun _ _ => rfl
  have hbInt_bit : ∀ (c : Fin 3) (i : Fin b) (e : Fin 10),
      cutBit b T (.bInt c i e) = b2n (Mb c i (xSrc e) != Mb c i (xDst e)) := fun _ _ _ => rfl
  have hspoke_bit : ∀ c : Fin 3, cutBit b T (.spoke c) = b2n (Mc c 8) := by
    intro c
    simp only [cutBit, flowSnark, hhub, decide_false, Bool.false_bne, Mc]; rfl
  have hcMask_le9 : ∀ c : Fin 3, cMaskCard (Mc c) ≤ 9 := by
    intro c
    calc
      cMaskCard (Mc c) ≤ ∑ _v : Fin 9, 1 := Finset.sum_le_sum fun v _ => b2n_le_one (Mc c v)
      _ = 9 := by simp
  have hxMask_le8 : ∀ (c : Fin 3) (i : Fin b), xMaskCard (Mb c i) ≤ 8 := by
    intro c i
    calc
      xMaskCard (Mb c i) ≤ ∑ _v : Fin 8, 1 := Finset.sum_le_sum fun v _ => b2n_le_one (Mb c i v)
      _ = 8 := by simp
  have hcMixed_ge2 : ∀ c : Fin 3,
      0 < cMaskCard (Mc c) → cMaskCard (Mc c) < 9 → 2 ≤ cIntCutCard (Mc c) := by
    intro c hpos hlt
    rw [cMaskCard_eq] at hpos hlt
    rw [cIntCutCard_eq]
    exact cCutFast_ge_two_of_mixed _ _ _ _ _ _ _ _ _ hpos hlt
  have hxMixed_ge2 : ∀ (c : Fin 3) (i : Fin b),
      0 < xMaskCard (Mb c i) → xMaskCard (Mb c i) < 8 → 2 ≤ xIntCutCard (Mb c i) := by
    intro c i hpos hlt
    rw [xMaskCard_eq] at hpos hlt
    rw [xIntCutCard_eq]
    exact xCutFast_ge_two_of_mixed _ _ _ _ _ _ _ _ hpos hlt
  let gFull (g : Fin 3 × Fin (b + 1)) : Prop :=
    if h : (g.2 : ℕ) = 0 then cMaskCard (Mc g.1) = 9
    else xMaskCard (Mb g.1 ⟨(g.2 : ℕ) - 1, by omega⟩) = 8
  let gEmpty (g : Fin 3 × Fin (b + 1)) : Prop :=
    if h : (g.2 : ℕ) = 0 then cMaskCard (Mc g.1) = 0
    else xMaskCard (Mb g.1 ⟨(g.2 : ℕ) - 1, by omega⟩) = 0
  have hgFull_all_true : ∀ g : Fin 3 × Fin (b + 1), gFull g →
      (∀ t : Fin 2, decide (ringVert b t g ∈ T) = true) := by
    rintro ⟨c, j⟩ hfull t
    by_cases hj : (j : ℕ) = 0
    · dsimp [gFull, ringVert] at hfull ⊢
      simp only [hj, ↓reduceDIte] at hfull ⊢
      exact (cMaskCard_eq_nine_iff (Mc c)).mp hfull (cLeftTerm t)
    · dsimp [gFull, ringVert] at hfull ⊢
      simp only [hj, ↓reduceDIte] at hfull ⊢
      exact (xMaskCard_eq_eight_iff (Mb c ⟨(j : ℕ) - 1, by omega⟩)).mp hfull (xLeftTerm t)
  have hgEmpty_all_false : ∀ g : Fin 3 × Fin (b + 1), gEmpty g →
      (∀ t : Fin 2, decide (ringVert b t g ∈ T) = false) := by
    rintro ⟨c, j⟩ hemp t
    by_cases hj : (j : ℕ) = 0
    · dsimp [gEmpty, ringVert] at hemp ⊢
      simp only [hj, ↓reduceDIte] at hemp ⊢
      exact (cMaskCard_eq_zero_iff (Mc c)).mp hemp (cLeftTerm t)
    · dsimp [gEmpty, ringVert] at hemp ⊢
      simp only [hj, ↓reduceDIte] at hemp ⊢
      exact (xMaskCard_eq_zero_iff (Mb c ⟨(j : ℕ) - 1, by omega⟩)).mp hemp (xLeftTerm t)
  by_cases hex_full : ∃ g₁ : Fin 3 × Fin (b + 1), gFull g₁
  · rcases hex_full with ⟨g₁, hg₁_full⟩
    by_cases hall_full : ∀ g : Fin 3 × Fin (b + 1), gFull g
    · refine Or.inr ?_
      have hc_all9 : ∀ c : Fin 3, cMaskCard (Mc c) = 9 :=
        fun c => by simpa [gFull] using hall_full (c, 0)
      have hb_all8 : ∀ (c : Fin 3) (i : Fin b), xMaskCard (Mb c i) = 8 :=
        fun c i => hall_full (c, i.succ)
      have hT_card : T.card = 27 + 24 * b := by
        rw [card_SnarkV_eq_sum]
        have hh0 : b2n (decide (SnarkV.hub ∈ T)) = 0 := by simp [hhub, b2n]
        have hsc : (∑ c : Fin 3, cMaskCard (fun v => decide (SnarkV.corner c v ∈ T))) = 27 := by
          change (∑ c : Fin 3, cMaskCard (Mc c)) = 27
          simp_rw [hc_all9]; decide
        have hsx : (∑ c : Fin 3, ∑ i : Fin b,
            xMaskCard (fun v => decide (SnarkV.block c i v ∈ T))) = 24 * b := by
          change (∑ c : Fin 3, ∑ i : Fin b, xMaskCard (Mb c i)) = 24 * b
          simp_rw [hb_all8]; simp [mul_comm, mul_left_comm]
        rw [hh0, hsc, hsx]
      have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      have hU : (Finset.univ : Finset (SnarkV b)).card = 28 + 24 * b :=
        flowSnark_card_vertices b
      rw [hU, hT_card] at hpart
      omega
    · push Not at hall_full
      rcases hall_full with ⟨g₀, hg₀_notFull⟩
      by_cases hex_empty : ∃ g₂ : Fin 3 × Fin (b + 1), gEmpty g₂
      · rcases hex_empty with ⟨g₂, hg₂_empty⟩
        have : NeZero (3 * (b + 1)) := ⟨by omega⟩
        let r₁ : ZMod (3 * (b + 1)) := (ringEquiv b).symm g₁
        let r₂ : ZMod (3 * (b + 1)) := (ringEquiv b).symm g₂
        let P (t : Fin 2) (r : ZMod (3 * (b + 1))) : Bool :=
          decide (ringVert b t (ringEquiv b r) ∈ T)
        have htrack_ge2 : ∀ t : Fin 2,
            2 ≤ ∑ r : ZMod (3 * (b + 1)),
              ∑ s : Fin 3, cutBit b T (segEdge b t (ringEquiv b r) s) := by
          intro t
          have hPr₁ : P t r₁ = true := by
            dsimp [P, r₁]; rw [Equiv.apply_symm_apply]; exact hgFull_all_true g₁ hg₁_full t
          have hPr₂ : P t r₂ = false := by
            dsimp [P, r₂]; rw [Equiv.apply_symm_apply]; exact hgEmpty_all_false g₂ hg₂_empty t
          have hne12 : P t r₁ ≠ P t r₂ := by rw [hPr₁, hPr₂]; decide
          have htrans := two_le_transitions_of_nonconst (by omega) (P t) hne12
          let Trans := (Finset.univ : Finset (ZMod (3 * (b + 1)))).filter
            (fun r => P t r ≠ P t (r + 1))
          have hle_sum : Trans.card ≤
              ∑ r : ZMod (3 * (b + 1)),
                ∑ s : Fin 3, cutBit b T (segEdge b t (ringEquiv b r) s) := by
            calc
              Trans.card = ∑ _r ∈ Trans, 1 := by simp
              _ ≤ ∑ r ∈ Trans, ∑ s : Fin 3, cutBit b T (segEdge b t (ringEquiv b r) s) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hr_ne : P t r ≠ P t (r + 1) := (Finset.mem_filter.mp hr).2
                dsimp [P] at hr_ne
                rw [ringEquiv_succ_ringVert] at hr_ne
                exact one_le_segEdge_cutBit_of_ne b T t (ringEquiv b r) hr_ne
              _ ≤ ∑ r : ZMod (3 * (b + 1)),
                    ∑ s : Fin 3, cutBit b T (segEdge b t (ringEquiv b r) s) := by
                have hu := Finset.sdiff_union_of_subset (Finset.subset_univ Trans)
                rw [← hu, Finset.sum_union Finset.sdiff_disjoint]
                omega
          exact htrans.trans hle_sum
        have h4 : 4 ≤ (cutEdges (flowSnark b) T).card := by
          let emb : (Fin 2 × ZMod (3 * (b + 1)) × Fin 3) → SnarkE b :=
            fun x => segEdge b x.1 (ringEquiv b x.2.1) x.2.2
          have hemb : Function.Injective emb := by
            rintro ⟨t₁, r_a, s₁⟩ ⟨t₂, r_b, s₂⟩ h
            have hinj := @segEdge_injective b (t₁, ringEquiv b r_a, s₁) (t₂, ringEquiv b r_b, s₂) h
            simp only [Prod.mk.injEq] at hinj ⊢
            exact ⟨hinj.1, (ringEquiv b).injective hinj.2.1, hinj.2.2⟩
          have hsum_le := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
          simp only [Fintype.sum_prod_type] at hsum_le
          dsimp [emb] at hsum_le
          rw [Fin.sum_univ_two] at hsum_le
          have h0 := htrack_ge2 0
          have h1 := htrack_ge2 1
          omega
        omega
      · push Not at hex_empty
        have hg₀_notEmpty := hex_empty g₀
        rcases g₀ with ⟨c₀, j₀⟩
        by_cases hj₀ : (j₀ : ℕ) = 0
        · dsimp [gFull, gEmpty] at hg₀_notFull hg₀_notEmpty
          simp only [hj₀, ↓reduceDIte] at hg₀_notFull hg₀_notEmpty
          have hle9 := hcMask_le9 c₀
          have hc₀_ge2 : 2 ≤ cIntCutCard (Mc c₀) := hcMixed_ge2 c₀ (by omega) (by omega)
          by_cases hc1_full : cMaskCard (Mc (c₀ + 1)) = 9
          · by_cases hc2_full : cMaskCard (Mc (c₀ - 1)) = 9
            · have hs1 : Mc (c₀ + 1) 8 = true :=
                (cMaskCard_eq_nine_iff (Mc (c₀ + 1))).mp hc1_full 8
              have hs2 : Mc (c₀ - 1) 8 = true :=
                (cMaskCard_eq_nine_iff (Mc (c₀ - 1))).mp hc2_full 8
              let emb : (Fin 11 ⊕ Bool) → SnarkE b
                | .inl e => .cInt c₀ e
                | .inr true => .spoke (c₀ + 1)
                | .inr false => .spoke (c₀ - 1)
              have hemb : Function.Injective emb := by
                have hne_c : ∀ c : Fin 3, c + 1 ≠ c - 1 := by decide
                rintro (e₁ | b₁) (e₂ | b₂) h
                · simp [emb] at h; exact congrArg Sum.inl h
                · cases b₂ <;> simp [emb] at h
                · cases b₁ <;> simp [emb] at h
                · cases b₁ <;> cases b₂ <;> simp [emb] at h ⊢
                  · exact False.elim (hne_c c₀ h.symm)
                  · exact False.elim (hne_c c₀ h)
              have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
              simp only [Fintype.sum_sum_type, Fintype.sum_bool, emb, hcInt_bit,
                hspoke_bit, hs1, hs2, b2n, ↓reduceIte] at hle
              change cIntCutCard (Mc c₀) + (1 + 1) ≤ _ at hle
              omega
            · have hne0 : cMaskCard (Mc (c₀ - 1)) ≠ 0 := by
                simpa [gEmpty] using hex_empty (c₀ - 1, 0)
              have hle9' := hcMask_le9 (c₀ - 1)
              have hc2_ge2 : 2 ≤ cIntCutCard (Mc (c₀ - 1)) :=
                hcMixed_ge2 (c₀ - 1) (by omega) (by omega)
              let emb : (Fin 11 ⊕ Fin 11) → SnarkE b
                | .inl e => .cInt c₀ e
                | .inr e => .cInt (c₀ - 1) e
              have hemb : Function.Injective emb := by
                have hne_c : ∀ c : Fin 3, c ≠ c - 1 := by decide
                rintro (e₁ | e₁) (e₂ | e₂) h
                · simp [emb] at h; exact congrArg Sum.inl h
                · dsimp [emb] at h; exact False.elim (hne_c c₀ (SnarkE.cInt.inj h).1)
                · dsimp [emb] at h; exact False.elim (hne_c c₀ (SnarkE.cInt.inj h).1.symm)
                · simp [emb] at h; exact congrArg Sum.inr h
              have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
              simp only [Fintype.sum_sum_type, emb, hcInt_bit] at hle
              change cIntCutCard (Mc c₀) + cIntCutCard (Mc (c₀ - 1)) ≤ _ at hle
              omega
          · have hne0 : cMaskCard (Mc (c₀ + 1)) ≠ 0 := by
              simpa [gEmpty] using hex_empty (c₀ + 1, 0)
            have hle9' := hcMask_le9 (c₀ + 1)
            have hc1_ge2 : 2 ≤ cIntCutCard (Mc (c₀ + 1)) :=
              hcMixed_ge2 (c₀ + 1) (by omega) (by omega)
            let emb : (Fin 11 ⊕ Fin 11) → SnarkE b
              | .inl e => .cInt c₀ e
              | .inr e => .cInt (c₀ + 1) e
            have hemb : Function.Injective emb := by
              have hne_c : ∀ c : Fin 3, c ≠ c + 1 := by decide
              rintro (e₁ | e₁) (e₂ | e₂) h
              · simp [emb] at h; exact congrArg Sum.inl h
              · dsimp [emb] at h; exact False.elim (hne_c c₀ (SnarkE.cInt.inj h).1)
              · dsimp [emb] at h; exact False.elim (hne_c c₀ (SnarkE.cInt.inj h).1.symm)
              · simp [emb] at h; exact congrArg Sum.inr h
            have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
            simp only [Fintype.sum_sum_type, emb, hcInt_bit] at hle
            change cIntCutCard (Mc c₀) + cIntCutCard (Mc (c₀ + 1)) ≤ _ at hle
            omega
        · dsimp [gFull, gEmpty] at hg₀_notFull hg₀_notEmpty
          simp only [hj₀, ↓reduceDIte] at hg₀_notFull hg₀_notEmpty
          set i₀ : Fin b := ⟨(j₀ : ℕ) - 1, by omega⟩
          have hle8 := hxMask_le8 c₀ i₀
          have hx₀_ge2 : 2 ≤ xIntCutCard (Mb c₀ i₀) := hxMixed_ge2 c₀ i₀ (by omega) (by omega)
          by_cases hall_c_full : ∀ c : Fin 3, cMaskCard (Mc c) = 9
          · have hs_true : ∀ c : Fin 3, Mc c 8 = true :=
              fun c => (cMaskCard_eq_nine_iff (Mc c)).mp (hall_c_full c) 8
            let emb : (Fin 10 ⊕ Fin 3) → SnarkE b
              | .inl e => .bInt c₀ i₀ e
              | .inr c => .spoke c
            have hemb : Function.Injective emb := by
              rintro (e₁ | c₁) (e₂ | c₂) h <;> simp [emb] at h ⊢ <;> exact h
            have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
            simp only [Fintype.sum_sum_type, emb, hbInt_bit, hspoke_bit, hs_true,
              b2n, ↓reduceIte] at hle
            change xIntCutCard (Mb c₀ i₀) + ∑ _c : Fin 3, 1 ≤ _ at hle
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_one] at hle
            omega
          · push Not at hall_c_full
            rcases hall_c_full with ⟨c₁, hc₁_nf⟩
            have hc₁_ne0 : cMaskCard (Mc c₁) ≠ 0 := by simpa [gEmpty] using hex_empty (c₁, 0)
            have hc₁_le9 := hcMask_le9 c₁
            have hc₁_ge2 : 2 ≤ cIntCutCard (Mc c₁) := hcMixed_ge2 c₁ (by omega) (by omega)
            let emb : (Fin 10 ⊕ Fin 11) → SnarkE b
              | .inl e => .bInt c₀ i₀ e
              | .inr e => .cInt c₁ e
            have hemb : Function.Injective emb := by
              rintro (e₁ | e₁) (e₂ | e₂) h <;> simp [emb] at h ⊢ <;> exact h
            have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
            simp only [Fintype.sum_sum_type, emb, hbInt_bit, hcInt_bit] at hle
            change xIntCutCard (Mb c₀ i₀) + cIntCutCard (Mc c₁) ≤ _ at hle
            omega
  · push Not at hex_full
    refine Or.inl ?_
    have hc_lt9 : ∀ c : Fin 3, cMaskCard (Mc c) < 9 := by
      intro c
      have hne9 : cMaskCard (Mc c) ≠ 9 := by simpa [gFull] using hex_full (c, 0)
      have hle9 := hcMask_le9 c
      omega
    have hx_lt8 : ∀ (c : Fin 3) (i : Fin b), xMaskCard (Mb c i) < 8 := by
      intro c i
      have h : xMaskCard (Mb c i) ≠ 8 := hex_full (c, i.succ)
      have hle8 := hxMask_le8 c i
      omega
    by_cases hex_c_pos : ∃ c₀ : Fin 3, 0 < cMaskCard (Mc c₀)
    · rcases hex_c_pos with ⟨c₀, hc₀_pos⟩
      have hc₀_ge2 := hcMixed_ge2 c₀ hc₀_pos (hc_lt9 c₀)
      have hc_other0 : ∀ c : Fin 3, c ≠ c₀ → cMaskCard (Mc c) = 0 := by
        intro c hne
        by_contra hnz
        have hge2 := hcMixed_ge2 c (by omega) (hc_lt9 c)
        let emb : (Fin 11 ⊕ Fin 11) → SnarkE b
          | .inl e => .cInt c₀ e
          | .inr e => .cInt c e
        have hemb : Function.Injective emb := by
          rintro (e₁ | e₁) (e₂ | e₂) h <;> simp [emb] at h
          · exact congrArg Sum.inl h
          · exact False.elim (hne h.1.symm)
          · exact False.elim (hne h.1)
          · exact congrArg Sum.inr h
        have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
        simp only [Fintype.sum_sum_type, emb, hcInt_bit] at hle
        change cIntCutCard (Mc c₀) + cIntCutCard (Mc c) ≤ _ at hle
        omega
      have hx_all0 : ∀ (c : Fin 3) (i : Fin b), xMaskCard (Mb c i) = 0 := by
        intro c i
        by_contra hnz
        have hge2 := hxMixed_ge2 c i (by omega) (hx_lt8 c i)
        let emb : (Fin 11 ⊕ Fin 10) → SnarkE b
          | .inl e => .cInt c₀ e
          | .inr e => .bInt c i e
        have hemb : Function.Injective emb := by
          rintro (e₁ | e₁) (e₂ | e₂) h <;> simp [emb] at h ⊢ <;> exact h
        have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
        simp only [Fintype.sum_sum_type, emb, hcInt_bit, hbInt_bit] at hle
        change cIntCutCard (Mc c₀) + xIntCutCard (Mb c i) ≤ _ at hle
        omega
      let extC : Fin 5 → SnarkE b
        | 0 => .wire (c₀ - 1) (Fin.last b) 0
        | 1 => .wire (c₀ - 1) (Fin.last b) 1
        | 2 => .wire c₀ 0 0
        | 3 => .wire c₀ 0 1
        | 4 => .spoke c₀
      let emb : (Fin 11 ⊕ Fin 5) → SnarkE b
        | .inl e => .cInt c₀ e
        | .inr k => extC k
      have hne_sub_all : ∀ c : Fin 3, c - 1 ≠ c := by decide
      have hne_add_all : ∀ c : Fin 3, c + 1 ≠ c := by decide
      have hemb : Function.Injective emb := by
        rintro (e₁ | k₁) (e₂ | k₂) h
        · simp [emb] at h; exact congrArg Sum.inl h
        · fin_cases k₂ <;> simp [emb, extC] at h
        · fin_cases k₁ <;> simp [emb, extC] at h
        · congr 1
          fin_cases k₁ <;> fin_cases k₂ <;> dsimp [emb, extC] at h
          · rfl
          · exact False.elim (by cases (SnarkE.wire.inj h).2.2)
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1)
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1)
          · cases h
          · exact False.elim (by cases (SnarkE.wire.inj h).2.2)
          · rfl
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1)
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1)
          · cases h
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1.symm)
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1.symm)
          · rfl
          · exact False.elim (by cases (SnarkE.wire.inj h).2.2)
          · cases h
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1.symm)
          · exact False.elim (hne_sub_all c₀ (SnarkE.wire.inj h).1.symm)
          · exact False.elim (by cases (SnarkE.wire.inj h).2.2)
          · rfl
          · cases h
          · cases h
          · cases h
          · cases h
          · cases h
          · rfl
      have hext_sum :
          ∑ k : Fin 5, cutBit b T (extC k) =
            cTermFast (Mc c₀ 0) (Mc c₀ 3) (Mc c₀ 5) (Mc c₀ 6) (Mc c₀ 8) := by
        have hc_sub_false := (cMaskCard_eq_zero_iff (Mc (c₀ - 1))).mp
          (hc_other0 (c₀ - 1) (hne_sub_all c₀))
        have hc_add_false := (cMaskCard_eq_zero_iff (Mc (c₀ + 1))).mp
          (hc_other0 (c₀ + 1) (hne_add_all c₀))
        have hw_left : ∀ t : Fin 2, wireSrc b (c₀ - 1) (Fin.last b) t ∉ T := by
          intro t
          dsimp [wireSrc, Fin.last]
          by_cases hb0 : b = 0
          · simp only [hb0, ↓reduceDIte]
            exact decide_eq_false_iff_not.mp (hc_sub_false (cRightTerm t))
          · simp only [hb0, ↓reduceDIte]
            exact decide_eq_false_iff_not.mp
              ((xMaskCard_eq_zero_iff (Mb (c₀ - 1) ⟨b - 1, by omega⟩)).mp (hx_all0 _ _) _)
        have hw_left_dst : ∀ t : Fin 2,
            wireDst b (c₀ - 1) (Fin.last b) t = .corner c₀ (cLeftTerm t) := by
          intro t
          dsimp [wireDst, Fin.last]
          have hc_eq : ∀ c : Fin 3, (c - 1) + 1 = c := by decide
          simp [hc_eq c₀]
        have hw_right_dst : ∀ t : Fin 2, wireDst b c₀ 0 t ∉ T := by
          intro t
          dsimp [wireDst]
          by_cases hb0 : 0 < b
          · simp only [hb0, ↓reduceDIte]
            exact decide_eq_false_iff_not.mp
              ((xMaskCard_eq_zero_iff (Mb c₀ ⟨0, hb0⟩)).mp (hx_all0 _ _) _)
          · simp only [hb0, ↓reduceDIte]
            exact decide_eq_false_iff_not.mp (hc_add_false (cLeftTerm t))
        have hw_right_src : ∀ t : Fin 2, wireSrc b c₀ 0 t = .corner c₀ (cRightTerm t) :=
          fun _ => rfl
        have h0 : cutBit b T (extC 0) = b2n (Mc c₀ 0) := by
          change cutBit b T (.wire (c₀ - 1) (Fin.last b) 0) = _
          rw [cutBit_wire]
          simp only [hw_left 0, decide_false, hw_left_dst 0, cLeftTerm, Bool.false_bne]; rfl
        have h1 : cutBit b T (extC 1) = b2n (Mc c₀ 3) := by
          change cutBit b T (.wire (c₀ - 1) (Fin.last b) 1) = _
          rw [cutBit_wire]
          simp only [hw_left 1, decide_false, hw_left_dst 1, cLeftTerm, Bool.false_bne]; rfl
        have h2 : cutBit b T (extC 2) = b2n (Mc c₀ 5) := by
          change cutBit b T (.wire c₀ 0 0) = _
          rw [cutBit_wire]
          simp only [hw_right_src 0, hw_right_dst 0, decide_false, cRightTerm, Bool.bne_false]; rfl
        have h3 : cutBit b T (extC 3) = b2n (Mc c₀ 6) := by
          change cutBit b T (.wire c₀ 0 1) = _
          rw [cutBit_wire]
          simp only [hw_right_src 1, hw_right_dst 1, decide_false, cRightTerm, Bool.bne_false]; rfl
        have h4 : cutBit b T (extC 4) = b2n (Mc c₀ 8) := hspoke_bit c₀
        rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
        rfl
      have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
      simp only [Fintype.sum_sum_type, emb, hcInt_bit] at hle
      change cIntCutCard (Mc c₀) + ∑ k : Fin 5, cutBit b T (extC k) ≤ _ at hle
      rw [cIntCutCard_eq, hext_sum] at hle
      have hc₀_le1 := cMaskFast_le_one_of_isolated_cut_le_three
        (Mc c₀ 0) (Mc c₀ 1) (Mc c₀ 2) (Mc c₀ 3) (Mc c₀ 4)
        (Mc c₀ 5) (Mc c₀ 6) (Mc c₀ 7) (Mc c₀ 8) (hle.trans hT_cut)
      rw [← cMaskCard_eq] at hc₀_le1
      rw [card_SnarkV_eq_sum]
      have hh0 : b2n (decide (SnarkV.hub ∈ T)) = 0 := by simp [hhub, b2n]
      have hsum_c : (∑ c : Fin 3, cMaskCard (fun v => decide (SnarkV.corner c v ∈ T))) =
          cMaskCard (Mc c₀) := by
        change (∑ c : Fin 3, cMaskCard (Mc c)) = cMaskCard (Mc c₀)
        rw [Finset.sum_eq_single c₀]
        · intro c _ hne; exact hc_other0 c hne
        · intro hn; exact False.elim (hn (Finset.mem_univ c₀))
      have hsum_x : (∑ c : Fin 3, ∑ i : Fin b,
          xMaskCard (fun v => decide (SnarkV.block c i v ∈ T))) = 0 := by
        change (∑ c : Fin 3, ∑ i : Fin b, xMaskCard (Mb c i)) = 0
        simp_rw [hx_all0]; simp
      rw [hh0, hsum_c, hsum_x]
      omega
    · push Not at hex_c_pos
      have hc_all0 : ∀ c : Fin 3, cMaskCard (Mc c) = 0 :=
        fun c => Nat.eq_zero_of_le_zero (hex_c_pos c)
      by_cases hex_x_pos : ∃ (c₀ : Fin 3) (i₀ : Fin b), 0 < xMaskCard (Mb c₀ i₀)
      · rcases hex_x_pos with ⟨c₀, i₀, hx₀_pos⟩
        have hx₀_ge2 := hxMixed_ge2 c₀ i₀ hx₀_pos (hx_lt8 c₀ i₀)
        have hx_other0 : ∀ (c : Fin 3) (i : Fin b),
            (c, i) ≠ (c₀, i₀) → xMaskCard (Mb c i) = 0 := by
          intro c i hne
          by_contra hnz
          have hge2 := hxMixed_ge2 c i (by omega) (hx_lt8 c i)
          let emb : (Fin 10 ⊕ Fin 10) → SnarkE b
            | .inl e => .bInt c₀ i₀ e
            | .inr e => .bInt c i e
          have hemb : Function.Injective emb := by
            rintro (e₁ | e₁) (e₂ | e₂) h <;> simp [emb] at h
            · exact congrArg Sum.inl h
            · exact False.elim (hne (Prod.ext h.1.symm h.2.1.symm))
            · exact False.elim (hne (Prod.ext h.1 h.2.1))
            · exact congrArg Sum.inr h
          have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
          simp only [Fintype.sum_sum_type, emb, hbInt_bit] at hle
          change xIntCutCard (Mb c₀ i₀) + xIntCutCard (Mb c i) ≤ _ at hle
          omega
        let extX : Fin 4 → SnarkE b
          | 0 => .wire c₀ i₀.castSucc 0
          | 1 => .wire c₀ i₀.castSucc 1
          | 2 => .wire c₀ i₀.succ 0
          | 3 => .wire c₀ i₀.succ 1
        let emb : (Fin 10 ⊕ Fin 4) → SnarkE b
          | .inl e => .bInt c₀ i₀ e
          | .inr k => extX k
        have hemb : Function.Injective emb := by
          have hcs_ne : i₀.castSucc ≠ i₀.succ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          rintro (e₁ | k₁) (e₂ | k₂) h
          · simp [emb] at h; exact congrArg Sum.inl h
          · fin_cases k₂ <;> simp [emb, extX] at h
          · fin_cases k₁ <;> simp [emb, extX] at h
          · congr 1
            fin_cases k₁ <;> fin_cases k₂ <;> simp [emb, extX] at h ⊢
            · exact False.elim (hcs_ne h)
            · exact False.elim (hcs_ne h)
            · exact False.elim (hcs_ne h.symm)
            · exact False.elim (hcs_ne h.symm)
        have hext_sum :
            ∑ k : Fin 4, cutBit b T (extX k) =
              xTermFast (Mb c₀ i₀ 0) (Mb c₀ i₀ 3) (Mb c₀ i₀ 5) (Mb c₀ i₀ 6) := by
          have hw_left_src : ∀ t : Fin 2, wireSrc b c₀ i₀.castSucc t ∉ T := by
            intro t
            dsimp [wireSrc]
            by_cases hi0 : (i₀ : ℕ) = 0
            · simp only [hi0, ↓reduceDIte]
              exact decide_eq_false_iff_not.mp
                ((cMaskCard_eq_zero_iff (Mc c₀)).mp (hc_all0 c₀) (cRightTerm t))
            · simp only [hi0, ↓reduceDIte]
              have hne_prev : (c₀, (⟨(i₀ : ℕ) - 1, by omega⟩ : Fin b)) ≠ (c₀, i₀) := fun h => by
                have hv := congrArg (fun p : Fin 3 × Fin b => (p.2 : ℕ)) h; dsimp at hv; omega
              exact decide_eq_false_iff_not.mp
                ((xMaskCard_eq_zero_iff (Mb c₀ ⟨(i₀ : ℕ) - 1, by omega⟩)).mp
                  (hx_other0 _ _ hne_prev) _)
          have hw_left_dst : ∀ t : Fin 2,
              wireDst b c₀ i₀.castSucc t = .block c₀ i₀ (xLeftTerm t) := by
            intro t; dsimp [wireDst]; simp [i₀.2]
          have hw_right_src : ∀ t : Fin 2,
              wireSrc b c₀ i₀.succ t = .block c₀ i₀ (xRightTerm t) :=
            fun _ => rfl
          have hw_right_dst : ∀ t : Fin 2, wireDst b c₀ i₀.succ t ∉ T := by
            intro t
            dsimp [wireDst]
            by_cases hlt : (i₀ : ℕ) + 1 < b
            · simp only [hlt, ↓reduceDIte]
              have hne_next : (c₀, (⟨(i₀ : ℕ) + 1, hlt⟩ : Fin b)) ≠ (c₀, i₀) := fun h => by
                have hv := congrArg (fun p : Fin 3 × Fin b => (p.2 : ℕ)) h; dsimp at hv; omega
              exact decide_eq_false_iff_not.mp
                ((xMaskCard_eq_zero_iff (Mb c₀ ⟨(i₀ : ℕ) + 1, hlt⟩)).mp
                  (hx_other0 _ _ hne_next) _)
            · simp only [hlt, ↓reduceDIte]
              exact decide_eq_false_iff_not.mp
                ((cMaskCard_eq_zero_iff (Mc (c₀ + 1))).mp (hc_all0 (c₀ + 1)) (cLeftTerm t))
          have h0 : cutBit b T (extX 0) = b2n (Mb c₀ i₀ 0) := by
            change cutBit b T (.wire c₀ i₀.castSucc 0) = _
            rw [cutBit_wire]
            simp only [hw_left_src 0, decide_false, hw_left_dst 0, xLeftTerm, Bool.false_bne]; rfl
          have h1 : cutBit b T (extX 1) = b2n (Mb c₀ i₀ 3) := by
            change cutBit b T (.wire c₀ i₀.castSucc 1) = _
            rw [cutBit_wire]
            simp only [hw_left_src 1, decide_false, hw_left_dst 1, xLeftTerm, Bool.false_bne]; rfl
          have h2 : cutBit b T (extX 2) = b2n (Mb c₀ i₀ 5) := by
            change cutBit b T (.wire c₀ i₀.succ 0) = _
            rw [cutBit_wire]
            simp only [hw_right_src 0, hw_right_dst 0, decide_false, xRightTerm, Bool.bne_false]
            rfl
          have h3 : cutBit b T (extX 3) = b2n (Mb c₀ i₀ 6) := by
            change cutBit b T (.wire c₀ i₀.succ 1) = _
            rw [cutBit_wire]
            simp only [hw_right_src 1, hw_right_dst 1, decide_false, xRightTerm, Bool.bne_false]
            rfl
          rw [Fin.sum_univ_four, h0, h1, h2, h3]
          rfl
        have hle := sum_cutBit_le_card_cutEdges_of_injective b T emb hemb
        simp only [Fintype.sum_sum_type, emb, hbInt_bit] at hle
        change xIntCutCard (Mb c₀ i₀) + ∑ k : Fin 4, cutBit b T (extX k) ≤ _ at hle
        rw [xIntCutCard_eq, hext_sum] at hle
        have hx₀_le1 := xMaskFast_le_one_of_isolated_cut_le_three
          (Mb c₀ i₀ 0) (Mb c₀ i₀ 1) (Mb c₀ i₀ 2) (Mb c₀ i₀ 3)
          (Mb c₀ i₀ 4) (Mb c₀ i₀ 5) (Mb c₀ i₀ 6) (Mb c₀ i₀ 7) (hle.trans hT_cut)
        rw [← xMaskCard_eq] at hx₀_le1
        rw [card_SnarkV_eq_sum]
        have hh0 : b2n (decide (SnarkV.hub ∈ T)) = 0 := by simp [hhub, b2n]
        have hsum_c : (∑ c : Fin 3, cMaskCard (fun v => decide (SnarkV.corner c v ∈ T))) = 0 := by
          change (∑ c : Fin 3, cMaskCard (Mc c)) = 0; simp_rw [hc_all0]; simp
        have hsum_x : (∑ c : Fin 3, ∑ i : Fin b,
            xMaskCard (fun v => decide (SnarkV.block c i v ∈ T))) = xMaskCard (Mb c₀ i₀) := by
          change (∑ c : Fin 3, ∑ i : Fin b, xMaskCard (Mb c i)) = xMaskCard (Mb c₀ i₀)
          rw [← Fintype.sum_prod_type']
          rw [Finset.sum_eq_single (c₀, i₀)]
          · rintro ⟨c, i⟩ _ hne; exact hx_other0 c i hne
          · intro hn; exact False.elim (hn (Finset.mem_univ _))
        rw [hh0, hsum_c, hsum_x]
        omega
      · push Not at hex_x_pos
        have hx_all0 : ∀ (c : Fin 3) (i : Fin b), xMaskCard (Mb c i) = 0 :=
          fun c i => Nat.eq_zero_of_le_zero (hex_x_pos c i)
        rw [card_SnarkV_eq_sum]
        have hh0 : b2n (decide (SnarkV.hub ∈ T)) = 0 := by simp [hhub, b2n]
        have hsc : (∑ c : Fin 3, cMaskCard (fun v => decide (SnarkV.corner c v ∈ T))) = 0 := by
          change (∑ c : Fin 3, cMaskCard (Mc c)) = 0; simp_rw [hc_all0]; simp
        have hsx : (∑ c : Fin 3, ∑ i : Fin b,
            xMaskCard (fun v => decide (SnarkV.block c i v ∈ T))) = 0 := by
          change (∑ c : Fin 3, ∑ i : Fin b, xMaskCard (Mb c i)) = 0; simp_rw [hx_all0]; simp
        rw [hh0, hsc, hsx]; omega

/-- **`3`-Edge-Connectivity (and Connectedness) of `flowSnark b` (`b : ℕ`)**:
every nonempty proper vertex subset `S ⊆ SnarkV b` has `3 ≤ (cutEdges (flowSnark b) S).card`. -/
theorem flowSnark_three_le_cutEdges_of_nonempty_proper
    (b : ℕ) (S : Finset (SnarkV b))
    (hne : S.Nonempty) (hcompl : (Finset.univ \ S).Nonempty) :
    3 ≤ (cutEdges (flowSnark b) S).card := by
  have hsingle_cut : ∀ w : SnarkV b, (cutEdges (flowSnark b) {w}).card = 3 := by
    intro w
    have heq : cutEdges (flowSnark b) {w} = incidentEdges (flowSnark b) w := by
      ext e
      rw [mem_cutEdges_iff, CrossesCut, incidentEdges, Finset.mem_filter]
      simp only [Finset.mem_singleton, Finset.mem_univ, true_and]
      have hloop := flowSnark_loopless b e
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact Or.inr ⟨hloop, rfl⟩
        · exact Or.inl ⟨rfl, hloop.symm⟩
    rw [heq]
    exact card_incidentEdges_of_isLooplessCubic (flowSnark_isLooplessCubic b) w
  by_contra hlt3
  rcases flowSnark_card_le_one_of_cutEdges_le_three b S (by omega) with h1 | h2
  · have hcard1 : S.card = 1 := by
      have hpos := Finset.Nonempty.card_pos hne
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨w, rfl⟩
    have hc3 := hsingle_cut w
    omega
  · have hcard1 : (Finset.univ \ S).card = 1 := by
      have hpos := Finset.Nonempty.card_pos hcompl
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw⟩
    have hcut_eq : cutEdges (flowSnark b) S = cutEdges (flowSnark b) (Finset.univ \ S) := by
      ext e
      simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      tauto
    rw [hcut_eq, hw, hsingle_cut w] at hlt3
    omega

/-- **Cyclic `4`-Edge-Connectivity of `flowSnark b` (`b : ℕ`)**:
every cycle-separating vertex cut `S ⊆ SnarkV b` of `flowSnark b` satisfies
`4 ≤ (cutEdges (flowSnark b) S).card`. -/
theorem flowSnark_isCyclicallyFourEdgeConnected (b : ℕ) :
    IsCyclicallyKEdgeConnected (flowSnark b) 4 := by
  have htwo_of_cycle : ∀ T : Finset (SnarkV b), ContainsCycleIn (flowSnark b) T → 2 ≤ T.card := by
    rintro T ⟨m, hm_nz, v, cEdge, _, hvT, _, hcycle⟩
    have : NeZero m := hm_nz
    have h0_mem : v 0 ∈ T := hvT 0
    have h1_mem : v (0 + 1) ∈ T := hvT (0 + 1)
    have hne : v 0 ≠ v (0 + 1) := by
      rcases hcycle 0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · intro h; exact flowSnark_loopless b (cEdge 0) (hs.trans (h.trans hd.symm))
      · intro h; exact flowSnark_loopless b (cEdge 0) (hs.trans (h.symm.trans hd.symm))
    exact Finset.one_lt_card.mpr ⟨v 0, h0_mem, v (0 + 1), h1_mem, hne⟩
  intro S hcycS hcycSc
  have hS2 := htwo_of_cycle S hcycS
  have hSc2 := htwo_of_cycle (Finset.univ \ S) hcycSc
  by_contra hlt4
  rcases flowSnark_card_le_one_of_cutEdges_le_three b S (by omega) with h1 | h2 <;> omega

end TruthMines.TutteFiveFlowConjecture
