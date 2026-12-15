import TruthMines.UnionClosed.AllAtomReduction

/-!
# Outer-Subgenerator Dichotomy and Unique-Root Degree-2 Deletion Covers

This module establishes two sharp structural obstructions on antimatroid extensions and one-point
maximal join-irreducible deletions:

1. **Outer-Subgenerator Dichotomy (`supIrred_super_or_exists_outer_ssubset`,
   `supIrred_contract_or_exists_outerContractSupIrred_ssubset`)**:
   For any inclusion of finite antimatroids `ℬ ⊆ 𝒞` and any join-irreducible `J₀` of `ℬ`
   (`(removableElems ℬ J₀).card = 1`), either `J₀` remains join-irreducible in `𝒞`
   (`(removableElems 𝒞 J₀).card = 1`) or `J₀` strictly contains an outer join-irreducible
   `R ∈ J(𝒞) \ ℬ` (`R ⊂ J₀`, forcing strict filter separation `u_𝒞(J₀) < u_𝒞(R)`).
2. **Unique-Root Degree-2 Deletion Cover & Companion Witness Theorem
   (`isAntimatroid_erase_maximalSupIrred`,
   `counterexample_erase_maximalSupIrred_cover_root_and_companion`)**:
   Sharpens `counterexample_erase_maximalSupIrred_cover_obstruction`: in any hypothetical
   counterexample `𝒜`, for every `R ∈ maximalSupIrreds 𝒜` with unique removable root `r`
   (`removableElems 𝒜 R.val = {r}`), every half-frequent join-irreducible `Q'` of `𝒜.erase R.val`
   has `Q' = insert e R.val` (`e ∉ R.val`) with **exact** removable pair
   `removableElems 𝒜 Q' = {e, r}`, `insert e (R.val.erase r) ∈ 𝒜`, and a companion join-irreducible
   `P : AntimatroidLattice 𝒜` (`SupIrred P`) such that `e ∈ P.val`, `r ∉ P.val`,
   `(R ⊔ P).val = insert e R.val`, and `2 * (upperFilter (R ⊔ P)).card ≤ 𝒜.card - 1`.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section OuterSubgeneratorAndRootCompanion

variable {α : Type*}

/-- **Outer-Subgenerator Dichotomy**:
For any inclusion of finite antimatroids `ℬ ⊆ 𝒞` and any join-irreducible `J₀ ∈ ℬ`
(`(removableElems ℬ J₀).card = 1`), either `J₀` remains join-irreducible in `𝒞`
(`(removableElems 𝒞 J₀).card = 1`) or `J₀` strictly contains an outer join-irreducible `R ∈ 𝒞 \ ℬ`
with `(removableElems 𝒞 R).card = 1` and `R ⊂ J₀`. -/
theorem supIrred_super_or_exists_outer_ssubset
    {ℬ 𝒞 : Finset (Finset α)} [hℬ : IsAntimatroid ℬ] [h𝒞 : IsAntimatroid 𝒞]
    (hsub : ℬ ⊆ 𝒞) {J₀ : Finset α} (hJ₀ : J₀ ∈ ℬ)
    (hJ₀_irr : (removableElems ℬ J₀).card = 1) :
    (removableElems 𝒞 J₀).card = 1 ∨
      ∃ R ∈ 𝒞, (removableElems 𝒞 R).card = 1 ∧ R ∉ ℬ ∧ R ⊂ J₀ := by
  by_cases h1 : (removableElems 𝒞 J₀).card = 1
  · exact Or.inl h1
  · refine Or.inr ?_
    let J₀B : AntimatroidLattice ℬ := ⟨J₀, hJ₀⟩
    let J₀C : AntimatroidLattice 𝒞 := ⟨J₀, hsub hJ₀⟩
    have hJ₀B_irr : SupIrred J₀B := (antimatroid_supIrred_iff J₀B).mpr hJ₀_irr
    have hJ₀C_not : ¬ SupIrred J₀C := fun h => h1 ((antimatroid_supIrred_iff J₀C).mp h)
    let S : Finset (AntimatroidLattice 𝒞) :=
      (supIrredFinset (AntimatroidLattice 𝒞)).filter (fun W => W ≤ J₀C)
    have hsupC : S.sup id = J₀C := sup_supIrred_le_eq J₀C
    have hunionC : S.biUnion AntimatroidLattice.val = J₀ := by
      have hv := congrArg AntimatroidLattice.val hsupC
      rw [sup_antimatroidLattice_val] at hv
      simpa using hv
    by_contra hno
    push Not at hno
    have hall_in_B : ∀ W ∈ S, W.val ∈ ℬ := by
      intro W hWS
      rcases Finset.mem_filter.mp hWS with ⟨hW_si, hW_le⟩
      have hW_irrC : (removableElems 𝒞 W.val).card = 1 :=
        (antimatroid_supIrred_iff W).mp ((mem_supIrredFinset).mp hW_si)
      have hW_ne : W.val ≠ J₀ := by
        intro hEq
        have hWEq : W = J₀C := AntimatroidLattice.ext hEq
        exact hJ₀C_not (hWEq ▸ (mem_supIrredFinset).mp hW_si)
      have hW_ss : W.val ⊂ J₀ := lt_of_le_of_ne hW_le hW_ne
      by_contra hnotB
      exact hno W.val W.property hW_irrC hnotB hW_ss
    let SB : Finset (AntimatroidLattice ℬ) :=
      (Finset.univ : Finset (AntimatroidLattice ℬ)).filter
        (fun Z => Z.val ∈ S.image AntimatroidLattice.val)
    have hSB_lt : ∀ Z ∈ SB, Z < J₀B := by
      intro Z hZ
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hZ).2 with ⟨W, hWS, hWZ⟩
      rcases Finset.mem_filter.mp hWS with ⟨hW_si, hW_le⟩
      have hW_ne : W.val ≠ J₀ := by
        intro hEq
        have hWEq : W = J₀C := AntimatroidLattice.ext hEq
        exact hJ₀C_not (hWEq ▸ (mem_supIrredFinset).mp hW_si)
      exact (antimatroid_lt_iff).mpr (lt_of_le_of_ne (hWZ ▸ hW_le) (hWZ ▸ hW_ne))
    have hsupB_lt : SB.sup id < J₀B := sup_lt_of_supIrred hJ₀B_irr SB hSB_lt
    have hSB_union : SB.biUnion AntimatroidLattice.val = S.biUnion AntimatroidLattice.val := by
      ext x
      simp only [SB, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨Z, ⟨W, hWS, hWZ⟩, hxZ⟩
        exact ⟨W, hWS, hWZ ▸ hxZ⟩
      · rintro ⟨W, hWS, hxW⟩
        exact ⟨⟨W.val, hall_in_B W hWS⟩, ⟨W, hWS, rfl⟩, hxW⟩
    have hsupB_val : (SB.sup id).val = J₀ := by
      rw [sup_antimatroidLattice_val]
      simpa [hSB_union] using hunionC
    exact (ne_of_lt hsupB_lt) (AntimatroidLattice.ext hsupB_val)

/-- Fixed-atom specialization of the Outer-Subgenerator Dichotomy:
every `J₀ ∈ J(antimatroidAvoid 𝒜 a)` either remains join-irreducible in `antimatroidContract 𝒜 a`
or strictly contains an outer generator `R ∈ outerContractSupIrreds 𝒜 a` with strict filter
inequality `u_{𝒜/a}(J₀) < u_{𝒜/a}(R)`. -/
theorem supIrred_contract_or_exists_outerContractSupIrred_ssubset
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a)) (hJ₀_irr : SupIrred J₀) :
    (removableElems (antimatroidContract 𝒜 a) J₀.val).card = 1 ∨
      ∃ R ∈ outerContractSupIrreds 𝒜 a,
        R ⊂ J₀.val ∧
          ((antimatroidContract 𝒜 a).filter (fun Z => J₀.val ⊆ Z)).card <
            ((antimatroidContract 𝒜 a).filter (fun Z => R ⊆ Z)).card := by
  have : IsAntimatroid (antimatroidAvoid 𝒜 a) := instIsAntimatroidAvoid a
  have : IsAntimatroid (antimatroidContract 𝒜 a) := isAntimatroid_contract_of_singleton_mem ha
  have hJ₀_rem : (removableElems (antimatroidAvoid 𝒜 a) J₀.val).card = 1 :=
    (antimatroid_supIrred_iff J₀).mp hJ₀_irr
  rcases supIrred_super_or_exists_outer_ssubset (antimatroidAvoid_subset_contract ha)
      J₀.property hJ₀_rem with h1 | ⟨R, hRc, hRirr, hRnotB, hRss⟩
  · exact Or.inl h1
  · refine Or.inr ⟨R, Finset.mem_filter.mpr ⟨hRc, hRirr, hRnotB⟩, hRss, ?_⟩
    apply Finset.card_lt_card
    refine lt_of_le_of_ne ?_ ?_
    · intro Z hZ
      rcases Finset.mem_filter.mp hZ with ⟨hZc, hJ₀Z⟩
      exact Finset.mem_filter.mpr ⟨hZc, le_trans (le_of_lt hRss) hJ₀Z⟩
    · intro hEq
      have hRin : R ∈ (antimatroidContract 𝒜 a).filter (fun Z => R ⊆ Z) :=
        Finset.mem_filter.mpr ⟨hRc, Finset.Subset.refl R⟩
      rw [← hEq] at hRin
      exact not_le_of_gt hRss (Finset.mem_filter.mp hRin).2

/-- One-point deletion of any `R ∈ maximalSupIrreds 𝒜` (`2 ≤ 𝒜.card`) preserves the antimatroid
axioms (`IsAntimatroid (𝒜.erase R.val)`). -/
theorem isAntimatroid_erase_maximalSupIrred
    {𝒜 : Finset (Finset α)} [h𝒜 : IsAntimatroid 𝒜]
    {R : AntimatroidLattice 𝒜} (hRmax : R ∈ maximalSupIrreds 𝒜) :
    IsAntimatroid (𝒜.erase R.val) := by
  rcases Finset.mem_filter.mp hRmax with ⟨_, hR_irr, hR_max⟩
  let ℬ₀ : Finset (Finset α) := {∅}
  have hℬ₀ : IsAntimatroid ℬ₀ :=
    { empty_mem := Finset.mem_singleton_self ∅
      union_mem := by
        intro X Y hX hY
        rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY, Finset.empty_union]
        exact Finset.mem_singleton_self ∅
      accessible := by
        intro X hX hne
        rw [Finset.mem_singleton.mp hX] at hne
        exact False.elim (Finset.not_nonempty_empty hne) }
  have hsub₀ : ℬ₀ ⊆ 𝒜 := by
    intro X hX
    rw [Finset.mem_singleton.mp hX]
    exact h𝒜.empty_mem
  have hR_rem1 : (removableElems 𝒜 R.val).card = 1 :=
    (antimatroid_supIrred_iff R).mp hR_irr
  have hR_not0 : R.val ∉ ℬ₀ := by
    intro h0
    have hbot : R = ⊥ := AntimatroidLattice.ext (Finset.mem_singleton.mp h0)
    exact hR_irr.1 (hbot ▸ isBot_bot.isMin)
  have hmax_sdiff :
      ∀ W ∈ 𝒜, (removableElems 𝒜 W).card = 1 → W ∉ ℬ₀ → ¬ R.val ⊂ W := by
    intro W hW𝒜 hW_rem1 _ hss
    let WL : AntimatroidLattice 𝒜 := ⟨W, hW𝒜⟩
    have hWL_irr : SupIrred WL := (antimatroid_supIrred_iff WL).mpr hW_rem1
    exact hR_max WL hWL_irr ((antimatroid_lt_iff).mpr hss)
  exact @isAntimatroid_erase_of_maximal_supIrred_sdiff α ℬ₀ 𝒜 hℬ₀ h𝒜
    hsub₀ R.val R.property hR_rem1 hR_not0 hmax_sdiff

/-- **Unique-Root Degree-2 Deletion Cover & Companion Witness Theorem**:
In any counterexample `𝒜` (`∀ Q ∈ J(𝒜), |𝒜| < 2 * |↑Q|`), for every `R ∈ maximalSupIrreds 𝒜` with
unique removable root `r` (`removableElems 𝒜 R.val = {r}`) and every half-frequent join-irreducible
`Q'` of `𝒜.erase R.val`, there exist `e ∉ R.val` and a companion `P : AntimatroidLattice 𝒜` such
that `Q' = insert e R.val`, `removableElems 𝒜 Q' = {e, r}`, `insert e (R.val.erase r) ∈ 𝒜`,
`SupIrred P`, `e ∈ P.val`, `r ∉ P.val`, `(R ⊔ P).val = Q'`, and
`2 * (upperFilter (R ⊔ P)).card ≤ 𝒜.card - 1`. -/
theorem counterexample_erase_maximalSupIrred_cover_root_and_companion
    {𝒜 : Finset (Finset α)} [h𝒜 : IsAntimatroid 𝒜]
    (hfail : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card)
    {R : AntimatroidLattice 𝒜} (hRmax : R ∈ maximalSupIrreds 𝒜)
    {r : α} (hr_root : removableElems 𝒜 R.val = ({r} : Finset α))
    {Q' : Finset α} (hQ'er : Q' ∈ 𝒜.erase R.val)
    (hQ'irr_er : (removableElems (𝒜.erase R.val) Q').card = 1)
    (hQ'half_er :
      2 * ((𝒜.erase R.val).filter (fun Z => Q' ⊆ Z)).card ≤ (𝒜.erase R.val).card) :
    ∃ e ∉ R.val,
      Q' = insert e R.val ∧
        removableElems 𝒜 Q' = ({e, r} : Finset α) ∧
          insert e (R.val.erase r) ∈ 𝒜 ∧
            ∃ P : AntimatroidLattice 𝒜,
              SupIrred P ∧
                e ∈ P.val ∧
                  r ∉ P.val ∧
                    P.val ⊆ insert e (R.val.erase r) ∧
                      (R ⊔ P).val = Q' ∧
                        2 * (upperFilter (R ⊔ P)).card ≤ 𝒜.card - 1 := by
  rcases counterexample_erase_maximalSupIrred_cover_obstruction
      hfail hRmax hQ'er hQ'irr_er hQ'half_er with
    ⟨hrem2, ⟨e, he_notR, hQ'_ins⟩, hQ'_half⟩
  have hQ'𝒜 : Q' ∈ 𝒜 := (Finset.mem_erase.mp hQ'er).2
  have hr_in_remR : r ∈ removableElems 𝒜 R.val := by
    rw [hr_root]
    exact Finset.mem_singleton_self r
  rcases Finset.mem_filter.mp hr_in_remR with ⟨hrR, hR_er_mem⟩
  have hre : r ≠ e := fun hEq => he_notR (hEq ▸ hrR)
  have he_remQ' : e ∈ removableElems 𝒜 Q' := by
    refine Finset.mem_filter.mpr ⟨hQ'_ins ▸ Finset.mem_insert_self e R.val, ?_⟩
    rw [hQ'_ins, Finset.erase_insert he_notR]
    exact R.property
  rcases Finset.card_eq_one.mp hQ'irr_er with ⟨x, hx_eq⟩
  have hx_in_er : x ∈ removableElems (𝒜.erase R.val) Q' := by
    rw [hx_eq]
    exact Finset.mem_singleton_self x
  rcases Finset.mem_filter.mp hx_in_er with ⟨hxQ', hWx_er⟩
  have hWx_ne_R : Q'.erase x ≠ R.val := (Finset.mem_erase.mp hWx_er).1
  have hWx_𝒜 : Q'.erase x ∈ 𝒜 := (Finset.mem_erase.mp hWx_er).2
  have hxe : x ≠ e := by
    intro hEq
    apply hWx_ne_R
    rw [hEq, hQ'_ins, Finset.erase_insert he_notR]
  have hxR : x ∈ R.val := by
    have hxin : x ∈ insert e R.val := hQ'_ins ▸ hxQ'
    rcases Finset.mem_insert.mp hxin with hEq | hxR'
    · exact False.elim (hxe hEq)
    · exact hxR'
  have hxr : x = r := by
    by_contra hne_xr
    have h𝒜' : IsAntimatroid (𝒜.erase R.val) := isAntimatroid_erase_maximalSupIrred hRmax
    have hRminus_ne_R : R.val.erase r ≠ R.val := by
      intro hEq
      have hrin : r ∈ R.val.erase r := hEq.symm ▸ hrR
      exact (Finset.notMem_erase r R.val) hrin
    have hRminus_er : R.val.erase r ∈ 𝒜.erase R.val :=
      Finset.mem_erase.mpr ⟨hRminus_ne_R, hR_er_mem⟩
    let Q'L : AntimatroidLattice (𝒜.erase R.val) := ⟨Q', hQ'er⟩
    let WL : AntimatroidLattice (𝒜.erase R.val) := ⟨Q'.erase x, hWx_er⟩
    let R_L : AntimatroidLattice (𝒜.erase R.val) := ⟨R.val.erase r, hRminus_er⟩
    have hQ'L_irr : SupIrred Q'L :=
      (@antimatroid_supIrred_iff α (𝒜.erase R.val) h𝒜' Q'L).mpr hQ'irr_er
    have hunion_eq : (Q'.erase x) ∪ (R.val.erase r) = Q' := by
      apply le_antisymm
      · exact Finset.union_subset (Finset.erase_subset x Q')
          (le_trans (Finset.erase_subset r R.val)
            (hQ'_ins ▸ Finset.subset_insert e R.val))
      · intro z hz
        by_cases hzx : z = x
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx ▸ hne_xr, hzx ▸ hxR⟩)
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hz⟩)
    have hsup_eq : WL ⊔ R_L = Q'L := AntimatroidLattice.ext hunion_eq
    rcases hQ'L_irr.2 hsup_eq with hEqW | hEqR
    · have hvalW : Q'.erase x = Q' := congrArg AntimatroidLattice.val hEqW
      have hxinW : x ∈ Q'.erase x := hvalW.symm ▸ hxQ'
      exact (Finset.notMem_erase x Q') hxinW
    · have hvalR : R.val.erase r = Q' := congrArg AntimatroidLattice.val hEqR
      have heinQ' : e ∈ Q' := hQ'_ins ▸ Finset.mem_insert_self e R.val
      have heinR : e ∈ R.val.erase r := hvalR.symm ▸ heinQ'
      exact he_notR (Finset.erase_subset r R.val heinR)
  have hr_remQ' : r ∈ removableElems 𝒜 Q' :=
    hxr ▸ Finset.mem_filter.mpr ⟨hxQ', hWx_𝒜⟩
  have hpair_sub : ({e, r} : Finset α) ⊆ removableElems 𝒜 Q' := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzr
    · exact he_remQ'
    · rw [Finset.mem_singleton.mp hzr]
      exact hr_remQ'
  have hpair_card : ({e, r} : Finset α).card = 2 := by
    rw [Finset.card_pair hre.symm]
  have hrem_eq : removableElems 𝒜 Q' = ({e, r} : Finset α) :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm
  have hins_Rminus_eq : Q'.erase r = insert e (R.val.erase r) := by
    rw [hQ'_ins]
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hzr, rfl | hzR⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hzr, hzR⟩
    · rintro (rfl | ⟨hzr, hzR⟩)
      · exact ⟨hre.symm, Or.inl rfl⟩
      · exact ⟨hzr, Or.inr hzR⟩
  have hins_Rminus_𝒜 : insert e (R.val.erase r) ∈ 𝒜 := by
    rw [← hins_Rminus_eq]
    exact (Finset.mem_filter.mp hr_remQ').2
  let cands : Finset (Finset α) :=
    𝒜.filter (fun Y => Y ⊆ insert e (R.val.erase r) ∧ e ∈ Y)
  have hcands_ne : cands.Nonempty :=
    ⟨insert e (R.val.erase r),
      Finset.mem_filter.mpr ⟨hins_Rminus_𝒜, Finset.Subset.refl _, Finset.mem_insert_self _ _⟩⟩
  rcases Finset.exists_min_image cands Finset.card hcands_ne with ⟨M, hMc, hMmin⟩
  rcases Finset.mem_filter.mp hMc with ⟨hM𝒜, hMsub, heM⟩
  have hM_minimal : ∀ Y ∈ 𝒜, Y ⊂ M → e ∉ Y := by
    intro Y hY𝒜 hYM heY
    have hYc : Y ∈ cands :=
      Finset.mem_filter.mpr ⟨hY𝒜, le_trans (le_of_lt hYM) hMsub, heY⟩
    exact Nat.not_lt.mpr (hMmin Y hYc) (Finset.card_lt_card hYM)
  have hP_irr : SupIrred (⟨M, hM𝒜⟩ : AntimatroidLattice 𝒜) :=
    (supIrred_of_minimal_containing hM𝒜 heM hM_minimal).2
  let P : AntimatroidLattice 𝒜 := ⟨M, hM𝒜⟩
  have hr_notP : r ∉ P.val := by
    intro hrP
    rcases Finset.mem_insert.mp (hMsub hrP) with hEq | hr_er
    · exact hre hEq
    · exact (Finset.notMem_erase r R.val) hr_er
  have hRP_eq : (R ⊔ P).val = Q' := by
    change R.val ∪ M = Q'
    rw [hQ'_ins]
    apply le_antisymm
    · refine Finset.union_subset (Finset.subset_insert e R.val) ?_
      exact le_trans hMsub
        (Finset.insert_subset_insert e (Finset.erase_subset r R.val))
    · refine Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ heM, Finset.subset_union_left⟩
  have hup_RP :
      (upperFilter (R ⊔ P)).card = (𝒜.filter (fun Z => Q' ⊆ Z)).card := by
    let g : AntimatroidLattice 𝒜 → Finset α := AntimatroidLattice.val
    have hg_inj : Set.InjOn g ((upperFilter (R ⊔ P)) : Set _) :=
      fun _ _ _ _ h => AntimatroidLattice.ext h
    have hg_img :
        (upperFilter (R ⊔ P)).image g = 𝒜.filter (fun Z => Q' ⊆ Z) := by
      ext Z
      simp only [g, Finset.mem_image, mem_upperFilter, antimatroid_le_iff, hRP_eq, Finset.mem_filter]
      exact ⟨fun ⟨W, hW, hWZ⟩ => hWZ ▸ ⟨W.property, hW⟩,
        fun ⟨hZ, hQ'Z⟩ => ⟨⟨Z, hZ⟩, hQ'Z, rfl⟩⟩
    rw [← hg_img, Finset.card_image_of_injOn hg_inj]
  refine ⟨e, he_notR, hQ'_ins, hrem_eq, hins_Rminus_𝒜, P, hP_irr, heM, hr_notP, hMsub, hRP_eq, ?_⟩
  omega

end OuterSubgeneratorAndRootCompanion

end TruthMines.UnionClosed
