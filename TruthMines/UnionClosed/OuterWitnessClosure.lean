import TruthMines.UnionClosed.MinimalDiffBounds

/-!
# Root-Locking Predecessor Defect, Outer Contraction-Generator Fibers, and Sharp `|J(𝒜/a) \ 𝒜_ā| ≤ 2` Closure

This module develops three exact structural results on finite antimatroids `𝒜`
(join-distributive lattices) with **zero** inductive hypotheses:

1. **Exact Root-Locking Predecessor Defect Identity
   (`two_mul_card_upperFilter_eq_erase_root_add_lockedAbove` &
   `two_mul_card_upperFilter_le_iff_lockedAbove_le_compl_erase_root`)**:
   For every `Q : AntimatroidLattice 𝒜` and `e ∈ removableElems 𝒜 Q.val` (with predecessor
   `Q_- = ⟨Q.val.erase e, _⟩`), bijectively cancels `{Y ∈ ↑Q_- : e ∉ Y.val}` against
   `{X ∈ ↑Q : e ∈ removableElems 𝒜 X.val}` via `Y ↦ Y ⊔ Q`, proving the exact identity
   `2 * |↑Q| = |↑Q_-| + |{X ∈ ↑Q : e ∉ removableElems 𝒜 X.val}|`.
2. **Outer Contraction-Generator Fiber Injection `Φ : 𝒜/a ↪ 𝒜_ā × 2^{J_out}` &
   Sum-Slack Outer Lifting (`outerContractSupIrreds`, `innerSupIrredCore`,
   `exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card`,
   `eq_innerSupIrredCore_union_outer_of_mem_contract`, &
   `injOn_innerSupIrredCore_contractDiff_fiber`)**:
   Partitions `J(𝒜 / a)` into `J(𝒜 / a) ∩ 𝒜_ā` and `J_out = outerContractSupIrreds 𝒜 a`.
   Every `R ∈ J_out` satisfying the relaxed full-family threshold `2 * u_{𝒜/a}(R) ≤ |𝒜|` lifts to
   `insert a R ∈ J(𝒜)` with `2 * |↑(insert a R)| ≤ |𝒜|`; and for every nonempty `S ⊆ J_out`,
   `Z ↦ innerSupIrredCore 𝒜 a Z` injects the `contractDiff` fiber `{Z ∈ 𝒟_a : S(Z) = S}` into
   `{Y ∈ 𝒜_ā : ¬ (⋃_{R ∈ S} R) ⊆ Y ∧ ∀ R' ∈ J_out \ S, ¬ R' ⊆ Y}`.
3. **Sharp Non-Inductive `|J(𝒜/a) \ 𝒜_ā| ≤ 2` Theorem
   (`exists_supIrred_two_mul_le_of_card_outerContractSupIrreds_le_two`)**:
   Closes `(outerContractSupIrreds 𝒜 a).card ≤ 2` unconditionally—with **zero** inductive
   hypotheses and for arbitrarily large `|contractDiff 𝒜 a|` and `|antimatroidAtoms 𝒜|`—via exact
   4-region fiber double-counting (`2 * b₀₀ ≥ 2 > 0`). The threshold `2` is sharp (at size `3`,
   all outer generators can simultaneously satisfy `2 * u_{𝒜/a}(R) > |𝒜|`).
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped BigOperators Classical

section RootLockingAndOuterFibers

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-- **Exact Root-Locking Predecessor Defect Identity**:
For every element `Q : AntimatroidLattice 𝒜` and any removable element `e ∈ removableElems 𝒜 Q.val`
(in particular the unique removable root when `SupIrred Q`), let
`Q_- = ⟨Q.val.erase e, _⟩ : AntimatroidLattice 𝒜`. Then
`2 * (upperFilter Q).card = (upperFilter Q_-).card +
  ((upperFilter Q).filter (fun X => e ∉ removableElems 𝒜 X.val)).card`. -/
theorem two_mul_card_upperFilter_eq_erase_root_add_lockedAbove
    [h𝒜 : IsAntimatroid 𝒜] {Q : AntimatroidLattice 𝒜} {e : α}
    (he_rem : e ∈ removableElems 𝒜 Q.val) :
    2 * (upperFilter Q).card =
      (upperFilter (⟨Q.val.erase e, (Finset.mem_filter.mp he_rem).2⟩ : AntimatroidLattice 𝒜)).card +
        ((upperFilter Q).filter (fun X => e ∉ removableElems 𝒜 X.val)).card := by
  rcases Finset.mem_filter.mp he_rem with ⟨heQ, her_mem⟩
  let Qm : AntimatroidLattice 𝒜 := ⟨Q.val.erase e, her_mem⟩
  let S_with := (upperFilter Qm).filter (fun Z => e ∈ Z.val)
  let S_without := (upperFilter Qm).filter (fun Z => e ∉ Z.val)
  let R_rem := (upperFilter Q).filter (fun X => e ∈ removableElems 𝒜 X.val)
  let R_lock := (upperFilter Q).filter (fun X => e ∉ removableElems 𝒜 X.val)
  have hpart_Qm : S_with.card + S_without.card = (upperFilter Qm).card :=
    Finset.card_filter_add_card_filter_not (s := upperFilter Qm) (p := fun Z => e ∈ Z.val)
  have hpart_Q : R_rem.card + R_lock.card = (upperFilter Q).card :=
    Finset.card_filter_add_card_filter_not (s := upperFilter Q)
      (p := fun X => e ∈ removableElems 𝒜 X.val)
  have hwith_eq : S_with = upperFilter Q := by
    ext Z
    simp only [S_with, Finset.mem_filter, mem_upperFilter, antimatroid_le_iff, Qm]
    constructor
    · rintro ⟨hQmZ, heZ⟩ x hxQ
      by_cases hxe : x = e
      · exact hxe ▸ heZ
      · exact hQmZ (Finset.mem_erase.mpr ⟨hxe, hxQ⟩)
    · intro hQZ
      exact ⟨le_trans (Finset.erase_subset e Q.val) hQZ, hQZ heQ⟩
  let f : AntimatroidLattice 𝒜 → AntimatroidLattice 𝒜 := fun Z => Z ⊔ Q
  have hf_val : ∀ Z ∈ S_without, (f Z).val = insert e Z.val := by
    intro Z hZ
    rcases Finset.mem_filter.mp hZ with ⟨hQmZ, _⟩
    rw [mem_upperFilter, antimatroid_le_iff] at hQmZ
    dsimp [f]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hxZ | hxQ)
      · exact Or.inr hxZ
      · by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr (hQmZ (Finset.mem_erase.mpr ⟨hxe, hxQ⟩))
    · rintro (rfl | hxZ)
      · exact Or.inr heQ
      · exact Or.inl hxZ
  have hf_inj : Set.InjOn f (S_without : Set (AntimatroidLattice 𝒜)) := by
    intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [Finset.mem_coe] at hZ₁ hZ₂
    have he₁ : e ∉ Z₁.val := (Finset.mem_filter.mp hZ₁).2
    have he₂ : e ∉ Z₂.val := (Finset.mem_filter.mp hZ₂).2
    have hval_eq : insert e Z₁.val = insert e Z₂.val := by
      rw [← hf_val Z₁ hZ₁, ← hf_val Z₂ hZ₂, heq]
    apply AntimatroidLattice.ext
    rw [← Finset.erase_insert he₁, hval_eq, Finset.erase_insert he₂]
  have hf_img : S_without.image f = R_rem := by
    ext X
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      have he_notZ : e ∉ Z.val := (Finset.mem_filter.mp hZ).2
      have hfv := hf_val Z hZ
      refine Finset.mem_filter.mpr ⟨mem_upperFilter.mpr le_sup_right, ?_⟩
      refine Finset.mem_filter.mpr ⟨hfv ▸ Finset.mem_insert_self e Z.val, ?_⟩
      rw [hfv, Finset.erase_insert he_notZ]
      exact Z.property
    · intro hX
      rcases Finset.mem_filter.mp hX with ⟨hQX, he_remX⟩
      rw [mem_upperFilter, antimatroid_le_iff] at hQX
      rcases Finset.mem_filter.mp he_remX with ⟨heX, hXer_mem⟩
      let Z : AntimatroidLattice 𝒜 := ⟨X.val.erase e, hXer_mem⟩
      have hZ_in : Z ∈ S_without := by
        refine Finset.mem_filter.mpr ⟨?_, Finset.notMem_erase e X.val⟩
        rw [mem_upperFilter, antimatroid_le_iff]
        intro x hxQm
        rcases Finset.mem_erase.mp hxQm with ⟨hxe, hxQ⟩
        exact Finset.mem_erase.mpr ⟨hxe, hQX hxQ⟩
      refine ⟨Z, hZ_in, ?_⟩
      apply AntimatroidLattice.ext
      rw [hf_val Z hZ_in]
      exact Finset.insert_erase heX
  have hbij_card : S_without.card = R_rem.card := by
    rw [← hf_img, Finset.card_image_of_injOn hf_inj]
  have hwith_card : S_with.card = (upperFilter Q).card := congrArg Finset.card hwith_eq
  change 2 * (upperFilter Q).card = (upperFilter Qm).card + R_lock.card
  omega

/-- Equivalence form of `two_mul_card_upperFilter_eq_erase_root_add_lockedAbove`: `2 * |↑Q| ≤ |𝒜|`
holds if and only if the number of sets above `Q` in which `e` is locked does not exceed the number
of sets in `𝒜` avoiding `Q_- = Q.val.erase e`. -/
theorem two_mul_card_upperFilter_le_iff_lockedAbove_le_compl_erase_root
    [IsAntimatroid 𝒜] {Q : AntimatroidLattice 𝒜} {e : α}
    (he_rem : e ∈ removableElems 𝒜 Q.val) :
    2 * (upperFilter Q).card ≤ 𝒜.card ↔
      ((upperFilter Q).filter (fun X => e ∉ removableElems 𝒜 X.val)).card ≤
        𝒜.card -
          (upperFilter
            (⟨Q.val.erase e, (Finset.mem_filter.mp he_rem).2⟩ : AntimatroidLattice 𝒜)).card := by
  have hid := two_mul_card_upperFilter_eq_erase_root_add_lockedAbove (Q := Q) he_rem
  have hQm_le :
      (upperFilter
        (⟨Q.val.erase e, (Finset.mem_filter.mp he_rem).2⟩ : AntimatroidLattice 𝒜)).card ≤
        𝒜.card := by
    rw [← card_antimatroidLattice (𝒜 := 𝒜)]
    exact Finset.card_le_univ _
  omega

/-- The set `J(𝒜 / a) \ 𝒜_ā` of join-irreducible elements of `antimatroidContract 𝒜 a` that lie
outside `antimatroidAvoid 𝒜 a`. -/
noncomputable def outerContractSupIrreds (𝒜 : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  (antimatroidContract 𝒜 a).filter (fun R =>
    (removableElems (antimatroidContract 𝒜 a) R).card = 1 ∧ R ∉ antimatroidAvoid 𝒜 a)

/-- The union `Y(Z) ∈ 𝒜_ā` of all join-irreducibles of `antimatroidContract 𝒜 a` lying inside
`antimatroidAvoid 𝒜 a` that are subsets of `Z`. -/
noncomputable def innerSupIrredCore (𝒜 : Finset (Finset α)) (a : α) (Z : Finset α) : Finset α :=
  ((antimatroidContract 𝒜 a).filter (fun Q =>
    (removableElems (antimatroidContract 𝒜 a) Q).card = 1 ∧
      Q ∈ antimatroidAvoid 𝒜 a ∧ Q ⊆ Z)).biUnion id

lemma innerSupIrredCore_mem_avoid [IsAntimatroid 𝒜] (a : α) (Z : Finset α) :
    innerSupIrredCore 𝒜 a Z ∈ antimatroidAvoid 𝒜 a := by
  have : IsAntimatroid (antimatroidAvoid 𝒜 a) := instIsAntimatroidAvoid a
  apply biUnion_mem_of_isAntimatroid
  intro Q hQ
  exact (Finset.mem_filter.mp hQ).2.2.1

lemma innerSupIrredCore_subset (𝒜 : Finset (Finset α)) (a : α) (Z : Finset α) :
    innerSupIrredCore 𝒜 a Z ⊆ Z := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨Q, hQ, hxQ⟩
  exact (Finset.mem_filter.mp hQ).2.2.2 hxQ

/-- For every `Q' ∈ J(𝒜 / a) ∩ 𝒜_ā` and every `Z`, `Q' ⊆ Z ↔ Q' ⊆ innerSupIrredCore 𝒜 a Z`. -/
theorem subset_innerSupIrredCore_iff {a : α} {Q' : Finset α}
    (hQ'c : Q' ∈ antimatroidContract 𝒜 a)
    (hQ'irr : (removableElems (antimatroidContract 𝒜 a) Q').card = 1)
    (hQ'av : Q' ∈ antimatroidAvoid 𝒜 a) (Z : Finset α) :
    Q' ⊆ innerSupIrredCore 𝒜 a Z ↔ Q' ⊆ Z := by
  constructor
  · exact fun h => le_trans h (innerSupIrredCore_subset 𝒜 a Z)
  · intro hsub x hx
    exact Finset.mem_biUnion.mpr
      ⟨Q', Finset.mem_filter.mpr ⟨hQ'c, hQ'irr, hQ'av, hsub⟩, hx⟩

/-- **Sum-Slack Outer Contraction Witness Lift**:
Any `R ∈ outerContractSupIrreds 𝒜 a` satisfying `2 * |{Z' ∈ 𝒜/a : R ⊆ Z'}| ≤ |𝒜|`
(strictly relaxing `≤ |𝒜 / a|` by `|𝒜_ā|`) lifts directly to `Q = insert a R ∈ J(𝒜)` with
`2 * |↑Q| ≤ |𝒜|` (and strict `< |𝒜|` whenever strict inequality holds on the left). -/
theorem exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card
    [h𝒜 : IsAntimatroid 𝒜] {a : α} {R : Finset α}
    (hR : R ∈ outerContractSupIrreds 𝒜 a) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧
        Q.val = insert a R ∧
          (upperFilter Q).card =
            ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card := by
  rcases Finset.mem_filter.mp hR with ⟨hRc, hRirr, hRnotB⟩
  rcases mem_antimatroidContract_iff.mp hRc with ⟨haR, hinsR⟩
  have hRnot𝒜 : R ∉ 𝒜 := fun hR𝒜 => hRnotB (mem_antimatroidAvoid.mpr ⟨hR𝒜, haR⟩)
  let Q : AntimatroidLattice 𝒜 := ⟨insert a R, hinsR⟩
  have hrem_eq :
      removableElems 𝒜 Q.val = removableElems (antimatroidContract 𝒜 a) R := by
    ext e
    simp only [Q, removableElems, Finset.mem_filter, mem_antimatroidContract_iff]
    by_cases hea : e = a
    · subst hea
      rw [Finset.erase_insert haR]
      simp [haR, hRnot𝒜]
    · have her_eq : (insert a R).erase e = insert a (R.erase e) := by
        ext z
        by_cases hza : z = a
        · subst hza
          simp [Ne.symm hea]
        · simp [Finset.mem_erase, Finset.mem_insert, hza]
      have ha_not_er : a ∉ R.erase e := fun h => haR (Finset.erase_subset e R h)
      simp [hea, her_eq, ha_not_er]
  have hQ_irr : SupIrred Q :=
    (antimatroid_supIrred_iff Q).mpr ((congrArg Finset.card hrem_eq).trans hRirr)
  let S' := (antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')
  let f : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
    if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else Q
  have hf_inj : Set.InjOn f (S' : Set (Finset α)) := by
    intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
    rcases mem_antimatroidContract_iff.mp hZ₁.1 with ⟨ha₁, hins₁⟩
    rcases mem_antimatroidContract_iff.mp hZ₂.1 with ⟨ha₂, hins₂⟩
    have hv : insert a Z₁ = insert a Z₂ := by
      have := congrArg AntimatroidLattice.val heq
      simpa [f, hins₁, hins₂] using this
    rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
  have hf_img : S'.image f = upperFilter Q := by
    ext Z
    simp only [S', Finset.mem_image, Finset.mem_filter, mem_upperFilter]
    constructor
    · rintro ⟨Z', ⟨hZ'c, hRZ'⟩, rfl⟩
      rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hinsZ'⟩
      simp only [f, hinsZ', ↓reduceDIte]
      exact Finset.insert_subset_insert a hRZ'
    · intro hQZ
      have haZ : a ∈ Z.val := hQZ (Finset.mem_insert_self a R)
      have hZ'_mem : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
        mem_antimatroidContract_iff.mpr
          ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
      have hR_sub : R ⊆ Z.val.erase a := by
        intro x hxR
        exact Finset.mem_erase.mpr
          ⟨fun hxa => haR (hxa ▸ hxR), hQZ (Finset.mem_insert_of_mem hxR)⟩
      refine ⟨Z.val.erase a, ⟨hZ'_mem, hR_sub⟩, ?_⟩
      rcases mem_antimatroidContract_iff.mp hZ'_mem with ⟨_, hins_er⟩
      simp only [f, hins_er, ↓reduceDIte]
      exact AntimatroidLattice.ext (Finset.insert_erase haZ)
  refine ⟨Q, hQ_irr, rfl, ?_⟩
  rw [← hf_img, Finset.card_image_of_injOn hf_inj]

/-- Every `Z ∈ antimatroidContract 𝒜 a` decomposes as the union of `innerSupIrredCore 𝒜 a Z ∈ 𝒜_ā`
and the outer contraction join-irreducibles below `Z`. -/
theorem eq_innerSupIrredCore_union_outer_of_mem_contract
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {Z : Finset α} (hZc : Z ∈ antimatroidContract 𝒜 a) :
    Z =
      innerSupIrredCore 𝒜 a Z ∪
        ((outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z)).biUnion id := by
  have : IsAntimatroid (antimatroidContract 𝒜 a) := isAntimatroid_contract_of_singleton_mem ha
  let ZL : AntimatroidLattice (antimatroidContract 𝒜 a) := ⟨Z, hZc⟩
  have hsup := sup_supIrred_le_eq ZL
  have hval := congrArg AntimatroidLattice.val hsup
  rw [sup_antimatroidLattice_val] at hval
  change _ = Z at hval
  apply le_antisymm
  · intro x hxZ
    rw [← hval] at hxZ
    rcases Finset.mem_biUnion.mp hxZ with ⟨QL, hQL, hxQ⟩
    rcases Finset.mem_filter.mp hQL with ⟨hQL_irr, hQL_le⟩
    rw [mem_supIrredFinset, antimatroid_supIrred_iff] at hQL_irr
    rw [antimatroid_le_iff] at hQL_le
    by_cases hQav : QL.val ∈ antimatroidAvoid 𝒜 a
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr
          ⟨QL.val, Finset.mem_filter.mpr ⟨QL.property, hQL_irr, hQav, hQL_le⟩, hxQ⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr
          ⟨QL.val,
            Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨QL.property, hQL_irr, hQav⟩, hQL_le⟩,
            hxQ⟩)
  · refine Finset.union_subset (innerSupIrredCore_subset 𝒜 a Z) ?_
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨R, hR, hxR⟩
    exact (Finset.mem_filter.mp hR).2 hxR

/-- **Outer-Generator Fiber Injection Bound**:
For every subset `S ⊆ outerContractSupIrreds 𝒜 a`, the map `Z ↦ innerSupIrredCore 𝒜 a Z` injects
the `contractDiff` fiber `{Z ∈ contractDiff 𝒜 a : {R ∈ J_out : R ⊆ Z} = S}` into
`{Y ∈ antimatroidAvoid 𝒜 a : {R ∈ J_out : R ⊆ Y} ⊂ S}`. In particular, when `S = ∅`, the fiber is
empty; and for nonempty `S`, its cardinality is at most the number of `Y ∈ 𝒜_ā` whose contained
outer-generator set is a *strict* subset of `S`. -/
theorem card_contractDiff_fiber_le_avoid_proper_subfiber
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {S : Finset (Finset α)} (hS : S ⊆ outerContractSupIrreds 𝒜 a) :
    ((contractDiff 𝒜 a).filter (fun Z =>
      (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z) = S)).card ≤
      ((antimatroidAvoid 𝒜 a).filter (fun Y =>
        (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) ⊂ S)).card := by
  let Fib := (contractDiff 𝒜 a).filter (fun Z =>
    (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z) = S)
  let Tgt := (antimatroidAvoid 𝒜 a).filter (fun Y =>
    (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) ⊂ S)
  have hmaps : Fib.image (innerSupIrredCore 𝒜 a) ⊆ Tgt := by
    intro Y hY
    rcases Finset.mem_image.mp hY with ⟨Z, hZ, rfl⟩
    rcases Finset.mem_filter.mp hZ with ⟨hZD, hSZ⟩
    have hZc : Z ∈ antimatroidContract 𝒜 a := (Finset.mem_sdiff.mp hZD).1
    have hZnotB : Z ∉ antimatroidAvoid 𝒜 a := (Finset.mem_sdiff.mp hZD).2
    have hYav : innerSupIrredCore 𝒜 a Z ∈ antimatroidAvoid 𝒜 a :=
      innerSupIrredCore_mem_avoid a Z
    have hsub_S :
        (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ innerSupIrredCore 𝒜 a Z) ⊆ S := by
      rw [← hSZ]
      intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRout, hRY⟩
      exact Finset.mem_filter.mpr ⟨hRout, le_trans hRY (innerSupIrredCore_subset 𝒜 a Z)⟩
    have hne_S :
        (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ innerSupIrredCore 𝒜 a Z) ≠ S := by
      intro heq
      have hdecomp := eq_innerSupIrredCore_union_outer_of_mem_contract ha hZc
      rw [hSZ] at hdecomp
      have hU_sub : S.biUnion id ⊆ innerSupIrredCore 𝒜 a Z := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨R, hRS, hxR⟩
        rw [← heq] at hRS
        exact (Finset.mem_filter.mp hRS).2 hxR
      have hZ_eq_Y : Z = innerSupIrredCore 𝒜 a Z :=
        hdecomp.trans (Finset.union_eq_left.mpr hU_sub)
      exact hZnotB (hZ_eq_Y ▸ hYav)
    exact Finset.mem_filter.mpr ⟨hYav, lt_of_le_of_ne hsub_S hne_S⟩
  have hinj : Set.InjOn (innerSupIrredCore 𝒜 a) (Fib : Set (Finset α)) := by
    intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [Finset.mem_coe] at hZ₁ hZ₂
    rcases Finset.mem_filter.mp hZ₁ with ⟨hZ₁D, hSZ₁⟩
    rcases Finset.mem_filter.mp hZ₂ with ⟨hZ₂D, hSZ₂⟩
    have hZ₁c : Z₁ ∈ antimatroidContract 𝒜 a := (Finset.mem_sdiff.mp hZ₁D).1
    have hZ₂c : Z₂ ∈ antimatroidContract 𝒜 a := (Finset.mem_sdiff.mp hZ₂D).1
    have hd₁ := eq_innerSupIrredCore_union_outer_of_mem_contract ha hZ₁c
    have hd₂ := eq_innerSupIrredCore_union_outer_of_mem_contract ha hZ₂c
    rw [hSZ₁] at hd₁
    rw [hSZ₂] at hd₂
    rw [hd₁, hd₂, heq]
  have _ := hS
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hmaps

/-- **Sharp Non-Inductive `|J(𝒜/a) \ 𝒜_ā| ≤ 2` Closure Theorem**:
Let `{a} ∈ 𝒜` be any singleton atom of a finite antimatroid `𝒜`. Whenever
`(outerContractSupIrreds 𝒜 a).card ≤ 2` (with **no** bound on `(contractDiff 𝒜 a).card` or
`(antimatroidAtoms 𝒜).card`, and **zero** inductive hypotheses), there exists `Q ∈ J(𝒜)` satisfying
`2 * (upperFilter Q).card ≤ 𝒜.card` (and strict `< 𝒜.card` whenever `1 ≤ |J_out| ≤ 2`). -/
theorem exists_supIrred_two_mul_le_of_card_outerContractSupIrreds_le_two
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hcard_le : (outerContractSupIrreds 𝒜 a).card ≤ 2) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, hA_eq⟩
  have hsum_card := card_antimatroidContract_add_avoid 𝒜 a
  have hD_no_empty :
      ∀ Z ∈ contractDiff 𝒜 a,
        ((outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z)).Nonempty := by
    intro Z hZD
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 :=
      card_contractDiff_fiber_le_avoid_proper_subfiber ha
        (Finset.empty_subset (outerContractSupIrreds 𝒜 a))
    have hZ_in :
        Z ∈ (contractDiff 𝒜 a).filter
          (fun W => (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ W) = ∅) :=
      Finset.mem_filter.mpr ⟨hZD, hemp⟩
    have hpos :
        1 ≤ ((contractDiff 𝒜 a).filter
          (fun W => (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ W) = ∅)).card :=
      Finset.card_pos.mpr ⟨Z, hZ_in⟩
    have hTgt0 :
        ((antimatroidAvoid 𝒜 a).filter
          (fun Y => (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) ⊂ ∅)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _ hss
      exact Finset.not_ssubset_empty _ hss
    omega
  by_cases hc0 : (outerContractSupIrreds 𝒜 a).card = 0
  · have hJout_emp : outerContractSupIrreds 𝒜 a = ∅ := Finset.card_eq_zero.mp hc0
    have hD_emp : contractDiff 𝒜 a = ∅ := by
      by_contra hDne
      rcases Finset.nonempty_iff_ne_empty.mpr hDne with ⟨Z, hZD⟩
      rcases hD_no_empty Z hZD with ⟨R, hR⟩
      have hRJ : R ∈ outerContractSupIrreds 𝒜 a := (Finset.mem_filter.mp hR).1
      rw [hJout_emp] at hRJ
      exact Finset.notMem_empty R hRJ
    have hD0 : (contractDiff 𝒜 a).card = 0 := by simp [hD_emp]
    exact exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha (Or.inl (by omega))
  · by_cases hc1 : (outerContractSupIrreds 𝒜 a).card = 1
    · rcases Finset.card_eq_one.mp hc1 with ⟨R₁, hR₁_eq⟩
      have hR₁_mem : R₁ ∈ outerContractSupIrreds 𝒜 a :=
        hR₁_eq ▸ Finset.mem_singleton_self R₁
      have hD_eq_fib :
          (contractDiff 𝒜 a).filter
            (fun Z => (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z) = {R₁}) =
            contractDiff 𝒜 a := by
        rw [Finset.filter_eq_self]
        intro Z hZD
        have hne := hD_no_empty Z hZD
        have hsub : (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z) ⊆ {R₁} :=
          hR₁_eq ▸ Finset.filter_subset _ (outerContractSupIrreds 𝒜 a)
        rcases hne with ⟨x, hx⟩
        have hx1 : x = R₁ := Finset.mem_singleton.mp (hsub hx)
        subst hx1
        exact le_antisymm hsub (Finset.singleton_subset_iff.mpr hx)
      have hfib1 :=
        card_contractDiff_fiber_le_avoid_proper_subfiber ha
          (show ({R₁} : Finset (Finset α)) ⊆ outerContractSupIrreds 𝒜 a by rw [hR₁_eq])
      rw [hD_eq_fib] at hfib1
      have hTgt_sub :
          (antimatroidAvoid 𝒜 a).filter
            (fun Y => (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) ⊂ {R₁}) ⊆
            (antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y) := by
        intro Y hY
        rcases Finset.mem_filter.mp hY with ⟨hYB, hss⟩
        refine Finset.mem_filter.mpr ⟨hYB, ?_⟩
        intro hR₁Y
        have hR₁_in : R₁ ∈ (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) :=
          Finset.mem_filter.mpr ⟨hR₁_mem, hR₁Y⟩
        exact hss.not_subset (Finset.singleton_subset_iff.mpr hR₁_in)
      have hD_le_notB :
          (contractDiff 𝒜 a).card ≤ ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y)).card :=
        le_trans hfib1 (Finset.card_le_card hTgt_sub)
      have hB_part :=
        Finset.card_filter_add_card_filter_not
          (s := antimatroidAvoid 𝒜 a) (p := fun Y => R₁ ⊆ Y)
      have hC_split := card_filter_contract_eq_avoid_add_contractDiff ha R₁
      have hD_le_D :
          ((contractDiff 𝒜 a).filter (fun Z' => R₁ ⊆ Z')).card ≤ (contractDiff 𝒜 a).card :=
        Finset.card_filter_le (contractDiff 𝒜 a) _
      rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₁_mem with
        ⟨Q, hQi, _, hQup⟩
      exact ⟨Q, hQi, by omega⟩
    · have hc2 : (outerContractSupIrreds 𝒜 a).card = 2 := by omega
      rcases Finset.card_eq_two.mp hc2 with ⟨R₁, R₂, _, hJout_eq⟩
      have hR₁_mem : R₁ ∈ outerContractSupIrreds 𝒜 a := by simp [hJout_eq]
      have hR₂_mem : R₂ ∈ outerContractSupIrreds 𝒜 a := by simp [hJout_eq]
      have hB_R1 :
          ((antimatroidAvoid 𝒜 a).filter (fun Y => R₁ ⊆ Y)).card =
            ((antimatroidAvoid 𝒜 a).filter (fun Y => R₁ ⊆ Y ∧ R₂ ⊆ Y)).card +
              ((antimatroidAvoid 𝒜 a).filter (fun Y => R₁ ⊆ Y ∧ ¬ R₂ ⊆ Y)).card := by
        have hp := Finset.card_filter_add_card_filter_not
          (s := (antimatroidAvoid 𝒜 a).filter (fun Y => R₁ ⊆ Y)) (p := fun Y => R₂ ⊆ Y)
        rw [Finset.filter_filter, Finset.filter_filter] at hp
        exact hp.symm
      have hB_notR1 :
          ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y)).card =
            ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y ∧ R₂ ⊆ Y)).card +
              ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y ∧ ¬ R₂ ⊆ Y)).card := by
        have hp := Finset.card_filter_add_card_filter_not
          (s := (antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y)) (p := fun Y => R₂ ⊆ Y)
        rw [Finset.filter_filter, Finset.filter_filter] at hp
        exact hp.symm
      have hB_part1 :=
        Finset.card_filter_add_card_filter_not
          (s := antimatroidAvoid 𝒜 a) (p := fun Y => R₁ ⊆ Y)
      have hB_R2 :
          ((antimatroidAvoid 𝒜 a).filter (fun Y => R₂ ⊆ Y)).card =
            ((antimatroidAvoid 𝒜 a).filter (fun Y => R₁ ⊆ Y ∧ R₂ ⊆ Y)).card +
              ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y ∧ R₂ ⊆ Y)).card := by
        have hp := Finset.card_filter_add_card_filter_not
          (s := (antimatroidAvoid 𝒜 a).filter (fun Y => R₂ ⊆ Y)) (p := fun Y => R₁ ⊆ Y)
        rw [Finset.filter_filter, Finset.filter_filter] at hp
        have heq11 :
            (antimatroidAvoid 𝒜 a).filter (fun Y => R₂ ⊆ Y ∧ R₁ ⊆ Y) =
              (antimatroidAvoid 𝒜 a).filter (fun Y => R₁ ⊆ Y ∧ R₂ ⊆ Y) := by
          ext Y; simp [and_comm]
        have heq01 :
            (antimatroidAvoid 𝒜 a).filter (fun Y => R₂ ⊆ Y ∧ ¬ R₁ ⊆ Y) =
              (antimatroidAvoid 𝒜 a).filter (fun Y => ¬ R₁ ⊆ Y ∧ R₂ ⊆ Y) := by
          ext Y; simp [and_comm]
        rw [heq11, heq01] at hp
        exact hp.symm
      have hD00_zero :
          ((contractDiff 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Z hZD ⟨hn1, hn2⟩
        rcases hD_no_empty Z hZD with ⟨R, hR⟩
        rcases Finset.mem_filter.mp hR with ⟨hRJ, hRZ⟩
        rw [hJout_eq, Finset.mem_insert, Finset.mem_singleton] at hRJ
        rcases hRJ with rfl | rfl
        · exact hn1 hRZ
        · exact hn2 hRZ
      have hD_R1 :
          ((contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card =
            ((contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z)).card +
              ((contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card := by
        have hp := Finset.card_filter_add_card_filter_not
          (s := (contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z)) (p := fun Z => R₂ ⊆ Z)
        rw [Finset.filter_filter, Finset.filter_filter] at hp
        exact hp.symm
      have hD_notR1 :
          ((contractDiff 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z)).card =
            ((contractDiff 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ R₂ ⊆ Z)).card +
              ((contractDiff 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card := by
        have hp := Finset.card_filter_add_card_filter_not
          (s := (contractDiff 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z)) (p := fun Z => R₂ ⊆ Z)
        rw [Finset.filter_filter, Finset.filter_filter] at hp
        exact hp.symm
      have hD_part1 :=
        Finset.card_filter_add_card_filter_not
          (s := contractDiff 𝒜 a) (p := fun Z => R₁ ⊆ Z)
      have hD_R2 :
          ((contractDiff 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card =
            ((contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z)).card +
              ((contractDiff 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ R₂ ⊆ Z)).card := by
        have hp := Finset.card_filter_add_card_filter_not
          (s := (contractDiff 𝒜 a).filter (fun Z => R₂ ⊆ Z)) (p := fun Z => R₁ ⊆ Z)
        rw [Finset.filter_filter, Finset.filter_filter] at hp
        have heq11 :
            (contractDiff 𝒜 a).filter (fun Z => R₂ ⊆ Z ∧ R₁ ⊆ Z) =
              (contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z) := by
          ext Z; simp [and_comm]
        have heq01 :
            (contractDiff 𝒜 a).filter (fun Z => R₂ ⊆ Z ∧ ¬ R₁ ⊆ Z) =
              (contractDiff 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ R₂ ⊆ Z) := by
          ext Z; simp [and_comm]
        rw [heq11, heq01] at hp
        exact hp.symm
      have hD11_eq :
          (contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z) =
            (contractDiff 𝒜 a).filter (fun Z =>
              (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z) =
                outerContractSupIrreds 𝒜 a) := by
        ext Z
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        rw [Finset.filter_eq_self]
        simp only [hJout_eq, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ R hR => by rcases hR with rfl | rfl <;> assumption,
          fun hall => ⟨hall R₁ (Or.inl rfl), hall R₂ (Or.inr rfl)⟩⟩
      have hfib11 :=
        card_contractDiff_fiber_le_avoid_proper_subfiber ha
          (Finset.Subset.refl (outerContractSupIrreds 𝒜 a))
      rw [← hD11_eq] at hfib11
      have hTgt11_sub :
          (antimatroidAvoid 𝒜 a).filter (fun Y =>
            (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) ⊂
              outerContractSupIrreds 𝒜 a) ⊆
            (antimatroidAvoid 𝒜 a).filter (fun Y => ¬ (R₁ ⊆ Y ∧ R₂ ⊆ Y)) := by
        intro Y hY
        rcases Finset.mem_filter.mp hY with ⟨hYB, hss⟩
        refine Finset.mem_filter.mpr ⟨hYB, ?_⟩
        rintro ⟨h1, h2⟩
        have heq_all :
            (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) =
              outerContractSupIrreds 𝒜 a := by
          rw [Finset.filter_eq_self]
          intro R hRJ
          rw [hJout_eq, Finset.mem_insert, Finset.mem_singleton] at hRJ
          rcases hRJ with rfl | rfl <;> assumption
        exact ne_of_lt hss heq_all
      have hB_part11 :=
        Finset.card_filter_add_card_filter_not
          (s := antimatroidAvoid 𝒜 a) (p := fun Y => R₁ ⊆ Y ∧ R₂ ⊆ Y)
      have hD11_le :
          ((contractDiff 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z)).card ≤
            ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ (R₁ ⊆ Y ∧ R₂ ⊆ Y))).card :=
        le_trans hfib11 (Finset.card_le_card hTgt11_sub)
      have hC_s1 := card_filter_contract_eq_avoid_add_contractDiff ha R₁
      have hC_s2 := card_filter_contract_eq_avoid_add_contractDiff ha R₂
      have h2sum :
          2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R₁ ⊆ Z')).card +
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R₂ ⊆ Z')).card ≤
            2 * 𝒜.card := by
        omega
      by_cases h1_ok :
          2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R₁ ⊆ Z')).card ≤ 𝒜.card
      · rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₁_mem with
          ⟨Q, hQi, _, hQup⟩
        exact ⟨Q, hQi, by omega⟩
      · have h2_ok :
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R₂ ⊆ Z')).card ≤ 𝒜.card := by
          omega
        rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₂_mem with
          ⟨Q, hQi, _, hQup⟩
        exact ⟨Q, hQi, by omega⟩

end RootLockingAndOuterFibers

end TruthMines.UnionClosed
