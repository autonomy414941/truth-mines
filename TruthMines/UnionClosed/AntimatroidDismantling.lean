import TruthMines.UnionClosed.WitnessBounds

/-!
# One-Point Antimatroid Dismantling, Join-Irreducible Restriction, and Predecessor Doubling

This module establishes two foundational structural tools on finite antimatroids `𝒜`
(join-distributive lattices):

1. **Join-Irreducible Restriction & One-Point Antimatroid Dismantling
   (`supIrred_sub_of_supIrred_super`, `exists_supIrred_notMem_of_not_subset`,
   `isAntimatroid_erase_of_maximal_supIrred_sdiff`, & `exists_antimatroid_dismantling_step`)**:
   - Every join-irreducible of a super-antimatroid `𝒞` that lies in a sub-antimatroid `ℬ ⊆ 𝒞`
     remains join-irreducible in `ℬ` (`J(𝒞) ∩ ℬ ⊆ J(ℬ)`).
   - Whenever `ℬ ⊆ 𝒞` are finite antimatroids with `¬ 𝒞 ⊆ ℬ`, `J(𝒞) \ ℬ` is nonempty, and deleting
     any inclusion-maximal element `R*` of `J(𝒞) \ ℬ` from `𝒞` yields a finite antimatroid
     `𝒞.erase R*` containing `ℬ` of cardinality `|𝒞| - 1` (resolving every antimatroid extension
     `ℬ ⊂ 𝒞` into an exact step-by-step chain of single-set antimatroid extensions).
2. **Universal Predecessor Doubling Injection & Atom Boolean-Factor Equality Characterization
   (`card_upperFilter_erase_root_le_two_mul`, `two_mul_card_upperFilter_atom_ge`, &
   `two_mul_card_upperFilter_atom_eq_iff_contract_eq_avoid`)**:
   - For every join-irreducible `Q ∈ J(𝒜)` with unique removable element `e ∈ removableElems 𝒜 Q.val`
     and unique lower cover `Q_- = Q.val.erase e ∈ 𝒜`, `Z ↦ Z ⊔ Q` (`Z.val ↦ insert e Z.val`)
     injects `{Z ∈ ↑Q_- : e ∉ Z.val}` into `↑Q`, proving `|↑Q_-| ≤ 2 * |↑Q|` universally.
   - Specializing to any singleton atom `{a} ∈ 𝒜` (`Q_- = ∅`), recovers `|𝒜| ≤ 2 * |↑{a}|` and
     proves `2 * |↑{a}| = |𝒜| ↔ antimatroidContract 𝒜 a = antimatroidAvoid 𝒜 a`
     (`contractDiff 𝒜 a = ∅`, i.e., `𝒜` splits as a Boolean direct product with `{∅, {a}}`).
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section DismantlingAndPredecessorDoubling

variable {α : Type*}

/-- If `ℬ ⊆ 𝒞` are finite antimatroids and `R ∈ ℬ` is join-irreducible in `𝒞`
(`(removableElems 𝒞 R).card = 1`), then `R` is also join-irreducible in `ℬ`
(`J(𝒞) ∩ ℬ ⊆ J(ℬ)`). -/
theorem supIrred_sub_of_supIrred_super {ℬ 𝒞 : Finset (Finset α)}
    [hℬ : IsAntimatroid ℬ] {R : Finset α}
    (hsub : ℬ ⊆ 𝒞) (hRℬ : R ∈ ℬ) (hR_irr : (removableElems 𝒞 R).card = 1) :
    (removableElems ℬ R).card = 1 := by
  have hR_ne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hR_irr
    simp [removableElems] at hR_irr
  rcases hℬ.accessible hRℬ hR_ne with ⟨e, heR, herℬ⟩
  have hrem_sub : removableElems ℬ R ⊆ removableElems 𝒞 R := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxR, hxrℬ⟩
    exact Finset.mem_filter.mpr ⟨hxR, hsub hxrℬ⟩
  have hpos : 1 ≤ (removableElems ℬ R).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heR, herℬ⟩⟩
  have hle : (removableElems ℬ R).card ≤ 1 :=
    hR_irr ▸ Finset.card_le_card hrem_sub
  omega

/-- If `𝒞` is a finite antimatroid and `ℬ` is union-closed with `∅ ∈ ℬ` and `¬ 𝒞 ⊆ ℬ`, then
`𝒞 \ ℬ` contains a join-irreducible of `𝒞` (specifically, any minimum-cardinality element of
`𝒞 \ ℬ`). -/
theorem exists_supIrred_notMem_of_not_subset {ℬ 𝒞 : Finset (Finset α)}
    [h𝒞 : IsAntimatroid 𝒞]
    (hempℬ : ∅ ∈ ℬ)
    (hunionℬ : ∀ ⦃X Y : Finset α⦄, X ∈ ℬ → Y ∈ ℬ → X ∪ Y ∈ ℬ)
    (hnot : ¬ 𝒞 ⊆ ℬ) :
    ∃ R ∈ 𝒞, (removableElems 𝒞 R).card = 1 ∧ R ∉ ℬ := by
  have hsdiff_ne : (𝒞 \ ℬ).Nonempty := Finset.sdiff_nonempty.mpr hnot
  rcases Finset.exists_min_image (𝒞 \ ℬ) Finset.card hsdiff_ne with ⟨M, hM_sd, hM_min⟩
  rcases Finset.mem_sdiff.mp hM_sd with ⟨hM𝒞, hM_notℬ⟩
  have hM_ne : M.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hM_notℬ (h0 ▸ hempℬ)
  rcases h𝒞.accessible hM𝒞 hM_ne with ⟨e₁, he₁M, her₁⟩
  refine ⟨M, hM𝒞, ?_, hM_notℬ⟩
  rw [Finset.card_eq_one]
  refine ⟨e₁, ?_⟩
  ext e₂
  simp only [Finset.mem_singleton]
  constructor
  · intro he₂_rem
    by_contra hne
    rcases Finset.mem_filter.mp he₂_rem with ⟨he₂M, her₂⟩
    have h₁_inℬ : M.erase e₁ ∈ ℬ := by
      by_contra h₁_not
      have h₁_sd : M.erase e₁ ∈ 𝒞 \ ℬ := Finset.mem_sdiff.mpr ⟨her₁, h₁_not⟩
      exact not_lt_of_ge (hM_min (M.erase e₁) h₁_sd) (Finset.card_erase_lt_of_mem he₁M)
    have h₂_inℬ : M.erase e₂ ∈ ℬ := by
      by_contra h₂_not
      have h₂_sd : M.erase e₂ ∈ 𝒞 \ ℬ := Finset.mem_sdiff.mpr ⟨her₂, h₂_not⟩
      exact not_lt_of_ge (hM_min (M.erase e₂) h₂_sd) (Finset.card_erase_lt_of_mem he₂M)
    have hu_eq : M.erase e₁ ∪ M.erase e₂ = M := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨_, hzM⟩ | ⟨_, hzM⟩) <;> exact hzM
      · intro hzM
        by_cases hz₁ : z = e₁
        · subst hz₁
          exact Or.inr ⟨Ne.symm hne, hzM⟩
        · exact Or.inl ⟨hz₁, hzM⟩
    exact hM_notℬ (hu_eq ▸ hunionℬ h₁_inℬ h₂_inℬ)
  · rintro rfl
    exact Finset.mem_filter.mpr ⟨he₁M, her₁⟩

/-- **One-Point Antimatroid Dismantling Theorem**:
Let `ℬ ⊆ 𝒞` be finite antimatroids and let `R* ∈ 𝒞 \ ℬ` be an inclusion-maximal element of
`J(𝒞) \ ℬ` (`(removableElems 𝒞 R*).card = 1`, `R* ∉ ℬ`, and no join-irreducible of `𝒞` outside `ℬ`
strictly contains `R*`). Then `𝒞.erase R*` is a finite antimatroid containing `ℬ`. -/
theorem isAntimatroid_erase_of_maximal_supIrred_sdiff {ℬ 𝒞 : Finset (Finset α)}
    [hℬ : IsAntimatroid ℬ] [h𝒞 : IsAntimatroid 𝒞]
    (hsub : ℬ ⊆ 𝒞) {R : Finset α}
    (hR𝒞 : R ∈ 𝒞) (hR_irr : (removableElems 𝒞 R).card = 1) (hR_notℬ : R ∉ ℬ)
    (hR_max : ∀ W ∈ 𝒞, (removableElems 𝒞 W).card = 1 → W ∉ ℬ → ¬ R ⊂ W) :
    IsAntimatroid (𝒞.erase R) where
  empty_mem := Finset.mem_erase.mpr ⟨fun h0 => hR_notℬ (h0 ▸ hℬ.empty_mem), h𝒞.empty_mem⟩
  union_mem := by
    intro X Y hX hY
    rcases Finset.mem_erase.mp hX with ⟨hXR, hX𝒞⟩
    rcases Finset.mem_erase.mp hY with ⟨hYR, hY𝒞⟩
    rw [Finset.mem_erase]
    refine ⟨?_, h𝒞.union_mem hX𝒞 hY𝒞⟩
    intro hu_eq
    have hR_sup : SupIrred (⟨R, hR𝒞⟩ : AntimatroidLattice 𝒞) :=
      (antimatroid_supIrred_iff ⟨R, hR𝒞⟩).mpr hR_irr
    let XL : AntimatroidLattice 𝒞 := ⟨X, hX𝒞⟩
    let YL : AntimatroidLattice 𝒞 := ⟨Y, hY𝒞⟩
    have hsupL : XL ⊔ YL = ⟨R, hR𝒞⟩ := AntimatroidLattice.ext hu_eq
    rcases hR_sup.2 hsupL with hXL | hYL
    · exact hXR (congrArg AntimatroidLattice.val hXL)
    · exact hYR (congrArg AntimatroidLattice.val hYL)
  accessible := by
    intro Y hY hYne
    rcases Finset.mem_erase.mp hY with ⟨hYR, hY𝒞⟩
    rcases h𝒞.accessible hY𝒞 hYne with ⟨e₁, he₁Y, her₁⟩
    by_cases h_eq₁ : Y.erase e₁ = R
    · by_cases hcard1 : (removableElems 𝒞 Y).card = 1
      · by_cases hYℬ : Y ∈ ℬ
        · rcases hℬ.accessible hYℬ hYne with ⟨f, hfY, hfrℬ⟩
          have he₁_mem : e₁ ∈ removableElems 𝒞 Y := Finset.mem_filter.mpr ⟨he₁Y, her₁⟩
          have hf_mem : f ∈ removableElems 𝒞 Y := Finset.mem_filter.mpr ⟨hfY, hsub hfrℬ⟩
          have hfeq : f = e₁ :=
            Finset.card_le_one.mp (le_of_eq hcard1) f hf_mem e₁ he₁_mem
          exact False.elim (hR_notℬ (h_eq₁ ▸ hfeq ▸ hfrℬ))
        · have hR_ss_Y : R ⊂ Y := by
            rw [← h_eq₁]
            exact Finset.erase_ssubset he₁Y
          exact False.elim (hR_max Y hY𝒞 hcard1 hYℬ hR_ss_Y)
      · have hpos : 1 ≤ (removableElems 𝒞 Y).card :=
          Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁Y, her₁⟩⟩
        have hgt1 : 1 < (removableElems 𝒞 Y).card := by omega
        rcases Finset.exists_mem_ne hgt1 e₁ with ⟨e₂, he₂_rem, he₂_ne⟩
        rcases Finset.mem_filter.mp he₂_rem with ⟨he₂Y, her₂⟩
        refine ⟨e₂, he₂Y, Finset.mem_erase.mpr ⟨?_, her₂⟩⟩
        intro h_eq₂
        have h_er_eq : Y.erase e₂ = Y.erase e₁ := h_eq₂.trans h_eq₁.symm
        have he₁_in₂ : e₁ ∈ Y.erase e₂ := Finset.mem_erase.mpr ⟨he₂_ne.symm, he₁Y⟩
        rw [h_er_eq] at he₁_in₂
        exact (Finset.notMem_erase e₁ Y) he₁_in₂
    · exact ⟨e₁, he₁Y, Finset.mem_erase.mpr ⟨h_eq₁, her₁⟩⟩

/-- Every strict antimatroid extension `ℬ ⊂ 𝒞` admits a single-set antimatroid dismantling step
`ℬ ⊆ 𝒞.erase R ⊂ 𝒞` obtained by deleting a maximum-cardinality element `R` of `J(𝒞) \ ℬ`. -/
theorem exists_antimatroid_dismantling_step {ℬ 𝒞 : Finset (Finset α)}
    [hℬ : IsAntimatroid ℬ] [h𝒞 : IsAntimatroid 𝒞]
    (hss : ℬ ⊂ 𝒞) :
    ∃ R ∈ 𝒞,
      (removableElems 𝒞 R).card = 1 ∧
        R ∉ ℬ ∧
          ℬ ⊆ 𝒞.erase R ∧
            (𝒞.erase R).card + 1 = 𝒞.card ∧
              IsAntimatroid (𝒞.erase R) := by
  rcases exists_supIrred_notMem_of_not_subset hℬ.empty_mem hℬ.union_mem hss.not_subset with
    ⟨R₀, hR₀𝒞, hR₀_irr, hR₀_notℬ⟩
  let Cand : Finset (Finset α) :=
    (𝒞 \ ℬ).filter (fun W => (removableElems 𝒞 W).card = 1)
  have hCand_ne : Cand.Nonempty :=
    ⟨R₀, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hR₀𝒞, hR₀_notℬ⟩, hR₀_irr⟩⟩
  rcases Finset.exists_max_image Cand Finset.card hCand_ne with ⟨R, hRCand, hRmax⟩
  rcases Finset.mem_filter.mp hRCand with ⟨hR_sd, hR_irr⟩
  rcases Finset.mem_sdiff.mp hR_sd with ⟨hR𝒞, hR_notℬ⟩
  have hR_inc_max : ∀ W ∈ 𝒞, (removableElems 𝒞 W).card = 1 → W ∉ ℬ → ¬ R ⊂ W := by
    intro W hW𝒞 hW_irr hW_notℬ hssRW
    have hWCand : W ∈ Cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hW𝒞, hW_notℬ⟩, hW_irr⟩
    exact not_lt_of_ge (hRmax W hWCand) (Finset.card_lt_card hssRW)
  have hsub_er : ℬ ⊆ 𝒞.erase R := by
    intro X hXℬ
    exact Finset.mem_erase.mpr ⟨fun hXR => hR_notℬ (hXR ▸ hXℬ), hss.subset hXℬ⟩
  exact ⟨R, hR𝒞, hR_irr, hR_notℬ, hsub_er, Finset.card_erase_add_one hR𝒞,
    isAntimatroid_erase_of_maximal_supIrred_sdiff hss.subset hR𝒞 hR_irr hR_notℬ hR_inc_max⟩

/-- **Universal Predecessor Doubling Injection Theorem**:
For *every* join-irreducible `Q` of a finite antimatroid `𝒜` and *every* `e ∈ removableElems 𝒜 Q.val`
(its unique removable root, with predecessor `Q_- = ⟨Q.val.erase e, _⟩`), the map `Z ↦ Z ⊔ Q`
(`Z.val ↦ insert e Z.val`) injects `{Z ∈ ↑Q_- : e ∉ Z.val}` into `↑Q`, proving
`(upperFilter Q_-).card ≤ 2 * (upperFilter Q).card`. -/
theorem card_upperFilter_erase_root_le_two_mul {𝒜 : Finset (Finset α)}
    [h𝒜 : IsAntimatroid 𝒜] {Q : AntimatroidLattice 𝒜} {e : α}
    (he_rem : e ∈ removableElems 𝒜 Q.val) :
    (upperFilter (⟨Q.val.erase e, (Finset.mem_filter.mp he_rem).2⟩ : AntimatroidLattice 𝒜)).card ≤
      2 * (upperFilter Q).card := by
  rcases Finset.mem_filter.mp he_rem with ⟨heQ, her_mem⟩
  let Qm : AntimatroidLattice 𝒜 := ⟨Q.val.erase e, her_mem⟩
  let S_with := (upperFilter Qm).filter (fun Z => e ∈ Z.val)
  let S_without := (upperFilter Qm).filter (fun Z => e ∉ Z.val)
  have hpart :
      S_with.card + S_without.card = (upperFilter Qm).card :=
    Finset.card_filter_add_card_filter_not (s := upperFilter Qm) (p := fun Z => e ∈ Z.val)
  have hwith_sub : S_with ⊆ upperFilter Q := by
    intro Z hZ
    rcases Finset.mem_filter.mp hZ with ⟨hQmZ, heZ⟩
    rw [mem_upperFilter] at hQmZ ⊢
    intro x hxQ
    by_cases hxe : x = e
    · exact hxe ▸ heZ
    · exact hQmZ (Finset.mem_erase.mpr ⟨hxe, hxQ⟩)
  have hwith_le : S_with.card ≤ (upperFilter Q).card := Finset.card_le_card hwith_sub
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
  have hf_maps : S_without.image f ⊆ upperFilter Q := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨Z, _, rfl⟩
    rw [mem_upperFilter]
    exact le_sup_right
  have hwithout_le : S_without.card ≤ (upperFilter Q).card := by
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card hf_maps
  change (upperFilter Qm).card ≤ 2 * (upperFilter Q).card
  omega

/-- Specializing `card_upperFilter_erase_root_le_two_mul` to a singleton atom `{a} ∈ 𝒜` gives
`𝒜.card ≤ 2 * (upperFilter ⟨{a}, ha⟩).card`. -/
theorem two_mul_card_upperFilter_atom_ge {𝒜 : Finset (Finset α)}
    [h𝒜 : IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    𝒜.card ≤ 2 * (upperFilter (⟨{a}, ha⟩ : AntimatroidLattice 𝒜)).card := by
  let Q : AntimatroidLattice 𝒜 := ⟨{a}, ha⟩
  have ha_rem : a ∈ removableElems 𝒜 Q.val := by
    simp [Q, removableElems, h𝒜.empty_mem]
  have hle := card_upperFilter_erase_root_le_two_mul (Q := Q) ha_rem
  let Qm : AntimatroidLattice 𝒜 := ⟨Q.val.erase a, (Finset.mem_filter.mp ha_rem).2⟩
  have hle' : (upperFilter Qm).card ≤ 2 * (upperFilter Q).card := hle
  have hQm_bot : Qm = ⊥ := by
    apply AntimatroidLattice.ext
    simp [Qm, Q, antimatroid_bot_val]
  have hup_bot : upperFilter (⊥ : AntimatroidLattice 𝒜) = Finset.univ := by
    ext Z
    simp [mem_upperFilter]
  have hQm_card : (upperFilter Qm).card = 𝒜.card := by
    rw [hQm_bot, hup_bot, Finset.card_univ, card_antimatroidLattice]
  change 𝒜.card ≤ 2 * (upperFilter Q).card
  omega

/-- **Atom Boolean-Factor Equality Characterization**:
For any singleton atom `{a} ∈ 𝒜`, `2 * (upperFilter ⟨{a}, ha⟩).card = 𝒜.card` holds *if and only if*
`antimatroidContract 𝒜 a = antimatroidAvoid 𝒜 a` (i.e., `∀ X ∈ 𝒜, a ∉ X → insert a X ∈ 𝒜`). -/
theorem two_mul_card_upperFilter_atom_eq_iff_contract_eq_avoid {𝒜 : Finset (Finset α)}
    [h𝒜 : IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    2 * (upperFilter (⟨{a}, ha⟩ : AntimatroidLattice 𝒜)).card = 𝒜.card ↔
      antimatroidContract 𝒜 a = antimatroidAvoid 𝒜 a := by
  let Q : AntimatroidLattice 𝒜 := ⟨{a}, ha⟩
  have hC_card : (antimatroidContract 𝒜 a).card = (upperFilter Q).card := by
    let f : Finset α → AntimatroidLattice 𝒜 := fun Y =>
      if h : insert a Y ∈ 𝒜 then ⟨insert a Y, h⟩ else Q
    have hf_inj : Set.InjOn f ((antimatroidContract 𝒜 a) : Set (Finset α)) := by
      intro Y₁ hY₁ Y₂ hY₂ heq
      rw [Finset.mem_coe, mem_antimatroidContract_iff] at hY₁ hY₂
      have hv : insert a Y₁ = insert a Y₂ := by
        have := congrArg AntimatroidLattice.val heq
        simpa [f, hY₁.2, hY₂.2] using this
      rw [← Finset.erase_insert hY₁.1, hv, Finset.erase_insert hY₂.1]
    have hf_img : (antimatroidContract 𝒜 a).image f = upperFilter Q := by
      ext Z
      simp only [Finset.mem_image, mem_antimatroidContract_iff, mem_upperFilter, Q]
      constructor
      · rintro ⟨Y, ⟨_, hiY⟩, rfl⟩
        simp [f, hiY]
      · intro haZ_sub
        have haZ : a ∈ Z.val := haZ_sub (Finset.mem_singleton_self a)
        have hi_er : insert a (Z.val.erase a) ∈ 𝒜 :=
          (Finset.insert_erase haZ).symm ▸ Z.property
        refine ⟨Z.val.erase a, ⟨Finset.notMem_erase a Z.val, hi_er⟩, ?_⟩
        simp only [f, hi_er, ↓reduceDIte]
        exact AntimatroidLattice.ext (Finset.insert_erase haZ)
    rw [← hf_img, Finset.card_image_of_injOn hf_inj]
  have hsum := card_antimatroidContract_add_avoid 𝒜 a
  have hsub := antimatroidAvoid_subset_contract ha
  change 2 * (upperFilter Q).card = 𝒜.card ↔ antimatroidContract 𝒜 a = antimatroidAvoid 𝒜 a
  constructor
  · intro heq
    have hcard_eq : (antimatroidAvoid 𝒜 a).card = (antimatroidContract 𝒜 a).card := by omega
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
  · intro heq_set
    have hcard_eq : (antimatroidContract 𝒜 a).card = (antimatroidAvoid 𝒜 a).card :=
      congrArg Finset.card heq_set
    omega

end DismantlingAndPredecessorDoubling

end TruthMines.UnionClosed
