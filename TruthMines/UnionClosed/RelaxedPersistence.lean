import TruthMines.UnionClosed.OuterWitnessClosure

/-!
# Relaxed Sum-Slack Bilateral Persistence and One-Point Maximal-JI Deletion Obstruction

This module connects the outer contraction-generator theory of
`TruthMines.UnionClosed.OuterWitnessClosure` and the one-point antimatroid dismantling theorem of
`TruthMines.UnionClosed.AntimatroidDismantling`:

1. **Fixed-Atom Relaxed Sum-Slack Bilateral Persistence Reduction
   (`exists_supIrred_two_mul_le_of_relaxed_bilateral_persistence`)**:
   Strengthens `exists_supIrred_two_mul_le_of_monotone_witness_persistence` at a **single fixed
   atom** `{a} ∈ 𝒜` in two directions:
   - On the contraction-difference side, every `R ∈ outerContractSupIrreds 𝒜 a` with
     `2 * u_{𝒜/a}(R) ≤ |𝒜| = |𝒜_ā| + |𝒜/a|` (and in particular every instance with
     `(outerContractSupIrreds 𝒜 a).card ≤ 2`, strengthened to
     `(maxOuterContractSupIrreds 𝒜 a).card ≤ 2` in `TruthMines.UnionClosed.TwoOuterCover`) is
     already closed with **zero** inductive hypotheses.
   - At a single fixed atom `a` where `(outerContractSupIrreds 𝒜 a).card ≥ 3` and every
     `R ∈ outerContractSupIrreds 𝒜 a` satisfies `|𝒜| < 2 * u_{𝒜/a}(R)` (as in the 3-outer-generator
     family `ThreeOuterFixedAtom(m)` for `m ≥ 7`), lifting an avoidance-side join-irreducible
     `J₀ ∈ J(𝒜_ā)` does **not** require `J₀` to be simultaneously half-frequent in both `𝒜_ā` and
     `𝒜/a`; it suffices that the `𝒜_ā`-slack absorbs the `𝒜/a`-excess:
     `2 * u_{𝒜/a}(J₀) - |𝒜/a| ≤ |𝒜_ā| - 2 * u_{𝒜_ā}(J₀)`
     (equivalently `2 * u_{𝒜_ā}(J₀) + 2 * u_{𝒜/a}(J₀) ≤ |𝒜_ā| + |𝒜/a|`).
   - **Cross-Atom Relationship (`TruthMines.UnionClosed.AllAtomReduction`)**: Any inner witness `J₀`
     satisfying `hrelax` at atom `a` necessarily projects to a winning outer contraction candidate
     (or Boolean-factor atom) at some *other* atom `b ∈ J₀.val` (`b ≠ a`) by
     `fixed_atom_inner_witness_projects_to_other_atom`. Consequently, `hrelax` is a fixed-atom
     persistence condition rather than an independent assumption on the all-atom outer-failure
     class: simultaneous failure of all outer candidates across *every* atom is logically equivalent
     (`iff`) to `𝒜` being a global counterexample (`counterexample_iff_all_atoms_outerContractSupIrreds_fail`).
2. **One-Point Maximal-JI Deletion Cover Obstruction
   (`counterexample_erase_maximalSupIrred_cover_obstruction`)**:
   In any hypothetical counterexample `𝒜` (`∀ Q ∈ J(𝒜), |𝒜| < 2 * |↑Q|`), deleting any
   inclusion-maximal join-irreducible `R* ∈ maximalSupIrreds 𝒜` forces *every* half-frequent
   join-irreducible `Q'` of the dismantled antimatroid `𝒜.erase R*.val` to be a newly created
   upper cover `Q' = insert e R*.val` (`e ∉ R*.val`) with `(removableElems 𝒜 Q').card = 2` and
   `2 * |{Z ∈ 𝒜 : Q' ⊆ Z}| ≤ |𝒜| - 1`.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section RelaxedPersistenceAndDeletionObstruction

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-- **Relaxed Sum-Slack Bilateral Persistence Reduction**:
For any singleton atom `{a} ∈ 𝒜` of a finite antimatroid `𝒜`: whenever `(outerContractSupIrreds 𝒜 a).card ≤ 2`
or some `R ∈ outerContractSupIrreds 𝒜 a` satisfies `2 * u_{𝒜/a}(R) ≤ |𝒜|`, `𝒜` immediately admits
`Q ∈ J(𝒜)` with `2 * |↑Q| ≤ |𝒜|` with zero inductive hypotheses; in the remaining regime
`(outerContractSupIrreds 𝒜 a).card ≥ 3` with `∀ R ∈ outerContractSupIrreds 𝒜 a, |𝒜| < 2 * u_{𝒜/a}(R)`,
it suffices that some `J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a)` (`SupIrred J₀`) satisfies
the combined sum-slack inequality
`2 * (upperFilter J₀).card + 2 * ((antimatroidContract 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤
  (antimatroidAvoid 𝒜 a).card + (antimatroidContract 𝒜 a).card`. -/
theorem exists_supIrred_two_mul_le_of_relaxed_bilateral_persistence
    [h𝒜 : IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hrelax :
      3 ≤ (outerContractSupIrreds 𝒜 a).card →
        (∀ R ∈ outerContractSupIrreds 𝒜 a,
          𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card) →
        ∃ J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a),
          SupIrred J₀ ∧
            2 * (upperFilter J₀).card +
              2 * ((antimatroidContract 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤
              (antimatroidAvoid 𝒜 a).card + (antimatroidContract 𝒜 a).card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases hle2 : (outerContractSupIrreds 𝒜 a).card ≤ 2
  · exact exists_supIrred_two_mul_le_of_card_outerContractSupIrreds_le_two ha hle2
  · by_cases hex_out :
        ∃ R ∈ outerContractSupIrreds 𝒜 a,
          2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card ≤ 𝒜.card
    · rcases hex_out with ⟨R, hR, hRle⟩
      rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR with
        ⟨Q, hQi, _, hQup⟩
      exact ⟨Q, hQi, by omega⟩
    · have hall_gt :
          ∀ R ∈ outerContractSupIrreds 𝒜 a,
            𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card := by
        intro R hR
        by_contra hnot_lt
        exact hex_out ⟨R, hR, Nat.not_lt.mp hnot_lt⟩
      rcases hrelax (by omega) hall_gt with ⟨J₀, hJ₀_irr, hJ₀_sum⟩
      have hQ_irr : SupIrred (liftAvoid J₀) := (supIrred_antimatroidAvoid_iff a J₀).mp hJ₀_irr
      have hup_lift := card_upperFilter_liftAvoid_eq_two_mul_avoid_add_contractDiff ha J₀
      have hsplitJ₀ := card_filter_contract_eq_avoid_add_contractDiff ha J₀.val
      have h_av_J₀ :
          ((antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y)).card = (upperFilter J₀).card := by
        let f₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a) → Finset α := AntimatroidLattice.val
        have hf₀_inj : Set.InjOn f₀ ((upperFilter J₀) : Set _) :=
          fun _ _ _ _ h => AntimatroidLattice.ext h
        have hf₀_img :
            (upperFilter J₀).image f₀ =
              (antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y) := by
          ext Y
          simp only [f₀, Finset.mem_image, mem_upperFilter, Finset.mem_filter]
          exact ⟨fun ⟨Z, hZ, hZY⟩ => hZY ▸ ⟨Z.property, hZ⟩,
            fun ⟨hY, hJ₀Y⟩ => ⟨⟨Y, hY⟩, hJ₀Y, rfl⟩⟩
        rw [← hf₀_img, Finset.card_image_of_injOn hf₀_inj]
      have hsum_card := card_antimatroidContract_add_avoid 𝒜 a
      exact ⟨liftAvoid J₀, hQ_irr, by omega⟩

/-- **One-Point Maximal-JI Deletion Cover Obstruction**:
Suppose `𝒜` violates Frankl's `1/2` bound (`∀ Q ∈ J(𝒜), |𝒜| < 2 * |↑Q|`), and let
`R* ∈ maximalSupIrreds 𝒜`. Then for *every* join-irreducible `Q'` of the dismantled antimatroid
`𝒜.erase R*.val` satisfying `2 * |{Z ∈ 𝒜.erase R*.val : Q' ⊆ Z}| ≤ (𝒜.erase R*.val).card`:
1. `Q' ∈ 𝒜` with `(removableElems 𝒜 Q').card = 2` (so `Q'` is *not* join-irreducible in `𝒜`),
2. `∃ e ∉ R*.val` such that `Q' = insert e R*.val` (`R*` is covered by `Q'` in `𝒜`), and
3. `2 * |{Z ∈ 𝒜 : Q' ⊆ Z}| ≤ 𝒜.card - 1`. -/
theorem counterexample_erase_maximalSupIrred_cover_obstruction
    [IsAntimatroid 𝒜]
    (hfail : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card)
    {R : AntimatroidLattice 𝒜} (hRmax : R ∈ maximalSupIrreds 𝒜)
    {Q' : Finset α} (hQ'er : Q' ∈ 𝒜.erase R.val)
    (hQ'irr_er : (removableElems (𝒜.erase R.val) Q').card = 1)
    (hQ'half_er :
      2 * ((𝒜.erase R.val).filter (fun Z => Q' ⊆ Z)).card ≤ (𝒜.erase R.val).card) :
    (removableElems 𝒜 Q').card = 2 ∧
      (∃ e ∉ R.val, Q' = insert e R.val) ∧
        2 * (𝒜.filter (fun Z => Q' ⊆ Z)).card ≤ 𝒜.card - 1 := by
  rcases Finset.mem_filter.mp hRmax with ⟨_, hR_irr, _⟩
  rcases Finset.mem_erase.mp hQ'er with ⟨hQ'neR, hQ'𝒜⟩
  have hcard_er : (𝒜.erase R.val).card + 1 = 𝒜.card := Finset.card_erase_add_one R.property
  have hrem_sub : removableElems (𝒜.erase R.val) Q' ⊆ removableElems 𝒜 Q' := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxQ', hxer⟩
    exact Finset.mem_filter.mpr ⟨hxQ', (Finset.mem_erase.mp hxer).2⟩
  have hup_val_eq :
      ∀ X : AntimatroidLattice 𝒜,
        (upperFilter X).card = (𝒜.filter (fun Z => X.val ⊆ Z)).card := by
    intro X
    let g : AntimatroidLattice 𝒜 → Finset α := AntimatroidLattice.val
    have hg_inj : Set.InjOn g ((upperFilter X) : Set _) :=
      fun _ _ _ _ h => AntimatroidLattice.ext h
    have hg_img : (upperFilter X).image g = 𝒜.filter (fun Z => X.val ⊆ Z) := by
      ext Z
      simp only [g, Finset.mem_image, mem_upperFilter, antimatroid_le_iff, Finset.mem_filter]
      exact ⟨fun ⟨W, hW, hWZ⟩ => hWZ ▸ ⟨W.property, hW⟩,
        fun ⟨hZ, hXZ⟩ => ⟨⟨Z, hZ⟩, hXZ, rfl⟩⟩
    rw [← hg_img, Finset.card_image_of_injOn hg_inj]
  have hnot_irr_𝒜 : (removableElems 𝒜 Q').card ≠ 1 := by
    intro h1
    let QL : AntimatroidLattice 𝒜 := ⟨Q', hQ'𝒜⟩
    have hQL_irr : SupIrred QL := (antimatroid_supIrred_iff QL).mpr h1
    have hQL_fail := hfail QL hQL_irr
    rw [hup_val_eq QL] at hQL_fail
    dsimp only [QL] at hQL_fail
    by_cases hsubQR : Q' ⊆ R.val
    · have hss_filt :
          𝒜.filter (fun Z => R.val ⊆ Z) ⊂ 𝒜.filter (fun Z => Q' ⊆ Z) := by
        refine lt_of_le_of_ne ?_ ?_
        · intro Z hZ
          rcases Finset.mem_filter.mp hZ with ⟨hZ𝒜, hRZ⟩
          exact Finset.mem_filter.mpr ⟨hZ𝒜, le_trans hsubQR hRZ⟩
        · intro heq_f
          have hQ'_in : Q' ∈ 𝒜.filter (fun Z => Q' ⊆ Z) :=
            Finset.mem_filter.mpr ⟨hQ'𝒜, Finset.Subset.refl Q'⟩
          rw [← heq_f] at hQ'_in
          exact hQ'neR (le_antisymm hsubQR (Finset.mem_filter.mp hQ'_in).2)
      have hlt_filt :
          (𝒜.filter (fun Z => R.val ⊆ Z)).card < (𝒜.filter (fun Z => Q' ⊆ Z)).card :=
        Finset.card_lt_card hss_filt
      have hR_in_filt : R.val ∈ 𝒜.filter (fun Z => Q' ⊆ Z) :=
        Finset.mem_filter.mpr ⟨R.property, hsubQR⟩
      have her_filt_eq :
          (𝒜.erase R.val).filter (fun Z => Q' ⊆ Z) =
            (𝒜.filter (fun Z => Q' ⊆ Z)).erase R.val := by
        ext Z
        simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
      have hR_fail := hfail R hR_irr
      rw [hup_val_eq R] at hR_fail
      have hcard_er_filt := Finset.card_erase_add_one hR_in_filt
      rw [← her_filt_eq] at hcard_er_filt
      omega
    · have her_filt_eq :
          (𝒜.erase R.val).filter (fun Z => Q' ⊆ Z) = 𝒜.filter (fun Z => Q' ⊆ Z) := by
        ext Z
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hZ⟩, hQ'Z⟩ => ⟨hZ, hQ'Z⟩,
          fun ⟨hZ, hQ'Z⟩ => ⟨⟨fun hZR => hsubQR (hZR ▸ hQ'Z), hZ⟩, hQ'Z⟩⟩
      rw [her_filt_eq] at hQ'half_er
      omega
  have hge2 : 2 ≤ (removableElems 𝒜 Q').card := by
    have hge1 : 1 ≤ (removableElems 𝒜 Q').card :=
      hQ'irr_er ▸ Finset.card_le_card hrem_sub
    omega
  have hsdiff_le1 :
      (removableElems 𝒜 Q' \ removableElems (𝒜.erase R.val) Q').card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_sdiff.mp he₁ with ⟨he₁_rem, he₁_not⟩
    rcases Finset.mem_sdiff.mp he₂ with ⟨he₂_rem, he₂_not⟩
    rcases Finset.mem_filter.mp he₁_rem with ⟨he₁Q', her₁⟩
    rcases Finset.mem_filter.mp he₂_rem with ⟨he₂Q', her₂⟩
    have heq₁ : Q'.erase e₁ = R.val := by
      by_contra hne₁
      exact he₁_not (Finset.mem_filter.mpr ⟨he₁Q', Finset.mem_erase.mpr ⟨hne₁, her₁⟩⟩)
    have heq₂ : Q'.erase e₂ = R.val := by
      by_contra hne₂
      exact he₂_not (Finset.mem_filter.mpr ⟨he₂Q', Finset.mem_erase.mpr ⟨hne₂, her₂⟩⟩)
    by_contra h12
    have her_eq : Q'.erase e₁ = Q'.erase e₂ := heq₁.trans heq₂.symm
    have h_in : e₁ ∈ Q'.erase e₂ := Finset.mem_erase.mpr ⟨h12, he₁Q'⟩
    rw [← her_eq] at h_in
    exact (Finset.notMem_erase e₁ Q') h_in
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hrem_sub
  have hcard2 : (removableElems 𝒜 Q').card = 2 := by omega
  have hsdiff_pos : (removableElems 𝒜 Q' \ removableElems (𝒜.erase R.val) Q').Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hsdiff_pos with ⟨e, he_sd⟩
  rcases Finset.mem_sdiff.mp he_sd with ⟨he_rem, he_not⟩
  rcases Finset.mem_filter.mp he_rem with ⟨heQ', her_mem⟩
  have her_eq_R : Q'.erase e = R.val := by
    by_contra hne
    exact he_not (Finset.mem_filter.mpr ⟨heQ', Finset.mem_erase.mpr ⟨hne, her_mem⟩⟩)
  have he_notR : e ∉ R.val := by
    rw [← her_eq_R]
    exact Finset.notMem_erase e Q'
  have hQ'_eq_ins : Q' = insert e R.val := by
    rw [← her_eq_R, Finset.insert_erase heQ']
  have hnot_subQR : ¬ Q' ⊆ R.val :=
    fun h => he_notR (h (hQ'_eq_ins ▸ Finset.mem_insert_self e R.val))
  have her_filt_eq :
      (𝒜.erase R.val).filter (fun Z => Q' ⊆ Z) = 𝒜.filter (fun Z => Q' ⊆ Z) := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hZ⟩, hQ'Z⟩ => ⟨hZ, hQ'Z⟩,
      fun ⟨hZ, hQ'Z⟩ => ⟨⟨fun hZR => hnot_subQR (hZR ▸ hQ'Z), hZ⟩, hQ'Z⟩⟩
  rw [her_filt_eq] at hQ'half_er
  exact ⟨hcard2, ⟨e, he_notR, hQ'_eq_ins⟩, by omega⟩

end RelaxedPersistenceAndDeletionObstruction

end TruthMines.UnionClosed
