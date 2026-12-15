import TruthMines.UnionClosed.TwoOuterCover
import TruthMines.UnionClosed.RelaxedPersistence

/-!
# All-Atom Outer-Witness Equivalence and Cross-Atom Projection Structure

This module resolves the exact logical relationship between fixed-atom inner persistence and
all-atom outer contraction candidates across a finite antimatroid `𝒜`:

1. **General Atom-Containment Lemma (`exists_mem_antimatroidAtoms_of_nonempty`)**:
   By accessibility induction on set cardinality, every nonempty feasible set `X ∈ 𝒜` contains at
   least one singleton atom `a ∈ antimatroidAtoms 𝒜` (`{a} ∈ 𝒜` and `a ∈ X`).
2. **Exact All-Atom Outer-Witness Equivalence
   (`exists_supIrred_two_mul_le_iff_exists_atom_outer_witness`,
   `counterexample_iff_all_atoms_outerContractSupIrreds_fail`)**:
   Combining `exists_mem_antimatroidAtoms_of_nonempty`, the non-atomic reverse projection
   `supIrred_contract_erase_of_mem_atom`, `exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card`,
   and the Boolean-factor atom characterization
   `two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty`, `𝒜` admits a
   join-irreducible `Q ∈ J(𝒜)` with `2 * |↑Q| ≤ |𝒜|` *if and only if* there exists an atom
   `a ∈ antimatroidAtoms 𝒜` such that either `outerContractSupIrreds 𝒜 a = ∅` (so `{a}` is a
   Boolean factor with `2 * |↑{a}| = |𝒜|`) or some `R ∈ outerContractSupIrreds 𝒜 a` satisfies
   `2 * u_{𝒜/a}(R) ≤ |𝒜|`.
3. **Cross-Atom Projection of Fixed-Atom Inner Witnesses
   (`fixed_atom_inner_witness_projects_to_other_atom`)**:
   Clarifies why fixed-atom inner persistence (`RelaxedPersistence.lean`) can succeed at a single
   atom `a` whose outer candidates all fail (as in the 3-outer-generator sharpness family), while
   simultaneous failure of all outer candidates at *every* atom `b ∈ antimatroidAtoms 𝒜` is
   equivalent (`iff`) to `𝒜` being a global counterexample (so no inner witness can exist at any
   atom under all-atom outer failure).
4. **All-Atom Counterexample Structural Obstruction
   (`counterexample_all_atoms_three_maxOuter_and_dismantling`)**:
   In any hypothetical counterexample `𝒜`, *every* atom `a ∈ antimatroidAtoms 𝒜` must have
   `3 ≤ (maxOuterContractSupIrreds 𝒜 a).card`, no pair `R₁, R₂ ∈ outerContractSupIrreds 𝒜 a`
   covering `outerContractSupIrreds 𝒜 a`, and one-point antimatroid dismantling steps
   `(antimatroidContract 𝒜 a).erase M` containing `antimatroidAvoid 𝒜 a` for every
   `M ∈ maxOuterContractSupIrreds 𝒜 a`.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section AllAtomEquivalence

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-- **General Atom-Containment Lemma**:
In any finite antimatroid `𝒜`, every nonempty feasible set `X ∈ 𝒜` contains at least one singleton
atom `a ∈ antimatroidAtoms 𝒜` (`{a} ∈ 𝒜` and `a ∈ X`). -/
theorem exists_mem_antimatroidAtoms_of_nonempty [h𝒜 : IsAntimatroid 𝒜]
    {X : Finset α} (hX : X ∈ 𝒜) (hne : X.Nonempty) :
    ∃ a ∈ antimatroidAtoms 𝒜, a ∈ X := by
  suffices hall :
      ∀ n : ℕ, ∀ Y ∈ 𝒜, Y.card = n → Y.Nonempty → ∃ a ∈ antimatroidAtoms 𝒜, a ∈ Y from
    hall X.card X hX rfl hne
  intro n
  induction n with
  | zero =>
    intro Y _ h0 hYne
    exact False.elim (Finset.card_ne_zero.mpr hYne h0)
  | succ k ih =>
    intro Y hY hk hYne
    by_cases hk0 : k = 0
    · subst hk0
      rcases Finset.card_eq_one.mp hk with ⟨b, rfl⟩
      have hb_atom : b ∈ antimatroidAtoms 𝒜 :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨{b}, hY, Finset.mem_singleton_self b⟩, hY⟩
      exact ⟨b, hb_atom, Finset.mem_singleton_self b⟩
    · rcases h𝒜.accessible hY hYne with ⟨e, heY, her_mem⟩
      have her_card : (Y.erase e).card = k := by
        rw [Finset.card_erase_of_mem heY, hk]
        rfl
      have her_ne : (Y.erase e).Nonempty := Finset.card_pos.mp (by omega)
      rcases ih (Y.erase e) her_mem her_card her_ne with ⟨a, ha_atom, ha_er⟩
      exact ⟨a, ha_atom, Finset.erase_subset e Y ha_er⟩

/-- Any non-singleton join-irreducible `Q ∈ J(𝒜)` containing an atom `{a} ∈ 𝒜` projects via
`Q.val.erase a` into `outerContractSupIrreds 𝒜 a` with unchanged upper-filter cardinality. -/
theorem erase_mem_outerContractSupIrreds_of_supIrred_ne_singleton
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (Q : AntimatroidLattice 𝒜) (hQ_irr : SupIrred Q)
    (haQ : a ∈ Q.val) (hne_atom : Q.val ≠ ({a} : Finset α)) :
    Q.val.erase a ∈ outerContractSupIrreds 𝒜 a ∧
      ((antimatroidContract 𝒜 a).filter (fun Z' => Q.val.erase a ⊆ Z')).card =
        (upperFilter Q).card := by
  rcases supIrred_contract_erase_of_mem_atom ha Q hQ_irr haQ hne_atom with
    ⟨hmem_c, hnot_𝒜, hirr_c, hcard_eq⟩
  have hnot_av : Q.val.erase a ∉ antimatroidAvoid 𝒜 a :=
    fun hav => hnot_𝒜 (mem_antimatroidAvoid.mp hav).1
  exact ⟨Finset.mem_filter.mpr ⟨hmem_c, hirr_c, hnot_av⟩, hcard_eq⟩

/-- **Exact All-Atom Outer-Witness & Boolean-Factor Equivalence Theorem**:
A finite antimatroid `𝒜` admits a join-irreducible `Q ∈ J(𝒜)` satisfying
`2 * (upperFilter Q).card ≤ 𝒜.card` if and only if there exists an atom
`a ∈ antimatroidAtoms 𝒜` such that either `outerContractSupIrreds 𝒜 a = ∅` (so `{a}` is a Boolean
factor with `2 * |↑{a}| = |𝒜|`) or some `R ∈ outerContractSupIrreds 𝒜 a` satisfies
`2 * u_{𝒜/a}(R) ≤ 𝒜.card`. -/
theorem exists_supIrred_two_mul_le_iff_exists_atom_outer_witness
    [h𝒜 : IsAntimatroid 𝒜] :
    (∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card) ↔
      ∃ a ∈ antimatroidAtoms 𝒜,
        outerContractSupIrreds 𝒜 a = ∅ ∨
          ∃ R ∈ outerContractSupIrreds 𝒜 a,
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card ≤ 𝒜.card := by
  constructor
  · rintro ⟨Q, hQ_irr, hQ_le⟩
    have hQ_ne : Q.val.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have hQ_bot : Q = ⊥ := AntimatroidLattice.ext h0
      exact hQ_irr.1 (hQ_bot ▸ isBot_bot.isMin)
    rcases exists_mem_antimatroidAtoms_of_nonempty Q.property hQ_ne with ⟨a, ha_atom, haQ⟩
    have ha : ({a} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp ha_atom).2
    by_cases hsing : Q.val = ({a} : Finset α)
    · have hQ_eq : Q = ⟨{a}, ha⟩ := AntimatroidLattice.ext hsing
      rw [hQ_eq] at hQ_le
      exact ⟨a, ha_atom, Or.inl
        ((two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty ha).mp hQ_le)⟩
    · rcases erase_mem_outerContractSupIrreds_of_supIrred_ne_singleton ha Q hQ_irr haQ hsing with
        ⟨hR_out, hR_card⟩
      exact ⟨a, ha_atom, Or.inr ⟨Q.val.erase a, hR_out, by omega⟩⟩
  · rintro ⟨a, ha_atom, hemp | ⟨R, hR_out, hR_le⟩⟩
    · have ha : ({a} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp ha_atom).2
      exact ⟨⟨{a}, ha⟩, supIrred_singleton_of_mem ha,
        (two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty ha).mpr hemp⟩
    · rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR_out with
        ⟨Q, hQ_irr, _, hQ_card⟩
      exact ⟨Q, hQ_irr, by omega⟩

/-- **Exact Counterexample Characterization Across All Atoms**:
A finite antimatroid `𝒜` violates Frankl's `1/2` bound (`∀ Q ∈ J(𝒜), |𝒜| < 2 * |↑Q|`) if and only
if for *every* atom `a ∈ antimatroidAtoms 𝒜`, `outerContractSupIrreds 𝒜 a` is nonempty and every
`R ∈ outerContractSupIrreds 𝒜 a` satisfies `|𝒜| < 2 * u_{𝒜/a}(R)`. -/
theorem counterexample_iff_all_atoms_outerContractSupIrreds_fail
    [IsAntimatroid 𝒜] :
    (∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card) ↔
      ∀ a ∈ antimatroidAtoms 𝒜,
        (outerContractSupIrreds 𝒜 a).Nonempty ∧
          ∀ R ∈ outerContractSupIrreds 𝒜 a,
            𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card := by
  constructor
  · intro hfail a ha_atom
    have hnot_ex :
        ¬ ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
      rintro ⟨Q, hQi, hQle⟩
      exact Nat.not_lt.mpr hQle (hfail Q hQi)
    rw [exists_supIrred_two_mul_le_iff_exists_atom_outer_witness] at hnot_ex
    refine ⟨?_, ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hnot_ex ⟨a, ha_atom, Or.inl hemp⟩
    · intro R hR
      by_contra hnot_lt
      exact hnot_ex ⟨a, ha_atom, Or.inr ⟨R, hR, Nat.not_lt.mp hnot_lt⟩⟩
  · intro hall Q hQi
    by_contra hnot_lt
    have hex : ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card :=
      ⟨Q, hQi, Nat.not_lt.mp hnot_lt⟩
    rcases exists_supIrred_two_mul_le_iff_exists_atom_outer_witness.mp hex with
      ⟨a, ha_atom, hemp | ⟨R, hR, hRle⟩⟩
    · exact (Finset.nonempty_iff_ne_empty.mp (hall a ha_atom).1) hemp
    · exact Nat.not_lt.mpr hRle ((hall a ha_atom).2 R hR)

/-- **Cross-Atom Projection of Fixed-Atom Inner Persistence Witnesses**:
Suppose at a *single* fixed atom `a ∈ antimatroidAtoms 𝒜`, an avoidance-side join-irreducible
`J₀ ∈ J(𝒜_ā)` satisfies the combined sum-slack persistence bound
`2 * u_{𝒜_ā}(J₀) + 2 * u_{𝒜/a}(J₀) ≤ |𝒜_ā| + |𝒜/a|`. Then there exists a *distinct* atom
`b ∈ antimatroidAtoms 𝒜` (`b ≠ a`, `b ∈ J₀.val`) at which `J₀` projects either as a Boolean-factor
atom (`J₀.val = {b}` with `outerContractSupIrreds 𝒜 b = ∅`) or as a winning outer contraction
join-irreducible `J₀.val.erase b ∈ outerContractSupIrreds 𝒜 b` with
`2 * u_{𝒜/b}(J₀.val.erase b) ≤ 𝒜.card`. In particular, if all outer contraction candidates fail at
*every* atom of `𝒜` (and no atom is a Boolean factor), no inner persistence witness `J₀` can exist
at any atom. -/
theorem fixed_atom_inner_witness_projects_to_other_atom
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a)) (hJ₀_irr : SupIrred J₀)
    (hJ₀_sum :
      2 * (upperFilter J₀).card +
        2 * ((antimatroidContract 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤
        (antimatroidAvoid 𝒜 a).card + (antimatroidContract 𝒜 a).card) :
    ∃ b ∈ antimatroidAtoms 𝒜,
      b ≠ a ∧
        b ∈ J₀.val ∧
          (outerContractSupIrreds 𝒜 b = ∅ ∨
            (J₀.val.erase b ∈ outerContractSupIrreds 𝒜 b ∧
              2 * ((antimatroidContract 𝒜 b).filter (fun Z' => J₀.val.erase b ⊆ Z')).card ≤
                𝒜.card)) := by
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
  have hQ_le : 2 * (upperFilter (liftAvoid J₀)).card ≤ 𝒜.card := by omega
  have hJ₀_ne : J₀.val.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hbot : (liftAvoid J₀ : AntimatroidLattice 𝒜) = ⊥ := AntimatroidLattice.ext h0
    exact hQ_irr.1 (hbot ▸ isBot_bot.isMin)
  rcases mem_antimatroidAvoid.mp J₀.property with ⟨hJ₀_𝒜, ha_notJ₀⟩
  rcases exists_mem_antimatroidAtoms_of_nonempty hJ₀_𝒜 hJ₀_ne with ⟨b, hb_atom, hbJ₀⟩
  have hba : b ≠ a := fun hEq => ha_notJ₀ (hEq ▸ hbJ₀)
  have hb : ({b} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp hb_atom).2
  by_cases hsing : J₀.val = ({b} : Finset α)
  · have hQ_eq_b : (liftAvoid J₀ : AntimatroidLattice 𝒜) = ⟨{b}, hb⟩ :=
      AntimatroidLattice.ext hsing
    rw [hQ_eq_b] at hQ_le
    exact ⟨b, hb_atom, hba, hbJ₀, Or.inl
      ((two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty hb).mp hQ_le)⟩
  · rcases erase_mem_outerContractSupIrreds_of_supIrred_ne_singleton
      hb (liftAvoid J₀) hQ_irr hbJ₀ hsing with ⟨hR_out, hR_card⟩
    change ((antimatroidContract 𝒜 b).filter (fun Z' => J₀.val.erase b ⊆ Z')).card =
      (upperFilter (liftAvoid J₀)).card at hR_card
    exact ⟨b, hb_atom, hba, hbJ₀, Or.inr ⟨hR_out, by omega⟩⟩

/-- **All-Atom Counterexample Structural & Dismantling Obstruction**:
In any hypothetical counterexample `𝒜` (`∀ Q ∈ J(𝒜), |𝒜| < 2 * |↑Q|`), *every* atom
`a ∈ antimatroidAtoms 𝒜` must simultaneously satisfy:
1. `3 ≤ (maxOuterContractSupIrreds 𝒜 a).card`,
2. no pair `R₁, R₂ ∈ outerContractSupIrreds 𝒜 a` covers `outerContractSupIrreds 𝒜 a` as sets, and
3. deleting any `M ∈ maxOuterContractSupIrreds 𝒜 a` from `antimatroidContract 𝒜 a` produces a
   smaller antimatroid `(antimatroidContract 𝒜 a).erase M` containing `antimatroidAvoid 𝒜 a`. -/
theorem counterexample_all_atoms_three_maxOuter_and_dismantling
    [IsAntimatroid 𝒜]
    (hfail : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card)
    {a : α} (ha_atom : a ∈ antimatroidAtoms 𝒜) :
    3 ≤ (maxOuterContractSupIrreds 𝒜 a).card ∧
      (∀ R₁ ∈ outerContractSupIrreds 𝒜 a, ∀ R₂ ∈ outerContractSupIrreds 𝒜 a,
        ∃ R ∈ outerContractSupIrreds 𝒜 a, ¬ R ⊆ R₁ ∪ R₂) ∧
      (∀ M ∈ maxOuterContractSupIrreds 𝒜 a,
        IsAntimatroid ((antimatroidContract 𝒜 a).erase M) ∧
          antimatroidAvoid 𝒜 a ⊆ (antimatroidContract 𝒜 a).erase M) := by
  have ha : ({a} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp ha_atom).2
  have hnot_ex :
      ¬ ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
    rintro ⟨Q, hQi, hQle⟩
    exact Nat.not_lt.mpr hQle (hfail Q hQi)
  have hge3 : 3 ≤ (maxOuterContractSupIrreds 𝒜 a).card := by
    by_contra hlt3
    exact hnot_ex (exists_supIrred_two_mul_le_of_card_maxOuterContractSupIrreds_le_two ha (by omega))
  have hno_cov2 :
      ∀ R₁ ∈ outerContractSupIrreds 𝒜 a, ∀ R₂ ∈ outerContractSupIrreds 𝒜 a,
        ∃ R ∈ outerContractSupIrreds 𝒜 a, ¬ R ⊆ R₁ ∪ R₂ := by
    intro R₁ hR₁ R₂ hR₂
    by_contra hcov
    push Not at hcov
    rcases exists_supIrred_two_mul_lt_of_two_outer_cover ha hR₁ hR₂ hcov with ⟨Q, hQi, hQlt⟩
    exact hnot_ex ⟨Q, hQi, le_of_lt hQlt⟩
  have hdism :
      ∀ M ∈ maxOuterContractSupIrreds 𝒜 a,
        IsAntimatroid ((antimatroidContract 𝒜 a).erase M) ∧
          antimatroidAvoid 𝒜 a ⊆ (antimatroidContract 𝒜 a).erase M := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hM_out, hM_max⟩
    rcases Finset.mem_filter.mp hM_out with ⟨hM_c, hM_irr, hM_notB⟩
    have : IsAntimatroid (antimatroidAvoid 𝒜 a) := instIsAntimatroidAvoid a
    have : IsAntimatroid (antimatroidContract 𝒜 a) := isAntimatroid_contract_of_singleton_mem ha
    have hsub_BC := antimatroidAvoid_subset_contract ha
    have hmax_sdiff :
        ∀ W ∈ antimatroidContract 𝒜 a,
          (removableElems (antimatroidContract 𝒜 a) W).card = 1 →
            W ∉ antimatroidAvoid 𝒜 a → ¬ M ⊂ W := by
      intro W hWc hWirr hWnotB hss
      have hW_out : W ∈ outerContractSupIrreds 𝒜 a :=
        Finset.mem_filter.mpr ⟨hWc, hWirr, hWnotB⟩
      exact ne_of_lt hss (hM_max W hW_out (le_of_lt hss)).symm
    refine ⟨isAntimatroid_erase_of_maximal_supIrred_sdiff
      hsub_BC hM_c hM_irr hM_notB hmax_sdiff, ?_⟩
    intro Y hYB
    exact Finset.mem_erase.mpr ⟨fun hYM => hM_notB (hYM ▸ hYB), hsub_BC hYB⟩
  exact ⟨hge3, hno_cov2, hdism⟩

end AllAtomEquivalence

end TruthMines.UnionClosed
