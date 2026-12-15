import TruthMines.UnionClosed.OuterSubgenerator
import TruthMines.UnionClosed.CoreMeasure

/-!
# Minimal-Counterexample Strong-Induction Equivalence for All Finite Antimatroids

This module unites the all-atom outer-witness characterization (`AllAtomReduction.lean`), the
2-outer union-cover closure (`TwoOuterCover.lean`), and the outer-subgenerator / deletion-cover
theory (`OuterSubgenerator.lean`) into a complete strong-induction equivalence on `𝒜.card`:

1. **Strong-Induction Global Equivalence (`all_antimatroids_half_iff_outer_fail_persistence`)**:
   Frankl's exact `1/2` theorem holds unconditionally for all finite antimatroids (`2 ≤ 𝒜.card`)
   *if and only if* every residual outer-failing atom contraction `(antimatroidAvoid 𝒜 a,
   antimatroidContract 𝒜 a)` (`2 ≤ |𝒜_ā|`, `3 ≤ |maxOuterContractSupIrreds 𝒜 a|`,
   `∀ R ∈ outerContractSupIrreds 𝒜 a, |𝒜| < 2 * u_{𝒜/a}(R)`, where `𝒜 / a` already admits a
   half-frequent inner witness `Q' ∈ J(𝒜/a) ∩ 𝒜_ā` and every half-frequent join-irreducible of
   `𝒜 / a` lies in `𝒜_ā`) admits `J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a)` (`SupIrred J₀`)
   with `2 * (upperFilter J₀).card + 2 * u_{𝒜/a}(J₀.val) ≤ |𝒜_ā| + |𝒜/a|`.
2. **Bilateral Inner-Persistence Closure Engine (`all_antimatroids_half_of_inner_half_persistence`)**:
   In particular, proving that `∅ ≠ H_𝒞 ⊆ ℬ` implies `H_𝒞 ∩ H_ℬ ≠ ∅` (or
   `∃ J₀ ∈ H_ℬ, 2 * u_𝒞(J₀) ≤ |𝒞|`) across finite antimatroid pairs `ℬ ⊆ 𝒞` (`2 ≤ |ℬ|`)
   immediately resolves Frankl's exact `1/2` bound across all finite antimatroids.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section MinimalCounterexampleEngine

variable {α : Type*}

/-- **Strong-Induction Global Equivalence Theorem for All Finite Antimatroids**:
Frankl's exact `1/2` theorem holds unconditionally for every finite antimatroid `𝒜` (`2 ≤ 𝒜.card`)
*if and only if* for every finite antimatroid `𝒜` and atom `a ∈ antimatroidAtoms 𝒜` in the
residual regime where
- `2 ≤ (antimatroidAvoid 𝒜 a).card`,
- `3 ≤ (maxOuterContractSupIrreds 𝒜 a).card`,
- every `R ∈ outerContractSupIrreds 𝒜 a` fails `𝒜.card < 2 * u_{𝒜/a}(R)`, and
- `antimatroidContract 𝒜 a` already possesses a half-frequent inner join-irreducible
  `Q' ∈ J(𝒜/a) ∩ 𝒜_ā` (while every half-frequent join-irreducible of `𝒜/a` lies in `𝒜_ā`),
there exists `J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a)` (`SupIrred J₀`) satisfying the
combined sum-slack bound
`2 * (upperFilter J₀).card + 2 * u_{𝒜/a}(J₀.val) ≤ |𝒜_ā| + |𝒜/a|`. -/
theorem all_antimatroids_half_iff_outer_fail_persistence :
    (∀ 𝒜 : Finset (Finset α),
      ∀ [IsAntimatroid 𝒜], 2 ≤ 𝒜.card →
        ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card) ↔
      (∀ (𝒜 : Finset (Finset α)) [IsAntimatroid 𝒜] {a : α},
        a ∈ antimatroidAtoms 𝒜 →
          2 ≤ (antimatroidAvoid 𝒜 a).card →
          3 ≤ (maxOuterContractSupIrreds 𝒜 a).card →
          (∀ R ∈ outerContractSupIrreds 𝒜 a,
            𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R ⊆ Z)).card) →
          (∃ Q' ∈ antimatroidContract 𝒜 a,
            (removableElems (antimatroidContract 𝒜 a) Q').card = 1 ∧
              Q' ∈ antimatroidAvoid 𝒜 a ∧
                2 * ((antimatroidContract 𝒜 a).filter (fun Z => Q' ⊆ Z)).card ≤
                  (antimatroidContract 𝒜 a).card) →
          (∀ Q' ∈ antimatroidContract 𝒜 a,
            (removableElems (antimatroidContract 𝒜 a) Q').card = 1 →
              2 * ((antimatroidContract 𝒜 a).filter (fun Z => Q' ⊆ Z)).card ≤
                (antimatroidContract 𝒜 a).card →
                Q' ∈ antimatroidAvoid 𝒜 a) →
          ∃ J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a),
            SupIrred J₀ ∧
              2 * (upperFilter J₀).card +
                2 * ((antimatroidContract 𝒜 a).filter (fun Z => J₀.val ⊆ Z)).card ≤
                (antimatroidAvoid 𝒜 a).card + (antimatroidContract 𝒜 a).card) := by
  constructor
  · intro hall 𝒜 h𝒜 a ha_atom _ _ hout_fail _ _
    have ha : ({a} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp ha_atom).2
    have hcard_ge2 : 2 ≤ 𝒜.card := by
      have hsub := antimatroidAvoid_subset_contract ha
      have hsum := card_antimatroidContract_add_avoid 𝒜 a
      have hle := Finset.card_le_card hsub
      omega
    rcases hall 𝒜 hcard_ge2 with ⟨Q, hQi, hQle⟩
    by_cases haQ : a ∈ Q.val
    · by_cases hsing : Q.val = ({a} : Finset α)
      · have hQeq : Q = ⟨{a}, ha⟩ := AntimatroidLattice.ext hsing
        rw [hQeq] at hQle
        have hemp :=
          (two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty ha).mp hQle
        have hmax_emp : maxOuterContractSupIrreds 𝒜 a = ∅ := by
          ext M
          simp [maxOuterContractSupIrreds, hemp]
        have hmax0 : (maxOuterContractSupIrreds 𝒜 a).card = 0 := by
          simp [hmax_emp]
        omega
      · rcases erase_mem_outerContractSupIrreds_of_supIrred_ne_singleton ha Q hQi haQ hsing with
          ⟨hRout, hRcard⟩
        have hgt := hout_fail (Q.val.erase a) hRout
        omega
    · have hQav : Q.val ∈ antimatroidAvoid 𝒜 a :=
        mem_antimatroidAvoid.mpr ⟨Q.property, haQ⟩
      let J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a) := ⟨Q.val, hQav⟩
      have hJ₀_irr : SupIrred J₀ := (supIrred_antimatroidAvoid_iff a J₀).mpr hQi
      have hQ_eq : (liftAvoid J₀ : AntimatroidLattice 𝒜) = Q := AntimatroidLattice.ext rfl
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
      rw [hQ_eq] at hup_lift
      exact ⟨J₀, hJ₀_irr, by omega⟩
  · intro hpers
    suffices hstrong :
        ∀ n : ℕ, ∀ 𝒜 : Finset (Finset α), ∀ [IsAntimatroid 𝒜],
          𝒜.card = n → 2 ≤ 𝒜.card →
            ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card by
      intro 𝒜 h𝒜 hge2
      exact @hstrong 𝒜.card 𝒜 h𝒜 rfl hge2
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro 𝒜 h𝒜 hcard_n hge2
      have hex_ne : ∃ X ∈ 𝒜, X.Nonempty := by
        by_contra hno_ne
        have hsub_emp : 𝒜 ⊆ ({∅} : Finset (Finset α)) := by
          intro X hX
          rw [Finset.mem_singleton]
          by_contra hne0
          exact hno_ne ⟨X, hX, Finset.nonempty_iff_ne_empty.mpr hne0⟩
        have hle1 : 𝒜.card ≤ 1 := le_trans (Finset.card_le_card hsub_emp) (by simp)
        omega
      rcases hex_ne with ⟨X₀, hX₀, hX₀ne⟩
      rcases exists_mem_antimatroidAtoms_of_nonempty hX₀ hX₀ne with ⟨a, ha_atom, _⟩
      have ha : ({a} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp ha_atom).2
      have hsum_card := card_antimatroidContract_add_avoid 𝒜 a
      have hav_pos : 1 ≤ (antimatroidAvoid 𝒜 a).card :=
        Finset.card_pos.mpr ⟨∅, mem_antimatroidAvoid.mpr ⟨h𝒜.empty_mem, Finset.notMem_empty a⟩⟩
      have hsub_BC := antimatroidAvoid_subset_contract ha
      have hle_BC := Finset.card_le_card hsub_BC
      have hc_lt : (antimatroidContract 𝒜 a).card < n := by omega
      have h𝒞 : IsAntimatroid (antimatroidContract 𝒜 a) :=
        isAntimatroid_contract_of_singleton_mem ha
      by_cases hc_le1 : (antimatroidContract 𝒜 a).card ≤ 1
      · have hEq_card : (antimatroidAvoid 𝒜 a).card = (antimatroidContract 𝒜 a).card := by omega
        have hEq_BC : antimatroidContract 𝒜 a = antimatroidAvoid 𝒜 a :=
          (Finset.eq_of_subset_of_card_le hsub_BC (by omega)).symm
        have hemp := (outerContractSupIrreds_eq_empty_iff_contract_eq_avoid ha).mpr hEq_BC
        exact ⟨⟨{a}, ha⟩, supIrred_singleton_of_mem ha,
          (two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty ha).mpr hemp⟩
      · have hc_ge2 : 2 ≤ (antimatroidContract 𝒜 a).card := by omega
        rcases @ih (antimatroidContract 𝒜 a).card hc_lt (antimatroidContract 𝒜 a) h𝒞 rfl hc_ge2 with
          ⟨Q'C, hQ'C_irr, hQ'C_le⟩
        have hQ'C_rem1 : (removableElems (antimatroidContract 𝒜 a) Q'C.val).card = 1 :=
          (@antimatroid_supIrred_iff α (antimatroidContract 𝒜 a) h𝒞 Q'C).mp hQ'C_irr
        have hup_Q'C :
            (upperFilter Q'C).card =
              ((antimatroidContract 𝒜 a).filter (fun Z => Q'C.val ⊆ Z)).card := by
          let gc : AntimatroidLattice (antimatroidContract 𝒜 a) → Finset α :=
            AntimatroidLattice.val
          have hgc_inj : Set.InjOn gc ((upperFilter Q'C) : Set _) :=
            fun _ _ _ _ h => AntimatroidLattice.ext h
          have hgc_img :
              (upperFilter Q'C).image gc =
                (antimatroidContract 𝒜 a).filter (fun Z => Q'C.val ⊆ Z) := by
            ext Z
            simp only [gc, Finset.mem_image, mem_upperFilter, antimatroid_le_iff, Finset.mem_filter]
            exact ⟨fun ⟨W, hW, hWZ⟩ => hWZ ▸ ⟨W.property, hW⟩,
              fun ⟨hZ, hQ'Z⟩ => ⟨⟨Z, hZ⟩, hQ'Z, rfl⟩⟩
          rw [← hgc_img, Finset.card_image_of_injOn hgc_inj]
        rw [hup_Q'C] at hQ'C_le
        by_cases hav_eq1 : (antimatroidAvoid 𝒜 a).card = 1
        · have hnot_av : Q'C.val ∉ antimatroidAvoid 𝒜 a := by
            intro hin_av
            have hemp_av : ({∅} : Finset (Finset α)) ⊆ antimatroidAvoid 𝒜 a := by
              intro Y hY
              rw [Finset.mem_singleton.mp hY]
              exact mem_antimatroidAvoid.mpr ⟨h𝒜.empty_mem, Finset.notMem_empty a⟩
            have hav_sing : antimatroidAvoid 𝒜 a = {∅} :=
              (Finset.eq_of_subset_of_card_le hemp_av (by simp [hav_eq1])).symm
            have hQ0 : Q'C = ⊥ :=
              AntimatroidLattice.ext (Finset.mem_singleton.mp (hav_sing ▸ hin_av))
            exact hQ'C_irr.1 (hQ0 ▸ isBot_bot.isMin)
          have hQ'_out : Q'C.val ∈ outerContractSupIrreds 𝒜 a :=
            Finset.mem_filter.mpr ⟨Q'C.property, hQ'C_rem1, hnot_av⟩
          rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hQ'_out with
            ⟨Q, hQi, _, hQcard⟩
          exact ⟨Q, hQi, by omega⟩
        · have hav_ge2 : 2 ≤ (antimatroidAvoid 𝒜 a).card := by omega
          by_cases hmax_le2 : (maxOuterContractSupIrreds 𝒜 a).card ≤ 2
          · exact exists_supIrred_two_mul_le_of_card_maxOuterContractSupIrreds_le_two ha hmax_le2
          · by_cases hex_out :
                ∃ R ∈ outerContractSupIrreds 𝒜 a,
                  2 * ((antimatroidContract 𝒜 a).filter (fun Z => R ⊆ Z)).card ≤ 𝒜.card
            · rcases hex_out with ⟨R, hRout, hRle⟩
              rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hRout with
                ⟨Q, hQi, _, hQcard⟩
              exact ⟨Q, hQi, by omega⟩
            · have hout_fail :
                  ∀ R ∈ outerContractSupIrreds 𝒜 a,
                    𝒜.card < 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R ⊆ Z)).card := by
                intro R hR
                by_contra hnot_lt
                exact hex_out ⟨R, hR, Nat.not_lt.mp hnot_lt⟩
              have hall_hc_in_B :
                  ∀ W ∈ antimatroidContract 𝒜 a,
                    (removableElems (antimatroidContract 𝒜 a) W).card = 1 →
                      2 * ((antimatroidContract 𝒜 a).filter (fun Z => W ⊆ Z)).card ≤
                        (antimatroidContract 𝒜 a).card →
                        W ∈ antimatroidAvoid 𝒜 a := by
                intro W hWc hWirr hWle
                by_contra hnotB
                have hWout : W ∈ outerContractSupIrreds 𝒜 a :=
                  Finset.mem_filter.mpr ⟨hWc, hWirr, hnotB⟩
                have hgt := hout_fail W hWout
                omega
              have hQ'C_in_B : Q'C.val ∈ antimatroidAvoid 𝒜 a :=
                hall_hc_in_B Q'C.val Q'C.property hQ'C_rem1 hQ'C_le
              rcases hpers 𝒜 ha_atom hav_ge2 (by omega) hout_fail
                  ⟨Q'C.val, Q'C.property, hQ'C_rem1, hQ'C_in_B, hQ'C_le⟩ hall_hc_in_B with
                ⟨J₀, hJ₀_irr, hJ₀_sum⟩
              have hQ_irr : SupIrred (liftAvoid J₀) :=
                (supIrred_antimatroidAvoid_iff a J₀).mp hJ₀_irr
              have hup_lift := card_upperFilter_liftAvoid_eq_two_mul_avoid_add_contractDiff ha J₀
              have hsplitJ₀ := card_filter_contract_eq_avoid_add_contractDiff ha J₀.val
              have h_av_J₀ :
                  ((antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y)).card =
                    (upperFilter J₀).card := by
                let f₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a) → Finset α :=
                  AntimatroidLattice.val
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
              exact ⟨liftAvoid J₀, hQ_irr, by omega⟩

/-- **Corollary (`H_𝒞 ⊆ ℬ` Bilateral Persistence Closure)**:
If whenever `ℬ ⊂ 𝒞` are finite antimatroids (`2 ≤ ℬ.card`) whose half-frequent join-irreducibles of
`𝒞` are nonempty and all lie inside `ℬ`, there exists a half-frequent join-irreducible of `ℬ` that
is also half-frequent in `𝒞`, then Frankl's exact `1/2` theorem holds unconditionally for every
finite antimatroid `𝒜` (`2 ≤ 𝒜.card`). -/
theorem all_antimatroids_half_of_inner_half_persistence
    (hinner :
      ∀ (ℬ 𝒞 : Finset (Finset α)) [IsAntimatroid ℬ] [IsAntimatroid 𝒞],
        ℬ ⊆ 𝒞 → 2 ≤ ℬ.card →
          (∃ Q' ∈ 𝒞, (removableElems 𝒞 Q').card = 1 ∧ Q' ∈ ℬ ∧
            2 * (𝒞.filter (fun Z => Q' ⊆ Z)).card ≤ 𝒞.card) →
          (∀ Q' ∈ 𝒞, (removableElems 𝒞 Q').card = 1 →
            2 * (𝒞.filter (fun Z => Q' ⊆ Z)).card ≤ 𝒞.card → Q' ∈ ℬ) →
          ∃ J₀ : AntimatroidLattice ℬ,
            SupIrred J₀ ∧
              2 * (upperFilter J₀).card ≤ ℬ.card ∧
              2 * (𝒞.filter (fun Z => J₀.val ⊆ Z)).card ≤ 𝒞.card) :
    ∀ 𝒜 : Finset (Finset α),
      ∀ [IsAntimatroid 𝒜], 2 ≤ 𝒜.card →
        ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  apply all_antimatroids_half_iff_outer_fail_persistence.mpr
  intro 𝒜 h𝒜 a ha_atom hav_ge2 _ _ hex_in hall_in
  have ha : ({a} : Finset α) ∈ 𝒜 := (Finset.mem_filter.mp ha_atom).2
  have hℬ : IsAntimatroid (antimatroidAvoid 𝒜 a) := instIsAntimatroidAvoid a
  have h𝒞 : IsAntimatroid (antimatroidContract 𝒜 a) := isAntimatroid_contract_of_singleton_mem ha
  rcases @hinner (antimatroidAvoid 𝒜 a) (antimatroidContract 𝒜 a) hℬ h𝒞
      (antimatroidAvoid_subset_contract ha) hav_ge2 hex_in hall_in with
    ⟨J₀, hJ₀_irr, hJ₀_B, hJ₀_C⟩
  exact ⟨J₀, hJ₀_irr, by omega⟩

end MinimalCounterexampleEngine

end TruthMines.UnionClosed
