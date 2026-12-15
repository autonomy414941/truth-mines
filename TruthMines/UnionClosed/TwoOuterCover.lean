import TruthMines.UnionClosed.OuterWitnessClosure
import TruthMines.UnionClosed.AntimatroidDismantling

/-!
# Two-Outer Union-Cover Closure and Maximal Outer-Generator Reduction

This module extends the non-inductive outer-generator fiber injection theory of
`TruthMines.UnionClosed.OuterWitnessClosure` from `(outerContractSupIrreds 𝒜 a).card ≤ 2` to any
contraction `𝒜 / a` whose outer join-irreducibles `J_out(a) = outerContractSupIrreds 𝒜 a` are
covered as sets by the union of *two* outer join-irreducibles `R₁, R₂ ∈ J_out(a)`:

1. **Boolean-Factor Atom Characterization via Empty `J_out(a)`
   (`two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty`)**:
   For any singleton atom `{a} ∈ 𝒜`, `2 * |↑{a}| ≤ |𝒜|` holds if and only if `2 * |↑{a}| = |𝒜|`,
   if and only if `outerContractSupIrreds 𝒜 a = ∅`.
2. **Two-Outer Union-Cover Strict Sum Bound & Non-Inductive Closure
   (`card_contract_both_le_avoid_of_two_outer_cover`,
   `sum_card_filter_contract_lt_card_of_two_outer_cover`,
   `exists_supIrred_two_mul_lt_of_two_outer_cover`)**:
   Whenever `R₁, R₂ ∈ outerContractSupIrreds 𝒜 a` satisfy
   `∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂`, the common upper filter
   `𝒞₁₁ = {Z ∈ 𝒜/a : R₁ ⊆ Z ∧ R₂ ⊆ Z}` satisfies `|𝒞₁₁| ≤ |𝒜_ā|` (via disjointness of
   `𝒞₁₁ ∩ 𝒜_ā` and the `innerSupIrredCore` injection on `𝒞₁₁ \ 𝒜_ā`), while `∅ ∈ 𝒞₀₀` gives
   `|𝒞₀₀| ≥ 1`. Hence `u_{𝒜/a}(R₁) + u_{𝒜/a}(R₂) = |𝒜/a| + |𝒞₁₁| - |𝒞₀₀| ≤ |𝒜| - 1 < |𝒜|`,
   producing `Q ∈ {insert a R₁, insert a R₂} ⊆ J(𝒜)` with *strict* `2 * |↑Q| < |𝒜|` and **zero**
   inductive hypotheses.
3. **Maximal Outer-Generator Closure & Three-Generator Private-Element Obstruction
   (`exists_supIrred_two_mul_le_of_card_maxOuterContractSupIrreds_le_two`,
   `three_outer_cover_private_elem_obstruction`)**:
   Unconditionally closes every contraction with `(maxOuterContractSupIrreds 𝒜 a).card ≤ 2`
   (for arbitrarily large `(outerContractSupIrreds 𝒜 a).card` and `(contractDiff 𝒜 a).card`), and
   shows that when three outer generators `R₁, R₂, R₃` cover `J_out(a)` without yielding a
   strict `< 1/2` outer witness, each of `R₁, R₂, R₃` must possess a private element outside the
   union of the other two.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section TwoOuterUnionCover

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-- `outerContractSupIrreds 𝒜 a = ∅` holds if and only if `antimatroidContract 𝒜 a` coincides
with `antimatroidAvoid 𝒜 a`. -/
theorem outerContractSupIrreds_eq_empty_iff_contract_eq_avoid
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    outerContractSupIrreds 𝒜 a = ∅ ↔ antimatroidContract 𝒜 a = antimatroidAvoid 𝒜 a := by
  constructor
  · intro hemp
    apply le_antisymm
    · intro Z hZc
      have hdecomp := eq_innerSupIrredCore_union_outer_of_mem_contract ha hZc
      rw [hemp] at hdecomp
      simp only [Finset.filter_empty, Finset.biUnion_empty, Finset.union_empty] at hdecomp
      rw [hdecomp]
      exact innerSupIrredCore_mem_avoid a Z
    · exact antimatroidAvoid_subset_contract ha
  · intro heq
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRc, _, hRnotB⟩
    exact hRnotB (heq ▸ hRc)

/-- For any singleton atom `{a} ∈ 𝒜`, `{a}` satisfies `2 * |↑{a}| ≤ |𝒜|` if and only if
`outerContractSupIrreds 𝒜 a = ∅` (in which case `2 * |↑{a}| = |𝒜|`). -/
theorem two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    2 * (upperFilter (⟨{a}, ha⟩ : AntimatroidLattice 𝒜)).card ≤ 𝒜.card ↔
      outerContractSupIrreds 𝒜 a = ∅ := by
  have hge := two_mul_card_upperFilter_atom_ge (𝒜 := 𝒜) ha
  have heq_iff := two_mul_card_upperFilter_atom_eq_iff_contract_eq_avoid (𝒜 := 𝒜) ha
  rw [← outerContractSupIrreds_eq_empty_iff_contract_eq_avoid ha] at heq_iff
  constructor
  · intro hle
    exact heq_iff.mp (le_antisymm hle hge)
  · intro hemp
    exact le_of_eq (heq_iff.mpr hemp)

/-- Every singleton `{a} ∈ 𝒜` is join-irreducible in `AntimatroidLattice 𝒜`. -/
theorem supIrred_singleton_of_mem [h𝒜 : IsAntimatroid 𝒜] {a : α}
    (ha : ({a} : Finset α) ∈ 𝒜) :
    SupIrred (⟨{a}, ha⟩ : AntimatroidLattice 𝒜) := by
  rw [antimatroid_supIrred_iff]
  have hrem : removableElems 𝒜 ({a} : Finset α) = {a} := by
    ext x
    simp only [removableElems, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => h ▸ ⟨rfl, by simp [h𝒜.empty_mem]⟩⟩
  simp [hrem]

/-- **Two-Outer Cover Joint Upper-Filter Bound**:
If `R₁, R₂` cover all outer contraction join-irreducibles
(`∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂`), then at most `|antimatroidAvoid 𝒜 a|` sets
in `antimatroidContract 𝒜 a` contain both `R₁` and `R₂`. -/
theorem card_contract_both_le_avoid_of_two_outer_cover
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ : Finset α}
    (hcov : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂) :
    ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z)).card ≤
      (antimatroidAvoid 𝒜 a).card := by
  have hC11_eq :
      (antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z) =
        (antimatroidContract 𝒜 a).filter (fun Z => R₁ ∪ R₂ ⊆ Z) := by
    ext Z
    simp [Finset.union_subset_iff]
  rw [hC11_eq, card_filter_contract_eq_avoid_add_contractDiff ha (R₁ ∪ R₂)]
  have hD11_sub :
      (contractDiff 𝒜 a).filter (fun Z => R₁ ∪ R₂ ⊆ Z) ⊆
        (contractDiff 𝒜 a).filter (fun Z =>
          (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Z) =
            outerContractSupIrreds 𝒜 a) := by
    intro Z hZ
    rcases Finset.mem_filter.mp hZ with ⟨hZD, hUZ⟩
    refine Finset.mem_filter.mpr ⟨hZD, ?_⟩
    rw [Finset.filter_eq_self]
    intro R hRJ
    exact le_trans (hcov R hRJ) hUZ
  have hfib :=
    card_contractDiff_fiber_le_avoid_proper_subfiber ha
      (Finset.Subset.refl (outerContractSupIrreds 𝒜 a))
  have hTgt_sub :
      (antimatroidAvoid 𝒜 a).filter (fun Y =>
        (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) ⊂
          outerContractSupIrreds 𝒜 a) ⊆
        (antimatroidAvoid 𝒜 a).filter (fun Y => ¬ (R₁ ∪ R₂ ⊆ Y)) := by
    intro Y hY
    rcases Finset.mem_filter.mp hY with ⟨hYB, hss⟩
    refine Finset.mem_filter.mpr ⟨hYB, ?_⟩
    intro hUY
    have hall :
        (outerContractSupIrreds 𝒜 a).filter (fun R => R ⊆ Y) =
          outerContractSupIrreds 𝒜 a := by
      rw [Finset.filter_eq_self]
      intro R hRJ
      exact le_trans (hcov R hRJ) hUY
    exact ne_of_lt hss hall
  have hD11_le :
      ((contractDiff 𝒜 a).filter (fun Z => R₁ ∪ R₂ ⊆ Z)).card ≤
        ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ (R₁ ∪ R₂ ⊆ Y))).card :=
    le_trans (Finset.card_le_card hD11_sub) (le_trans hfib (Finset.card_le_card hTgt_sub))
  have hB_part :=
    Finset.card_filter_add_card_filter_not
      (s := antimatroidAvoid 𝒜 a) (p := fun Y => R₁ ∪ R₂ ⊆ Y)
  omega

/-- **Two-Outer Cover Strict Frequency-Sum Inequality**:
Whenever `R₁, R₂ ∈ outerContractSupIrreds 𝒜 a` satisfy
`∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂`, we have
`u_{𝒜/a}(R₁) + u_{𝒜/a}(R₂) < 𝒜.card`. -/
theorem sum_card_filter_contract_lt_card_of_two_outer_cover
    [h𝒜 : IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ : Finset α}
    (hR₁ : R₁ ∈ outerContractSupIrreds 𝒜 a)
    (hR₂ : R₂ ∈ outerContractSupIrreds 𝒜 a)
    (hcov : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂) :
    ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card +
      ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card < 𝒜.card := by
  have hboth_le := card_contract_both_le_avoid_of_two_outer_cover ha hcov
  have hemp_av : (∅ : Finset α) ∈ antimatroidAvoid 𝒜 a :=
    mem_antimatroidAvoid.mpr ⟨h𝒜.empty_mem, Finset.notMem_empty a⟩
  have hemp_c : (∅ : Finset α) ∈ antimatroidContract 𝒜 a :=
    antimatroidAvoid_subset_contract ha hemp_av
  have hR₁_ne : ¬ R₁ ⊆ ∅ := by
    rw [Finset.subset_empty]
    rintro rfl
    exact (Finset.mem_filter.mp hR₁).2.2 hemp_av
  have hR₂_ne : ¬ R₂ ⊆ ∅ := by
    rw [Finset.subset_empty]
    rintro rfl
    exact (Finset.mem_filter.mp hR₂).2.2 hemp_av
  have h00_pos :
      1 ≤ ((antimatroidContract 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ ¬ R₂ ⊆ Z)).card :=
    Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨hemp_c, hR₁_ne, hR₂_ne⟩⟩
  have hp_tot :=
    Finset.card_filter_add_card_filter_not
      (s := antimatroidContract 𝒜 a) (p := fun Z => R₁ ⊆ Z)
  have hp_1 :=
    Finset.card_filter_add_card_filter_not
      (s := (antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)) (p := fun Z => R₂ ⊆ Z)
  have hp_0 :=
    Finset.card_filter_add_card_filter_not
      (s := (antimatroidContract 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z)) (p := fun Z => R₂ ⊆ Z)
  have hp_r2 :=
    Finset.card_filter_add_card_filter_not
      (s := (antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)) (p := fun Z => R₁ ⊆ Z)
  rw [Finset.filter_filter, Finset.filter_filter] at hp_1 hp_0 hp_r2
  have heq_11 :
      (antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z ∧ R₁ ⊆ Z) =
        (antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z ∧ R₂ ⊆ Z) := by
    ext Z; simp [and_comm]
  have heq_01 :
      (antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z ∧ ¬ R₁ ⊆ Z) =
        (antimatroidContract 𝒜 a).filter (fun Z => ¬ R₁ ⊆ Z ∧ R₂ ⊆ Z) := by
    ext Z; simp [and_comm]
  rw [heq_11, heq_01] at hp_r2
  have hsum_card := card_antimatroidContract_add_avoid 𝒜 a
  omega

/-- **Non-Inductive Two-Outer Union-Cover Strict Witness Theorem**:
If `R₁, R₂ ∈ outerContractSupIrreds 𝒜 a` satisfy
`∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂`, then with **zero** inductive hypotheses there
exists `Q ∈ J(𝒜)` (in `{insert a R₁, insert a R₂}`) satisfying *strict*
`2 * (upperFilter Q).card < 𝒜.card`. -/
theorem exists_supIrred_two_mul_lt_of_two_outer_cover
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ : Finset α}
    (hR₁ : R₁ ∈ outerContractSupIrreds 𝒜 a)
    (hR₂ : R₂ ∈ outerContractSupIrreds 𝒜 a)
    (hcov : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card < 𝒜.card := by
  have hsum_lt := sum_card_filter_contract_lt_card_of_two_outer_cover ha hR₁ hR₂ hcov
  by_cases h1 :
      2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₁ ⊆ Z)).card < 𝒜.card
  · rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₁ with
      ⟨Q, hQi, _, hQup⟩
    exact ⟨Q, hQi, by omega⟩
  · have h2 :
        2 * ((antimatroidContract 𝒜 a).filter (fun Z => R₂ ⊆ Z)).card < 𝒜.card := by
      omega
    rcases exists_supIrred_two_mul_le_of_outerContractSupIrred_le_card hR₂ with
      ⟨Q, hQi, _, hQup⟩
    exact ⟨Q, hQi, by omega⟩

/-- The inclusion-maximal elements of `outerContractSupIrreds 𝒜 a`. -/
noncomputable def maxOuterContractSupIrreds (𝒜 : Finset (Finset α)) (a : α) :
    Finset (Finset α) :=
  (outerContractSupIrreds 𝒜 a).filter (fun M =>
    ∀ R ∈ outerContractSupIrreds 𝒜 a, M ⊆ R → R = M)

/-- Every `R ∈ outerContractSupIrreds 𝒜 a` is contained in some
`M ∈ maxOuterContractSupIrreds 𝒜 a`. -/
theorem exists_mem_maxOuterContractSupIrreds_subset {a : α} {R : Finset α}
    (hR : R ∈ outerContractSupIrreds 𝒜 a) :
    ∃ M ∈ maxOuterContractSupIrreds 𝒜 a, R ⊆ M := by
  let Jout := outerContractSupIrreds 𝒜 a
  suffices h :
      ∀ k : ℕ, ∀ X ∈ Jout, (Jout.filter (fun W => X ⊆ W)).card = k →
        ∃ M ∈ maxOuterContractSupIrreds 𝒜 a, X ⊆ M from
    h _ R hR rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X hXJ hcard
    by_cases hmax : ∀ Y ∈ Jout, X ⊆ Y → Y = X
    · exact ⟨X, Finset.mem_filter.mpr ⟨hXJ, hmax⟩, Finset.Subset.refl X⟩
    · push Not at hmax
      rcases hmax with ⟨Y, hYJ, hXY, hYX⟩
      have hss : Jout.filter (fun W => Y ⊆ W) ⊂ Jout.filter (fun W => X ⊆ W) := by
        refine lt_of_le_of_ne ?_ ?_
        · intro W hW
          rcases Finset.mem_filter.mp hW with ⟨hWJ, hYW⟩
          exact Finset.mem_filter.mpr ⟨hWJ, le_trans hXY hYW⟩
        · intro heq
          have hX_in : X ∈ Jout.filter (fun W => X ⊆ W) :=
            Finset.mem_filter.mpr ⟨hXJ, Finset.Subset.refl X⟩
          rw [← heq] at hX_in
          exact hYX (le_antisymm (Finset.mem_filter.mp hX_in).2 hXY)
      have hlt : (Jout.filter (fun W => Y ⊆ W)).card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hss
      rcases ih _ hlt Y hYJ rfl with ⟨M, hM, hYM⟩
      exact ⟨M, hM, le_trans hXY hYM⟩

/-- **Non-Inductive Maximal Outer-Generator `≤ 2` Closure Theorem**:
Whenever `(maxOuterContractSupIrreds 𝒜 a).card ≤ 2` (for arbitrarily large
`(outerContractSupIrreds 𝒜 a).card` and `(contractDiff 𝒜 a).card`, with **zero** inductive
hypotheses), there exists `Q ∈ J(𝒜)` satisfying `2 * (upperFilter Q).card ≤ 𝒜.card`. -/
theorem exists_supIrred_two_mul_le_of_card_maxOuterContractSupIrreds_le_two
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hmax_le : (maxOuterContractSupIrreds 𝒜 a).card ≤ 2) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases hemp : outerContractSupIrreds 𝒜 a = ∅
  · exact ⟨⟨{a}, ha⟩, supIrred_singleton_of_mem ha,
      (two_mul_card_upperFilter_atom_le_iff_outerContractSupIrreds_eq_empty ha).mpr hemp⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨R₀, hR₀⟩
    rcases exists_mem_maxOuterContractSupIrreds_subset hR₀ with ⟨M₀, hM₀, _⟩
    have hpos : 1 ≤ (maxOuterContractSupIrreds 𝒜 a).card :=
      Finset.card_pos.mpr ⟨M₀, hM₀⟩
    by_cases hc1 : (maxOuterContractSupIrreds 𝒜 a).card = 1
    · rcases Finset.card_eq_one.mp hc1 with ⟨M₁, hM₁_eq⟩
      have hM₁_out : M₁ ∈ outerContractSupIrreds 𝒜 a :=
        (Finset.mem_filter.mp (hM₁_eq ▸ Finset.mem_singleton_self M₁)).1
      have hcov1 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ M₁ ∪ M₁ := by
        intro R hR
        rcases exists_mem_maxOuterContractSupIrreds_subset hR with ⟨M, hM, hRM⟩
        rw [hM₁_eq, Finset.mem_singleton] at hM
        subst hM
        simpa using hRM
      rcases exists_supIrred_two_mul_lt_of_two_outer_cover ha hM₁_out hM₁_out hcov1 with
        ⟨Q, hQi, hlt⟩
      exact ⟨Q, hQi, le_of_lt hlt⟩
    · have hc2 : (maxOuterContractSupIrreds 𝒜 a).card = 2 := by omega
      rcases Finset.card_eq_two.mp hc2 with ⟨M₁, M₂, _, hM12_eq⟩
      have hM₁_out : M₁ ∈ outerContractSupIrreds 𝒜 a :=
        (Finset.mem_filter.mp
          (hM12_eq ▸ Finset.mem_insert_self M₁ {M₂})).1
      have hM₂_out : M₂ ∈ outerContractSupIrreds 𝒜 a :=
        (Finset.mem_filter.mp
          (hM12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self M₂))).1
      have hcov2 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ M₁ ∪ M₂ := by
        intro R hR
        rcases exists_mem_maxOuterContractSupIrreds_subset hR with ⟨M, hM, hRM⟩
        rw [hM12_eq, Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with rfl | rfl
        · exact le_trans hRM Finset.subset_union_left
        · exact le_trans hRM Finset.subset_union_right
      rcases exists_supIrred_two_mul_lt_of_two_outer_cover ha hM₁_out hM₂_out hcov2 with
        ⟨Q, hQi, hlt⟩
      exact ⟨Q, hQi, le_of_lt hlt⟩

/-- **Three-Outer Cover Private-Element Obstruction**:
If `R₁, R₂, R₃ ∈ outerContractSupIrreds 𝒜 a` cover `outerContractSupIrreds 𝒜 a`
(`∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃`) and no outer witness achieves
`2 * u_{𝒜/a}(R) < |𝒜|`, then each of `R₁, R₂, R₃` has a private element outside the union of the
other two. -/
theorem three_outer_cover_private_elem_obstruction
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {R₁ R₂ R₃ : Finset α}
    (hR₁ : R₁ ∈ outerContractSupIrreds 𝒜 a)
    (hR₂ : R₂ ∈ outerContractSupIrreds 𝒜 a)
    (hR₃ : R₃ ∈ outerContractSupIrreds 𝒜 a)
    (hcov3 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ ∪ R₃)
    (hno_lt : ∀ R ∈ outerContractSupIrreds 𝒜 a,
      𝒜.card ≤ 2 * ((antimatroidContract 𝒜 a).filter (fun Z => R ⊆ Z)).card) :
    (R₁ \ (R₂ ∪ R₃)).Nonempty ∧
      (R₂ \ (R₁ ∪ R₃)).Nonempty ∧
      (R₃ \ (R₁ ∪ R₂)).Nonempty := by
  have hnot1 : ¬ R₁ ⊆ R₂ ∪ R₃ := by
    intro hsub1
    have hcov23 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₂ ∪ R₃ := by
      intro R hR
      refine le_trans (hcov3 R hR) ?_
      rw [Finset.union_assoc]
      exact Finset.union_subset hsub1 (Finset.Subset.refl (R₂ ∪ R₃))
    have hlt := sum_card_filter_contract_lt_card_of_two_outer_cover ha hR₂ hR₃ hcov23
    have h2 := hno_lt R₂ hR₂
    have h3 := hno_lt R₃ hR₃
    omega
  have hnot2 : ¬ R₂ ⊆ R₁ ∪ R₃ := by
    intro hsub2
    have hcov13 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₃ := by
      intro R hR
      refine le_trans (hcov3 R hR) ?_
      refine Finset.union_subset ?_ Finset.subset_union_right
      exact Finset.union_subset Finset.subset_union_left hsub2
    have hlt := sum_card_filter_contract_lt_card_of_two_outer_cover ha hR₁ hR₃ hcov13
    have h1 := hno_lt R₁ hR₁
    have h3 := hno_lt R₃ hR₃
    omega
  have hnot3 : ¬ R₃ ⊆ R₁ ∪ R₂ := by
    intro hsub3
    have hcov12 : ∀ R ∈ outerContractSupIrreds 𝒜 a, R ⊆ R₁ ∪ R₂ := by
      intro R hR
      exact le_trans (hcov3 R hR) (Finset.union_subset (Finset.Subset.refl _) hsub3)
    have hlt := sum_card_filter_contract_lt_card_of_two_outer_cover ha hR₁ hR₂ hcov12
    have h1 := hno_lt R₁ hR₁
    have h2 := hno_lt R₂ hR₂
    omega
  exact ⟨Finset.sdiff_nonempty.mpr hnot1,
    Finset.sdiff_nonempty.mpr hnot2,
    Finset.sdiff_nonempty.mpr hnot3⟩

end TwoOuterUnionCover

end TruthMines.UnionClosed
