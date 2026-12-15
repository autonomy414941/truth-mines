import TruthMines.UnionClosed.QuotientInduction
import TruthMines.UnionClosed.AntimatroidDismantling

/-!
# Multi-Minimal Contraction-Difference Bounds, Witness Non-Comparability, and Maximal-JI Averaging

This leaf module strengthens the fixed-atom contraction-difference theory from
`TruthMines.UnionClosed.QuotientInduction` and connects it to `AntimatroidDismantling`:

1. **Non-Inductive Multi-Minimal Difference Bound (`|contractDiff| ≤ 2^r + 2(s - 1)`)
   (`minimalContractDiff`, `minimalContractDiff_nonempty_of_nonempty`, &
   `exists_supIrred_two_mul_le_of_card_contractDiff_le_two_pow_add_two_mul_min`)**:
   For any finite antimatroid `𝒜` with `r = (antimatroidAtoms 𝒜).card` singleton atoms, any fixed
   atom `{a} ∈ 𝒜`, and `s = (minimalContractDiff 𝒜 a).card` inclusion-minimal unlocked sets in
   `contractDiff 𝒜 a`, proves **with zero inductive hypotheses** that
   `(contractDiff 𝒜 a).card ≤ 2 ^ r + 2 * (s - 1)` implies `∃ Q ∈ J(𝒜), 2 * |↑Q| ≤ |𝒜|`.
2. **Bilateral Witness Non-Comparability & Minimal-Generator Incompatibility Obstruction
   (`minimalContractDiff_majority_in_contractDiff` &
   `counterexample_bilateral_witness_incompatibility`)**:
   In any hypothetical counterexample `𝒜` (`∀ Q ∈ J(𝒜), |𝒜| < 2 * |↑Q|`), proves that every
   `M ∈ minimalContractDiff 𝒜 a` appears in strictly more than half of `contractDiff 𝒜 a`
   (with spare slack `2 * |{Y ∈ 𝒜_{\bar{a}} : M ⊈ Y}|`), and that for every half-frequent
   join-irreducible `Q'` of `𝒜 / a` and every half-frequent join-irreducible `J₀` of `𝒜_{\bar{a}}`,
   `J₀` and `Q'` are strictly incomparable (`¬ J₀.val ⊆ Q'` and `¬ Q' ⊆ J₀.val`) and `¬ Q' ⊆ M`
   for all `M ∈ minimalContractDiff 𝒜 a`.
3. **Maximal Join-Irreducible Nonemptiness & Conditional Averaging Criterion
   (`maximalSupIrreds`, `maximalSupIrreds_nonempty_of_two_le_card`, &
   `exists_supIrred_two_mul_le_of_maximal_supIrred_sum_le`)**:
   Proves that `maximalSupIrreds 𝒜 = max_⊆(J(𝒜))` is nonempty whenever `2 ≤ 𝒜.card` and that
   whenever the unweighted maximal-join-irreducible sum satisfies
   `S_max(𝒜) = ∑_{Q ∈ max(J(𝒜))} (|𝒜| - 2 |↑Q|) ≥ 0`, `𝒜` admits a maximal join-irreducible
   `1/2`-witness (note: `S_max(𝒜) ≥ 0` is a sufficient regime criterion rather than a universal
   antimatroid invariant, as certified by `SmaxRefuter-16` at `n = 16, |𝒜| = 4,549, S_max = -1,023`
   and the sink-free `SinkFreeSmax-22` at `n = 22, |𝒜| = 20,162, S_max = -6,582`).
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped BigOperators Classical

section MinimalDiffAndMaximalAveraging

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-- The antichain of inclusion-minimal elements of `contractDiff 𝒜 a = (𝒜 / a) \ 𝒜_{\bar{a}}`. -/
noncomputable def minimalContractDiff (𝒜 : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  (contractDiff 𝒜 a).filter (fun M => ∀ Y' ∈ contractDiff 𝒜 a, ¬ Y' ⊂ M)

lemma minimalContractDiff_subset (𝒜 : Finset (Finset α)) (a : α) :
    minimalContractDiff 𝒜 a ⊆ contractDiff 𝒜 a :=
  Finset.filter_subset _ _

lemma minimalContractDiff_nonempty_of_nonempty {a : α}
    (hne : (contractDiff 𝒜 a).Nonempty) :
    (minimalContractDiff 𝒜 a).Nonempty := by
  rcases Finset.exists_min_image (contractDiff 𝒜 a) Finset.card hne with ⟨M, hM, hmin⟩
  refine ⟨M, Finset.mem_filter.mpr ⟨hM, ?_⟩⟩
  intro Y' hY' hss
  exact not_lt_of_ge (hmin Y' hY') (Finset.card_lt_card hss)

/-- **Non-Inductive Multi-Minimal Contraction-Difference Theorem
(`|contractDiff 𝒜 a| ≤ 2^r + 2(s - 1)`)**:
Let `{a} ∈ 𝒜` be any singleton atom of a finite antimatroid `𝒜` with `r = (antimatroidAtoms 𝒜).card`
atoms and `s = (minimalContractDiff 𝒜 a).card` inclusion-minimal sets in `contractDiff 𝒜 a`.
Whenever `(contractDiff 𝒜 a).card ≤ 2 ^ r + 2 * (s - 1)`, there exists `Q ∈ J(𝒜)` satisfying
`2 * (upperFilter Q).card ≤ 𝒜.card` unconditionally—with **zero** inductive hypotheses. -/
theorem exists_supIrred_two_mul_le_of_card_contractDiff_le_two_pow_add_two_mul_min
    [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hle_bound :
      (contractDiff 𝒜 a).card ≤
        2 ^ (antimatroidAtoms 𝒜).card + 2 * ((minimalContractDiff 𝒜 a).card - 1)) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases hd0 : (contractDiff 𝒜 a).card = 0
  · rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, _⟩
    exact exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha (Or.inl (by omega))
  · have hD_ne : (contractDiff 𝒜 a).Nonempty := Finset.card_pos.mp (by omega)
    rcases minimalContractDiff_nonempty_of_nonempty hD_ne with ⟨M, hM_minset⟩
    rcases Finset.mem_filter.mp hM_minset with ⟨hM_mem, hM_min⟩
    have hM_not𝒜 : M ∉ 𝒜 := (mem_contractDiff_iff.mp hM_mem).2.2
    have ha_atom : a ∈ antimatroidAtoms 𝒜 :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨{a}, ha, Finset.mem_singleton_self a⟩, ha⟩
    let A' := (antimatroidAtoms 𝒜).erase a
    let P := A'.powerset
    let S_other := (minimalContractDiff 𝒜 a).erase M
    have hP_sub : P ⊆ (antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y) := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      have hT_atoms : T ⊆ antimatroidAtoms 𝒜 :=
        le_trans hT (Finset.erase_subset a (antimatroidAtoms 𝒜))
      have hT_mem : T ∈ 𝒜 := subset_atoms_mem hT_atoms
      have ha_notT : a ∉ T := fun haT => Finset.notMem_erase a _ (hT haT)
      have hT_av : T ∈ antimatroidAvoid 𝒜 a := mem_antimatroidAvoid.mpr ⟨hT_mem, ha_notT⟩
      have hT_c : T ∈ antimatroidContract 𝒜 a := antimatroidAvoid_subset_contract ha hT_av
      have hnot_sub : ¬ M ⊆ T :=
        fun hMT => hM_not𝒜 (subset_atoms_mem (le_trans hMT hT_atoms))
      exact Finset.mem_filter.mpr ⟨hT_c, hnot_sub⟩
    have hS_sub : S_other ⊆ (antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y) := by
      intro M' hM'
      rcases Finset.mem_erase.mp hM' with ⟨hM'ne, hM'minset⟩
      rcases Finset.mem_filter.mp hM'minset with ⟨hM'D, hM'min⟩
      have hM'c : M' ∈ antimatroidContract 𝒜 a := (Finset.mem_sdiff.mp hM'D).1
      have hnot_sub : ¬ M ⊆ M' := by
        intro hMM'
        exact hM'min M hM_mem (lt_of_le_of_ne hMM' (Ne.symm hM'ne))
      exact Finset.mem_filter.mpr ⟨hM'c, hnot_sub⟩
    have hdisj : Disjoint P S_other := by
      rw [Finset.disjoint_left]
      intro T hT hTS
      rw [Finset.mem_powerset] at hT
      have hT_mem : T ∈ 𝒜 :=
        subset_atoms_mem (le_trans hT (Finset.erase_subset a (antimatroidAtoms 𝒜)))
      have hTD : T ∈ contractDiff 𝒜 a :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hTS).2).1
      exact (mem_contractDiff_iff.mp hTD).2.2 hT_mem
    have hunion_sub :
        P ∪ S_other ⊆ (antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y) :=
      Finset.union_subset hP_sub hS_sub
    have hcard_union :
        2 ^ A'.card + ((minimalContractDiff 𝒜 a).card - 1) ≤
          ((antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card := by
      have hP_card : P.card = 2 ^ A'.card := Finset.card_powerset A'
      have hS_card : S_other.card = (minimalContractDiff 𝒜 a).card - 1 :=
        Finset.card_erase_of_mem hM_minset
      rw [← hP_card, ← hS_card, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    have hA'_card : A'.card + 1 = (antimatroidAtoms 𝒜).card :=
      Finset.card_erase_add_one ha_atom
    have hpow_eq : 2 ^ (antimatroidAtoms 𝒜).card = 2 * 2 ^ A'.card := by
      rw [← hA'_card, pow_succ, Nat.mul_comm]
    have hle_compl :
        (contractDiff 𝒜 a).card ≤
          2 * ((antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card := by
      have hmul := Nat.mul_le_mul_left 2 hcard_union
      omega
    rcases exists_supIrred_two_mul_le_of_contractDiff_le_two_mul_compl ha hM_mem hM_min
        hle_compl with ⟨Q, hQi, _, hQle⟩
    exact ⟨Q, hQi, hQle⟩

/-- In any counterexample `𝒜` (`∀ Q ∈ J(𝒜), |𝒜| < 2 * |↑Q|`), every minimal unlocked set
`M ∈ minimalContractDiff 𝒜 a` appears in strictly more than half of `contractDiff 𝒜 a` (with
additional spare slack `2 * |{Y ∈ 𝒜_{\bar{a}} : ¬ M ⊆ Y}|`). -/
theorem minimalContractDiff_majority_in_contractDiff [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hfail : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card)
    {M : Finset α} (hM : M ∈ minimalContractDiff 𝒜 a) :
    2 * ((antimatroidAvoid 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card +
        2 * ((contractDiff 𝒜 a).filter (fun Z' => ¬ M ⊆ Z')).card <
      (contractDiff 𝒜 a).card ∧
      (contractDiff 𝒜 a).card <
        2 * ((contractDiff 𝒜 a).filter (fun Z' => M ⊆ Z')).card := by
  rcases Finset.mem_filter.mp hM with ⟨hM_mem, hM_min⟩
  have hgt_compl :
      2 * ((antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card <
        (contractDiff 𝒜 a).card := by
    by_contra hnot_lt
    rcases exists_supIrred_two_mul_le_of_contractDiff_le_two_mul_compl ha hM_mem hM_min
        (Nat.not_lt.mp hnot_lt) with ⟨Q, hQi, _, hQle⟩
    exact not_lt_of_ge hQle (hfail Q hQi)
  have hpartC_M :=
    card_filter_contract_eq_avoid_add_contractDiff ha M
  rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, _⟩
  have hpartC_tot :=
    Finset.card_filter_add_card_filter_not (s := antimatroidContract 𝒜 a)
      (p := fun Y => M ⊆ Y)
  have hpartB_tot :=
    Finset.card_filter_add_card_filter_not (s := antimatroidAvoid 𝒜 a)
      (p := fun Y => M ⊆ Y)
  have hpartD_tot :=
    Finset.card_filter_add_card_filter_not (s := contractDiff 𝒜 a)
      (p := fun Z' => M ⊆ Z')
  exact ⟨by omega, by omega⟩

/-- **Bilateral Witness Non-Comparability & Minimal-Generator Incompatibility Theorem**:
Suppose `𝒜` is a finite antimatroid in which every `Q ∈ J(𝒜)` violates `2 * |↑Q| ≤ |𝒜|`, and let
`{a} ∈ 𝒜` be any singleton atom. Then for every half-frequent join-irreducible `Q'` of
`antimatroidContract 𝒜 a`, every half-frequent join-irreducible `J₀` of `antimatroidAvoid 𝒜 a`,
and every `M ∈ minimalContractDiff 𝒜 a`:
1. `¬ J₀.val ⊆ Q'` (avoidance-side witness cannot sit below contraction-side witness),
2. `¬ Q' ⊆ J₀.val` (contraction-side witness cannot sit below avoidance-side witness), and
3. `¬ Q' ⊆ M` (contraction-side witness cannot sit below any minimal unlocked set of `contractDiff`). -/
theorem counterexample_bilateral_witness_incompatibility [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hfail : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card)
    {Q' : Finset α} (hQ'c : Q' ∈ antimatroidContract 𝒜 a)
    (hQ'irr : (removableElems (antimatroidContract 𝒜 a) Q').card = 1)
    (hQ'half :
      2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
        (antimatroidContract 𝒜 a).card)
    {J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a)} (hJ₀_irr : SupIrred J₀)
    (hJ₀_half : 2 * (upperFilter J₀).card ≤ (antimatroidAvoid 𝒜 a).card) :
    ¬ J₀.val ⊆ Q' ∧
      ¬ Q' ⊆ J₀.val ∧
        ∀ M ∈ minimalContractDiff 𝒜 a, ¬ Q' ⊆ M := by
  rcases fixed_atom_counterexample_obstruction ha hfail with ⟨_, hQ'_obs, hJ₀_obs⟩
  rcases hQ'_obs Q' hQ'c hQ'irr hQ'half with ⟨_, hQ'_av_gt, hQ'_diff_lt⟩
  rcases hJ₀_obs J₀ hJ₀_irr hJ₀_half with ⟨_, hJ₀_diff_gt⟩
  have h_av_J₀ :
      ((antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y)).card = (upperFilter J₀).card := by
    let f₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a) → Finset α := AntimatroidLattice.val
    have hf₀_inj : Set.InjOn f₀ ((upperFilter J₀) : Set _) :=
      fun _ _ _ _ h => AntimatroidLattice.ext h
    have hf₀_img :
        (upperFilter J₀).image f₀ = (antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y) := by
      ext Y
      simp only [f₀, Finset.mem_image, mem_upperFilter, Finset.mem_filter]
      exact ⟨fun ⟨Z, hZ, hZY⟩ => hZY ▸ ⟨Z.property, hZ⟩,
        fun ⟨hY, hJ₀Y⟩ => ⟨⟨Y, hY⟩, hJ₀Y, rfl⟩⟩
    rw [← hf₀_img, Finset.card_image_of_injOn hf₀_inj]
  refine ⟨?_, ?_, ?_⟩
  · intro hsub₁
    have hfilt_sub :
        (antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y) ⊆
          (antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y) := by
      intro Y hY
      rcases Finset.mem_filter.mp hY with ⟨hYav, hQ'Y⟩
      exact Finset.mem_filter.mpr ⟨hYav, le_trans hsub₁ hQ'Y⟩
    have hcard_le := Finset.card_le_card hfilt_sub
    omega
  · intro hsub₂
    have hfilt_sub :
        (contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z') ⊆
          (contractDiff 𝒜 a).filter (fun Z' => Q' ⊆ Z') := by
      intro Z' hZ'
      rcases Finset.mem_filter.mp hZ' with ⟨hZ'D, hJ₀Z'⟩
      exact Finset.mem_filter.mpr ⟨hZ'D, le_trans hsub₂ hJ₀Z'⟩
    have hcard_le := Finset.card_le_card hfilt_sub
    omega
  · intro M hM hsub₃
    have hM_maj := (minimalContractDiff_majority_in_contractDiff ha hfail hM).2
    have hfilt_sub :
        (contractDiff 𝒜 a).filter (fun Z' => M ⊆ Z') ⊆
          (contractDiff 𝒜 a).filter (fun Z' => Q' ⊆ Z') := by
      intro Z' hZ'
      rcases Finset.mem_filter.mp hZ' with ⟨hZ'D, hMZ'⟩
      exact Finset.mem_filter.mpr ⟨hZ'D, le_trans hsub₃ hMZ'⟩
    have hcard_le := Finset.card_le_card hfilt_sub
    omega

/-- The antichain `max_⊆(J(𝒜))` of inclusion-maximal join-irreducible elements of `𝒜`. -/
noncomputable def maximalSupIrreds (𝒜 : Finset (Finset α)) [IsAntimatroid 𝒜] :
    Finset (AntimatroidLattice 𝒜) :=
  Finset.univ.filter (fun Q : AntimatroidLattice 𝒜 =>
    SupIrred Q ∧ ∀ W : AntimatroidLattice 𝒜, SupIrred W → ¬ Q < W)

/-- Whenever `2 ≤ 𝒜.card`, `maximalSupIrreds 𝒜` is nonempty. -/
theorem maximalSupIrreds_nonempty_of_two_le_card [h𝒜 : IsAntimatroid 𝒜]
    (hcard : 2 ≤ 𝒜.card) :
    (maximalSupIrreds 𝒜).Nonempty := by
  have hex_ne : ∃ X ∈ 𝒜, X ≠ (∅ : Finset α) := by
    by_contra hno
    push Not at hno
    have hsub : 𝒜 ⊆ {∅} := fun X hX => Finset.mem_singleton.mpr (hno X hX)
    have hle1 : 𝒜.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
    omega
  rcases hex_ne with ⟨X₀, hX₀, hX₀_ne⟩
  rcases exists_accessible_subset_card X₀.card X₀ hX₀ rfl 1
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX₀_ne))
    with ⟨A₀, hA₀_mem, _, hA₀_card⟩
  rcases Finset.card_eq_one.mp hA₀_card with ⟨a, rfl⟩
  let Q₀ : AntimatroidLattice 𝒜 := ⟨{a}, hA₀_mem⟩
  have hQ₀_irr : SupIrred Q₀ := by
    rw [antimatroid_supIrred_iff]
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext e
    simp only [Q₀, removableElems, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, by simpa using h𝒜.empty_mem⟩
  let Jset : Finset (AntimatroidLattice 𝒜) :=
    Finset.univ.filter (fun Q : AntimatroidLattice 𝒜 => SupIrred Q)
  have hJ_ne : Jset.Nonempty := ⟨Q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ Q₀, hQ₀_irr⟩⟩
  rcases Finset.exists_max_image Jset (fun Q => Q.val.card) hJ_ne with ⟨Q, hQJ, hQmax⟩
  have hQ_irr : SupIrred Q := (Finset.mem_filter.mp hQJ).2
  refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ_irr, ?_⟩⟩
  intro W hW_irr hlt
  have hWJ : W ∈ Jset := Finset.mem_filter.mpr ⟨Finset.mem_univ W, hW_irr⟩
  rw [antimatroid_lt_iff] at hlt
  exact not_lt_of_ge (hQmax W hWJ) (Finset.card_lt_card hlt)

/-- **Conditional Maximal Join-Irreducible Averaging Criterion**:
If `2 ≤ 𝒜.card` and the unweighted sum of `2 * |↑Q|` across `Q ∈ maximalSupIrreds 𝒜` is at most
`|maximalSupIrreds 𝒜| * |𝒜|` (equivalently `S_max(𝒜) = ∑_{Q ∈ max(J(𝒜))} (|𝒜| - 2 |↑Q|) ≥ 0`),
then `𝒜` contains an inclusion-maximal join-irreducible `1/2`-witness `Q`. (Unlike general
persistence across `𝒜_ā ⊂ 𝒜 / a`, `S_max(𝒜) ≥ 0` does not hold for all finite antimatroids; see
`SmaxRefuter-16` and `SinkFreeSmax-22` in `certificates/frankl-union-closed/verify.py`.) -/
theorem exists_supIrred_two_mul_le_of_maximal_supIrred_sum_le [IsAntimatroid 𝒜]
    (hcard : 2 ≤ 𝒜.card)
    (hsum :
      2 * ∑ Q ∈ maximalSupIrreds 𝒜, (upperFilter Q).card ≤
        (maximalSupIrreds 𝒜).card * 𝒜.card) :
    ∃ Q ∈ maximalSupIrreds 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  have hM_ne := maximalSupIrreds_nonempty_of_two_le_card hcard
  by_contra hno
  push Not at hno
  have hgt_each :
      ∀ Q ∈ maximalSupIrreds 𝒜, 𝒜.card + 1 ≤ 2 * (upperFilter Q).card := by
    intro Q hQM
    have hQi : SupIrred Q := (Finset.mem_filter.mp hQM).2.1
    have hlt := hno Q hQM hQi
    omega
  have hsum_gt :
      (maximalSupIrreds 𝒜).card * (𝒜.card + 1) ≤
        ∑ Q ∈ maximalSupIrreds 𝒜, 2 * (upperFilter Q).card := by
    calc
      (maximalSupIrreds 𝒜).card * (𝒜.card + 1) =
          ∑ _Q ∈ maximalSupIrreds 𝒜, (𝒜.card + 1) := by simp
      _ ≤ ∑ Q ∈ maximalSupIrreds 𝒜, 2 * (upperFilter Q).card :=
          Finset.sum_le_sum hgt_each
  have htwo_sum :
      2 * ∑ Q ∈ maximalSupIrreds 𝒜, (upperFilter Q).card =
        ∑ Q ∈ maximalSupIrreds 𝒜, 2 * (upperFilter Q).card := by
    simp only [Nat.two_mul]
    rw [Finset.sum_add_distrib]
  rw [← htwo_sum] at hsum_gt
  have hM_pos : 1 ≤ (maximalSupIrreds 𝒜).card := Finset.card_pos.mpr hM_ne
  have hstrict :
      (maximalSupIrreds 𝒜).card * 𝒜.card <
        (maximalSupIrreds 𝒜).card * (𝒜.card + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- **Fixed-Atom Monotone Witness Persistence Reduction**:
For any singleton atom `{a} ∈ 𝒜` of a finite antimatroid `𝒜`: if `antimatroidContract 𝒜 a` admits
a half-frequent join-irreducible `Q'` (by inductive hypothesis when `2 ≤ |𝒜 / a|`) and—whenever
all half-frequent join-irreducibles of `𝒜 / a` lie inside `antimatroidAvoid 𝒜 a` and
`2 ≤ |𝒜_{\bar{a}}|`—`antimatroidAvoid 𝒜 a` admits a half-frequent join-irreducible `J₀` that
remains half-frequent in `𝒜 / a`, then `∃ Q ∈ J(𝒜)` satisfies `2 * |↑Q| ≤ |𝒜|`. -/
theorem exists_supIrred_two_mul_le_of_monotone_witness_persistence [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (ihC :
      2 ≤ (antimatroidContract 𝒜 a).card →
        ∃ Q' ∈ antimatroidContract 𝒜 a,
          (removableElems (antimatroidContract 𝒜 a) Q').card = 1 ∧
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
              (antimatroidContract 𝒜 a).card)
    (hpersist :
      2 ≤ (antimatroidAvoid 𝒜 a).card →
        (antimatroidAvoid 𝒜 a).card < (antimatroidContract 𝒜 a).card →
        (∀ R ∈ antimatroidContract 𝒜 a,
          (removableElems (antimatroidContract 𝒜 a) R).card = 1 →
          2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card ≤
            (antimatroidContract 𝒜 a).card →
          R ∈ antimatroidAvoid 𝒜 a) →
        ∃ J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a),
          SupIrred J₀ ∧
            2 * (upperFilter J₀).card ≤ (antimatroidAvoid 𝒜 a).card ∧
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤
              (antimatroidContract 𝒜 a).card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases hCB : (antimatroidContract 𝒜 a).card ≤ (antimatroidAvoid 𝒜 a).card
  · exact exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha (Or.inl hCB)
  · have hlt_CB : (antimatroidAvoid 𝒜 a).card < (antimatroidContract 𝒜 a).card :=
      Nat.lt_of_not_ge hCB
    have hB_pos : 1 ≤ (antimatroidAvoid 𝒜 a).card :=
      Finset.card_pos.mpr ⟨∅, mem_antimatroidAvoid.mpr ⟨h𝒜.empty_mem, Finset.notMem_empty a⟩⟩
    have hC_ge2 : 2 ≤ (antimatroidContract 𝒜 a).card := by omega
    by_cases hB1 : (antimatroidAvoid 𝒜 a).card = 1
    · rcases ihC hC_ge2 with ⟨Q', hQ'c, hQ'irr, hQ'half⟩
      have hB_eq : antimatroidAvoid 𝒜 a = {∅} := by
        rcases Finset.card_eq_one.mp hB1 with ⟨E₀, hE₀⟩
        have hemp : (∅ : Finset α) ∈ antimatroidAvoid 𝒜 a :=
          mem_antimatroidAvoid.mpr ⟨h𝒜.empty_mem, Finset.notMem_empty a⟩
        rw [hE₀, Finset.mem_singleton] at hemp
        subst hemp
        exact hE₀
      have hQ'_ne : Q' ≠ ∅ := by
        intro hemp
        rw [hemp] at hQ'irr
        simp [removableElems] at hQ'irr
      have hQ'_not𝒜 : Q' ∉ 𝒜 := by
        intro hQ'in
        have ha_not : a ∉ Q' := (mem_antimatroidContract_iff.mp hQ'c).1
        have h_inB : Q' ∈ antimatroidAvoid 𝒜 a := mem_antimatroidAvoid.mpr ⟨hQ'in, ha_not⟩
        rw [hB_eq, Finset.mem_singleton] at h_inB
        exact hQ'_ne h_inB
      exact exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha
        (Or.inr ⟨Q', hQ'c, hQ'irr, hQ'half, Or.inl hQ'_not𝒜⟩)
    · have hB_ge2 : 2 ≤ (antimatroidAvoid 𝒜 a).card := by omega
      by_cases hex_out :
          ∃ R ∈ antimatroidContract 𝒜 a,
            (removableElems (antimatroidContract 𝒜 a) R).card = 1 ∧
              2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card ≤
                (antimatroidContract 𝒜 a).card ∧
              R ∉ antimatroidAvoid 𝒜 a
      · rcases hex_out with ⟨R, hRc, hRirr, hRhalf, hRnotB⟩
        have hRnot𝒜 : R ∉ 𝒜 := fun hR𝒜 =>
          hRnotB (mem_antimatroidAvoid.mpr ⟨hR𝒜, (mem_antimatroidContract_iff.mp hRc).1⟩)
        exact exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha
          (Or.inr ⟨R, hRc, hRirr, hRhalf, Or.inl hRnot𝒜⟩)
      · have hall_inB :
            ∀ R ∈ antimatroidContract 𝒜 a,
              (removableElems (antimatroidContract 𝒜 a) R).card = 1 →
              2 * ((antimatroidContract 𝒜 a).filter (fun Z' => R ⊆ Z')).card ≤
                (antimatroidContract 𝒜 a).card →
              R ∈ antimatroidAvoid 𝒜 a := by
          intro R hRc hRirr hRhalf
          by_contra hnot
          exact hex_out ⟨R, hRc, hRirr, hRhalf, hnot⟩
        rcases hpersist hB_ge2 hlt_CB hall_inB with ⟨J₀, hJ₀_irr, hJ₀_halfB, hJ₀_halfC⟩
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

end MinimalDiffAndMaximalAveraging

end TruthMines.UnionClosed
