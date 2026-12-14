import TruthMines.UnionClosed.WitnessBounds

/-!
# Feasible-Set Quotient Lifting, Atom-Contraction Balance, and Coatom Seesaw Closure

This leaf module develops the inductive minor machinery on finite antimatroids `𝒜` targeting
unconditional `1/2` closure across universally cyclically locked antimatroids (`J(𝒜) ∩ D(𝒜) = ∅`):

1. **General Feasible-Set Quotient Antimatroid & Join-Irreducible Lifting
   (`isAntimatroid_quotient_of_mem` & `exists_supIrred_sup_eq_of_quotient`)**:
   For *any* feasible set `S ∈ 𝒜`, the quotient family `𝒜 / S = {X \ S : X ∈ 𝒜, S ⊆ X}` is a
   finite antimatroid of cardinality `|↑_𝒜 S|`, and every join-irreducible `R' ∈ J(𝒜 / S)` lifts
   to a join-irreducible `Q ∈ J(𝒜)` satisfying `(S ⊔ Q).val = S ∪ R'` and
   `|↑_𝒜 (S ⊔ Q)| = |↑_{𝒜/S} R'|`.
2. **Fixed-Atom Contraction Difference Decomposition, Non-Inductive `|contractDiff| ≤ 2^r`
   Closure, Unique-Atom Reduction & Bilateral Pinch Obstruction
   (`supIrred_contract_of_minimal_notMem_avoid`, `supIrred_contract_erase_of_mem_atom`,
   `exists_supIrred_two_mul_le_of_contractDiff_le_two_mul_compl`,
   `exists_supIrred_two_mul_le_of_card_contractDiff_le_two_pow_atoms`,
   `exists_supIrred_two_mul_lt_of_unique_atom`,
   `exists_supIrred_two_mul_le_of_fixed_atom_card_contractDiff_le_four`, &
   `fixed_atom_counterexample_obstruction`)**:
   For any fixed atom `{a} ∈ 𝒜`, proves that non-atomic `a`-containing join-irreducibles of `𝒜`
   biject onto `J(𝒜 / a) \ 𝒜_{\bar{a}}` via `Q ↦ Q.erase a`, decomposes `𝒜 / a` disjointly into
   `𝒜_{\bar{a}} ⊔ contractDiff 𝒜 a`, proves **with zero inductive hypotheses** that `2 |↑Q| ≤ |𝒜|`
   holds whenever `|contractDiff 𝒜 a| ≤ 2 |{Y ∈ 𝒜 / a : M ⊈ Y}|` for a minimal `M ∈ contractDiff`
   (closing `|contractDiff 𝒜 a| ≤ 2^r` where `r = |antimatroidAtoms 𝒜|`, hence `≤ 2` for all `r ≥ 1`
   and `≤ 4` for all `r ≥ 2` without any inductive hypothesis), reduces `r = 1` for arbitrary
   `|contractDiff|` to `𝒜 / a` alone (`𝒜_{\bar{a}} = {∅}`), and isolates the bilateral pinch
   obstruction for `|contractDiff 𝒜 a| > 2^r` (`r ≥ 2`).
3. **Top-Removable Coatom Degree `≤ 2` Specialization (Joshi–Waphare Theorem 1.3(A)), Non-Atom
   Coatom Existence & Coatom Seesaw (`exists_supIrred_two_mul_le_of_card_removable_top_le_two`,
   `exists_nonAtom_mem_removable_top_of_exists_not_singleton`, &
   `exists_supIrred_two_mul_le_of_coatom_seesaw`)**:
   Proves that no proper feasible set contains `removableElems 𝒜 (⋃ 𝒜)`, recovers the `|rem(E)| ≤ 2`
   antimatroid specialization of Joshi–Waphare (2019), Theorem 1.3(A), guarantees a non-atom
   top-removable element `u ∈ removableElems 𝒜 (⋃ 𝒜)` on every non-Boolean antimatroid, and
   establishes the coatom seesaw dichotomy between `𝒜_u` and `antimatroidAvoid 𝒜 u`.
-/

namespace TruthMines.UnionClosed

open scoped Classical

section QuotientAndCoatomInduction

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-! ### General Feasible-Set Quotient Antimatroid and Join-Irreducible Lifting -/

/-- The quotient family `𝒜 / S = {X \ S : X ∈ 𝒜, S ⊆ X}` above a feasible set `S`. -/
noncomputable def antimatroidQuotient (𝒜 : Finset (Finset α)) (S : Finset α) :
    Finset (Finset α) :=
  (𝒜.filter (fun X => S ⊆ X)).image (fun X => X \ S)

lemma mem_antimatroidQuotient_iff {S Y : Finset α} :
    Y ∈ antimatroidQuotient 𝒜 S ↔ Disjoint Y S ∧ S ∪ Y ∈ 𝒜 := by
  unfold antimatroidQuotient
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨X, ⟨hX𝒜, hSX⟩, rfl⟩
    refine ⟨Finset.sdiff_disjoint, ?_⟩
    rwa [Finset.union_sdiff_of_subset hSX]
  · rintro ⟨hdisj, hunion⟩
    refine ⟨S ∪ Y, ⟨hunion, Finset.subset_union_left⟩, ?_⟩
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hzS | hzY, hnotS⟩
      · exact False.elim (hnotS hzS)
      · exact hzY
    · intro hzY
      exact ⟨Or.inr hzY, Finset.disjoint_left.mp hdisj hzY⟩

lemma card_antimatroidQuotient [IsAntimatroid 𝒜] (S : AntimatroidLattice 𝒜) :
    (antimatroidQuotient 𝒜 S.val).card = (upperFilter S).card := by
  have hinj :
      Set.InjOn (fun X : Finset α => X \ S.val)
        ((𝒜.filter (fun X => S.val ⊆ X)) : Set (Finset α)) := by
    intro X₁ hX₁ X₂ hX₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_filter] at hX₁ hX₂
    rw [← Finset.union_sdiff_of_subset hX₁.2, heq, Finset.union_sdiff_of_subset hX₂.2]
  rw [antimatroidQuotient, Finset.card_image_of_injOn hinj]
  let f : AntimatroidLattice 𝒜 → Finset α := AntimatroidLattice.val
  have hf_inj : Set.InjOn f ((upperFilter S) : Set (AntimatroidLattice 𝒜)) :=
    fun _ _ _ _ h => AntimatroidLattice.ext h
  have hf_img : (upperFilter S).image f = 𝒜.filter (fun X => S.val ⊆ X) := by
    ext X
    simp only [f, Finset.mem_image, mem_upperFilter, Finset.mem_filter]
    constructor
    · rintro ⟨Z, hSZ, rfl⟩
      exact ⟨Z.property, hSZ⟩
    · rintro ⟨hX𝒜, hSX⟩
      exact ⟨⟨X, hX𝒜⟩, hSX, rfl⟩
  rw [← hf_img, Finset.card_image_of_injOn hf_inj]

/-- For every feasible set `S ∈ 𝒜`, `antimatroidQuotient 𝒜 S` is a finite antimatroid. -/
theorem isAntimatroid_quotient_of_mem [h𝒜 : IsAntimatroid 𝒜]
    {S : Finset α} (hS : S ∈ 𝒜) :
    IsAntimatroid (antimatroidQuotient 𝒜 S) where
  empty_mem := mem_antimatroidQuotient_iff.mpr ⟨Finset.disjoint_empty_left S, by simpa using hS⟩
  union_mem := by
    intro X Y hX hY
    rcases mem_antimatroidQuotient_iff.mp hX with ⟨hdX, huX⟩
    rcases mem_antimatroidQuotient_iff.mp hY with ⟨hdY, huY⟩
    rw [mem_antimatroidQuotient_iff]
    refine ⟨Finset.disjoint_union_left.mpr ⟨hdX, hdY⟩, ?_⟩
    have hu : S ∪ (X ∪ Y) = (S ∪ X) ∪ (S ∪ Y) := by
      ext z; simp; tauto
    rw [hu]
    exact h𝒜.union_mem huX huY
  accessible := by
    intro Y hY hYne
    rcases mem_antimatroidQuotient_iff.mp hY with ⟨hdY, huY⟩
    let T : Finset (Finset α) := 𝒜.filter (fun W => S ⊆ W ∧ W ⊂ S ∪ Y)
    have hT_ne : T.Nonempty := by
      refine ⟨S, Finset.mem_filter.mpr ⟨hS, subset_rfl, ?_⟩⟩
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, ?_⟩
      intro heq
      rcases hYne with ⟨u, huY_mem⟩
      have huS : u ∈ S := heq ▸ Finset.mem_union_right S huY_mem
      exact Finset.disjoint_left.mp hdY huY_mem huS
    rcases Finset.exists_max_image T Finset.card hT_ne with ⟨W, hWT, hWmax⟩
    rcases Finset.mem_filter.mp hWT with ⟨hW𝒜, hSW, hWss⟩
    rcases exists_insert_mem_of_not_subset hW𝒜 huY hWss.not_subset with
      ⟨e, he_sdiff, hinsW⟩
    rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_union, he_notW⟩
    have he_notS : e ∉ S := fun h => he_notW (hSW h)
    have heY : e ∈ Y := (Finset.mem_union.mp he_union).resolve_left he_notS
    have hins_sub : insert e W ⊆ S ∪ Y :=
      Finset.insert_subset_iff.mpr ⟨he_union, hWss.subset⟩
    have hins_eq : insert e W = S ∪ Y := by
      by_contra hne
      have hss' : insert e W ⊂ S ∪ Y := lt_of_le_of_ne hins_sub hne
      have hinT' : insert e W ∈ T :=
        Finset.mem_filter.mpr ⟨hinsW, le_trans hSW (Finset.subset_insert e W), hss'⟩
      have hlt_card : W.card < (insert e W).card := by simp [he_notW]
      exact not_lt_of_ge (hWmax (insert e W) hinT') hlt_card
    refine ⟨e, heY, mem_antimatroidQuotient_iff.mpr ⟨?_, ?_⟩⟩
    · exact Finset.disjoint_of_subset_left (Finset.erase_subset e Y) hdY
    · have heqW : S ∪ Y.erase e = W := by
        ext z
        by_cases hze : z = e
        · subst hze
          simp [he_notS, he_notW]
        · have hz : z ∈ insert e W ↔ z ∈ S ∪ Y := by rw [hins_eq]
          simp [Finset.mem_insert, Finset.mem_union, Finset.mem_erase, hze] at hz ⊢
          exact hz.symm
      rw [heqW]
      exact hW𝒜

/-- **Quotient Join-Irreducible Join-Exact Lifting Theorem**:
For any feasible set `S ∈ 𝒜` and any join-irreducible `R'` of the quotient antimatroid
`antimatroidQuotient 𝒜 S.val` (`(removableElems (antimatroidQuotient 𝒜 S.val) R').card = 1`),
there exists a join-irreducible `Q` of `𝒜` such that `(S ⊔ Q).val = S.val ∪ R'` and
`(upperFilter (S ⊔ Q)).card = |{Z' ∈ 𝒜 / S : R' ⊆ Z'}|`. -/
theorem exists_supIrred_sup_eq_of_quotient [h𝒜 : IsAntimatroid 𝒜]
    (S : AntimatroidLattice 𝒜)
    {R' : Finset α} (hR'_mem : R' ∈ antimatroidQuotient 𝒜 S.val)
    (hR'_irr : (removableElems (antimatroidQuotient 𝒜 S.val) R').card = 1) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧ (S ⊔ Q).val = S.val ∪ R' ∧
        (upperFilter (S ⊔ Q)).card =
          ((antimatroidQuotient 𝒜 S.val).filter (fun Z' => R' ⊆ Z')).card := by
  have hQ_inst : IsAntimatroid (antimatroidQuotient 𝒜 S.val) :=
    isAntimatroid_quotient_of_mem S.property
  rcases mem_antimatroidQuotient_iff.mp hR'_mem with ⟨hdR', huSR'⟩
  rcases Finset.card_eq_one.mp hR'_irr with ⟨v, hremR'⟩
  have hv_rem : v ∈ removableElems (antimatroidQuotient 𝒜 S.val) R' := by
    rw [hremR']; simp
  have hvR' : v ∈ R' := (Finset.mem_filter.mp hv_rem).1
  have hv_notS : v ∉ S.val := Finset.disjoint_left.mp hdR' hvR'
  let Cand : Finset (Finset α) :=
    𝒜.filter (fun X => v ∈ X ∧ X ⊆ S.val ∪ R')
  have hCand_ne : Cand.Nonempty :=
    ⟨S.val ∪ R', Finset.mem_filter.mpr ⟨huSR', Finset.mem_union_right S.val hvR', subset_rfl⟩⟩
  rcases Finset.exists_min_image Cand Finset.card hCand_ne with ⟨M, hMCand, hMmin⟩
  rcases Finset.mem_filter.mp hMCand with ⟨hM𝒜, hvM, hMsub⟩
  have hmin_v : ∀ Y ∈ 𝒜, Y ⊂ M → v ∉ Y := by
    intro Y hY hYM hvY
    have hYCand : Y ∈ Cand :=
      Finset.mem_filter.mpr ⟨hY, hvY, le_trans hYM.subset hMsub⟩
    exact not_lt_of_ge (hMmin Y hYCand) (Finset.card_lt_card hYM)
  let Q : AntimatroidLattice 𝒜 := ⟨M, hM𝒜⟩
  have hQ_irr : SupIrred Q := (supIrred_of_minimal_containing hM𝒜 hvM hmin_v).2
  have hSQ_eq : (S ⊔ Q).val = S.val ∪ R' := by
    rw [antimatroid_sup_val]
    have hsub_u : S.val ∪ M ⊆ S.val ∪ R' :=
      Finset.union_subset Finset.subset_union_left hMsub
    let W' : Finset α := (S.val ∪ M) \ S.val
    have hW'_mem : W' ∈ antimatroidQuotient 𝒜 S.val := by
      rw [mem_antimatroidQuotient_iff]
      refine ⟨Finset.sdiff_disjoint, ?_⟩
      rw [Finset.union_sdiff_of_subset Finset.subset_union_left]
      exact h𝒜.union_mem S.property hM𝒜
    have hW'_sub : W' ⊆ R' := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hzSM, hznotS⟩
      exact (Finset.mem_union.mp (hsub_u hzSM)).resolve_left hznotS
    have hvW' : v ∈ W' :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right S.val hvM, hv_notS⟩
    have hW'_eq : W' = R' := by
      by_contra hne
      have hW'_ss : W' ⊂ R' := lt_of_le_of_ne hW'_sub hne
      let T' : Finset (Finset α) :=
        (antimatroidQuotient 𝒜 S.val).filter (fun U' => W' ⊆ U' ∧ U' ⊂ R')
      have hT'_ne : T'.Nonempty :=
        ⟨W', Finset.mem_filter.mpr ⟨hW'_mem, subset_rfl, hW'_ss⟩⟩
      rcases Finset.exists_max_image T' Finset.card hT'_ne with ⟨U', hU'T', hU'max⟩
      rcases Finset.mem_filter.mp hU'T' with ⟨hU'mem, hW'U', hU'ss⟩
      rcases @exists_insert_mem_of_not_subset _ _ hQ_inst _ _ hU'mem hR'_mem hU'ss.not_subset with
        ⟨e, he_sdiff, hinsU'⟩
      rcases Finset.mem_sdiff.mp he_sdiff with ⟨heR', he_notU'⟩
      have hins_sub : insert e U' ⊆ R' :=
        Finset.insert_subset_iff.mpr ⟨heR', hU'ss.subset⟩
      have hins_eq : insert e U' = R' := by
        by_contra hne'
        have hss' : insert e U' ⊂ R' := lt_of_le_of_ne hins_sub hne'
        have hinT' : insert e U' ∈ T' :=
          Finset.mem_filter.mpr ⟨hinsU', le_trans hW'U' (Finset.subset_insert e U'), hss'⟩
        have hlt_c : U'.card < (insert e U').card := by simp [he_notU']
        exact not_lt_of_ge (hU'max (insert e U') hinT') hlt_c
      have her_eq : R'.erase e = U' := by
        rw [← hins_eq, Finset.erase_insert he_notU']
      have he_rem : e ∈ removableElems (antimatroidQuotient 𝒜 S.val) R' :=
        Finset.mem_filter.mpr ⟨heR', her_eq ▸ hU'mem⟩
      rw [hremR', Finset.mem_singleton] at he_rem
      exact he_notU' (he_rem ▸ hW'U' hvW')
    calc
      S.val ∪ M = S.val ∪ W' :=
        (Finset.union_sdiff_of_subset (s := S.val) (t := S.val ∪ M)
          Finset.subset_union_left).symm
      _ = S.val ∪ R' := by rw [hW'_eq]
  have hcard_eq :
      (upperFilter (S ⊔ Q)).card =
        ((antimatroidQuotient 𝒜 S.val).filter (fun Z' => R' ⊆ Z')).card := by
    let F' := (antimatroidQuotient 𝒜 S.val).filter (fun Z' => R' ⊆ Z')
    let g : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
      if h : S.val ∪ Z' ∈ 𝒜 then ⟨S.val ∪ Z', h⟩ else S
    have hg_inj : Set.InjOn g (F' : Set (Finset α)) := by
      intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
      rcases mem_antimatroidQuotient_iff.mp hZ₁.1 with ⟨hd₁, hu₁⟩
      rcases mem_antimatroidQuotient_iff.mp hZ₂.1 with ⟨hd₂, hu₂⟩
      have hv_eq : S.val ∪ Z₁ = S.val ∪ Z₂ := by
        have := congrArg AntimatroidLattice.val heq
        simpa [g, hu₁, hu₂] using this
      ext z
      by_cases hzS : z ∈ S.val
      · simp [Finset.disjoint_right.mp hd₁ hzS, Finset.disjoint_right.mp hd₂ hzS]
      · have hmem : z ∈ S.val ∪ Z₁ ↔ z ∈ S.val ∪ Z₂ := by rw [hv_eq]
        simpa [Finset.mem_union, hzS] using hmem
    have hg_img : F'.image g = upperFilter (S ⊔ Q) := by
      ext Z
      simp only [F', Finset.mem_image, Finset.mem_filter, mem_upperFilter]
      constructor
      · rintro ⟨Z', ⟨hZ'q, hR'Z'⟩, rfl⟩
        rcases mem_antimatroidQuotient_iff.mp hZ'q with ⟨_, huZ'⟩
        simp only [g, huZ', ↓reduceDIte]
        change (S ⊔ Q).val ⊆ S.val ∪ Z'
        rw [hSQ_eq]
        exact Finset.union_subset_union subset_rfl hR'Z'
      · intro hSQZ
        change (S ⊔ Q).val ⊆ Z.val at hSQZ
        rw [hSQ_eq] at hSQZ
        have hSZ : S.val ⊆ Z.val := le_trans Finset.subset_union_left hSQZ
        have hZ'_mem : Z.val \ S.val ∈ antimatroidQuotient 𝒜 S.val := by
          rw [mem_antimatroidQuotient_iff]
          refine ⟨Finset.sdiff_disjoint, ?_⟩
          rw [Finset.union_sdiff_of_subset hSZ]
          exact Z.property
        have hR'_sub : R' ⊆ Z.val \ S.val := by
          intro z hzR'
          exact Finset.mem_sdiff.mpr
            ⟨hSQZ (Finset.mem_union_right S.val hzR'), Finset.disjoint_left.mp hdR' hzR'⟩
        have hu_er : S.val ∪ (Z.val \ S.val) ∈ 𝒜 := by
          rw [Finset.union_sdiff_of_subset hSZ]
          exact Z.property
        refine ⟨Z.val \ S.val, ⟨hZ'_mem, hR'_sub⟩, ?_⟩
        simp only [g, hu_er, ↓reduceDIte]
        exact AntimatroidLattice.ext (Finset.union_sdiff_of_subset hSZ)
    change _ = F'.card
    rw [← hg_img, Finset.card_image_of_injOn hg_inj]
  exact ⟨Q, hQ_irr, hSQ_eq, hcard_eq⟩

/-! ### Atom-Contraction Minimal Difference & Compatible-Witness Balance -/

/-- **Minimal Contraction-Difference Join-Irreducible Theorem**:
For any atom `{a} ∈ 𝒜`, every inclusion-minimal element `M'` of
`(antimatroidContract 𝒜 a) \ 𝒜` is join-irreducible in `antimatroidContract 𝒜 a` (because two
distinct removable elements would place `M'.erase e₁` and `M'.erase e₂` in `𝒜`, whose union `M'`
would lie in `𝒜`). -/
theorem supIrred_contract_of_minimal_notMem_avoid [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {M' : Finset α} (hM'_mem : M' ∈ antimatroidContract 𝒜 a)
    (hM'_not : M' ∉ 𝒜)
    (hM'_min : ∀ Y' ∈ antimatroidContract 𝒜 a, Y' ⊂ M' → Y' ∈ 𝒜) :
    (removableElems (antimatroidContract 𝒜 a) M').card = 1 := by
  have hC : IsAntimatroid (antimatroidContract 𝒜 a) :=
    isAntimatroid_contract_of_singleton_mem ha
  have hM'_ne : M'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hM'_not (hemp ▸ h𝒜.empty_mem)
  rcases hC.accessible hM'_mem hM'_ne with ⟨r, hrM', hr_er⟩
  rw [Finset.card_eq_one]
  refine ⟨r, ?_⟩
  ext e
  simp only [removableElems, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨heM', he_er⟩
    by_contra hne
    have hss_r : M'.erase r ⊂ M' := Finset.erase_ssubset hrM'
    have hss_e : M'.erase e ⊂ M' := Finset.erase_ssubset heM'
    have h1 : M'.erase r ∈ 𝒜 := hM'_min (M'.erase r) hr_er hss_r
    have h2 : M'.erase e ∈ 𝒜 := hM'_min (M'.erase e) he_er hss_e
    have hu_eq : M'.erase r ∪ M'.erase e = M' := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨_, hz⟩ | ⟨_, hz⟩) <;> exact hz
      · intro hz
        by_cases hzr : z = r
        · subst hzr
          exact Or.inr ⟨Ne.symm hne, hz⟩
        · exact Or.inl ⟨hzr, hz⟩
    exact hM'_not (hu_eq ▸ h𝒜.union_mem h1 h2)
  · rintro rfl
    exact ⟨hrM', hr_er⟩

/-- **Atom-Contraction / Avoidance Balance Half-Size Lifting Theorem**:
Let `{a} ∈ 𝒜` be an atom of a finite antimatroid `𝒜`, and let `Q'` be a join-irreducible of the
contracted antimatroid `antimatroidContract 𝒜 a`. Whenever the `𝒜 / a` slack of `Q'` absorbs its
`antimatroidAvoid 𝒜 a` contribution
(`2 * |{Z' ∈ 𝒜 / a : Q' ⊆ Z'}| + 2 * (if Q' ∈ 𝒜 then |{Y ∈ 𝒜_{\bar{a}} : Q' ⊆ Y}| else 0) ≤ |𝒜|`),
`Q'` lifts (either as `insert a Q'` when `Q' ∉ 𝒜`, or as `Q'` itself when `Q' ∈ 𝒜`) to a
join-irreducible `Q` of `𝒜` satisfying `2 * (upperFilter Q).card ≤ 𝒜.card`. -/
theorem exists_supIrred_two_mul_le_of_contract_avoid_balance [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {Q' : Finset α} (hQ'_mem : Q' ∈ antimatroidContract 𝒜 a)
    (hQ'_irr : (removableElems (antimatroidContract 𝒜 a) Q').card = 1)
    (hbal :
      2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card +
          2 * (if Q' ∈ 𝒜 then ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card else 0) ≤
        𝒜.card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  rcases mem_antimatroidContract_iff.mp hQ'_mem with ⟨haQ', hinsQ'⟩
  by_cases hQ'𝒜 : Q' ∈ 𝒜
  · simp only [hQ'𝒜, ↓reduceIte] at hbal
    let Q : AntimatroidLattice 𝒜 := ⟨Q', hQ'𝒜⟩
    have hQ'_ne : Q'.Nonempty := by
      rcases Finset.card_eq_one.mp hQ'_irr with ⟨r, hr⟩
      have hrmem : r ∈ removableElems (antimatroidContract 𝒜 a) Q' := by rw [hr]; simp
      exact ⟨r, (Finset.mem_filter.mp hrmem).1⟩
    rcases h𝒜.accessible hQ'𝒜 hQ'_ne with ⟨e₀, he₀Q', he₀_er⟩
    have hrem_sub : removableElems 𝒜 Q' ⊆ removableElems (antimatroidContract 𝒜 a) Q' := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heQ', her𝒜⟩
      have ha_not : a ∉ Q'.erase e := fun h => haQ' (Finset.erase_subset e Q' h)
      have her_av : Q'.erase e ∈ antimatroidAvoid 𝒜 a :=
        mem_antimatroidAvoid.mpr ⟨her𝒜, ha_not⟩
      exact Finset.mem_filter.mpr ⟨heQ', antimatroidAvoid_subset_contract ha her_av⟩
    have hle1 : (removableElems 𝒜 Q').card ≤ 1 :=
      hQ'_irr ▸ Finset.card_le_card hrem_sub
    have hge1 : 1 ≤ (removableElems 𝒜 Q').card :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀Q', he₀_er⟩⟩
    have hQ_irr : SupIrred Q :=
      (antimatroid_supIrred_iff Q).mpr (Nat.le_antisymm hle1 hge1)
    have hsplit_up :
        (upperFilter Q).card =
          ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card +
            ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card := by
      have hpart :=
        Finset.card_filter_add_card_filter_not (s := upperFilter Q)
          (p := fun Z : AntimatroidLattice 𝒜 => a ∈ Z.val)
      have h1 :
          ((upperFilter Q).filter (fun Z => a ∈ Z.val)).card =
            ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card := by
        let S₁ := (antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')
        let f₁ : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
          if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else Q
        have hf₁_inj : Set.InjOn f₁ (S₁ : Set (Finset α)) := by
          intro Z₁ hZ₁ Z₂ hZ₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
          rcases mem_antimatroidContract_iff.mp hZ₁.1 with ⟨ha₁, hi₁⟩
          rcases mem_antimatroidContract_iff.mp hZ₂.1 with ⟨ha₂, hi₂⟩
          have hv : insert a Z₁ = insert a Z₂ := by
            have := congrArg AntimatroidLattice.val heq
            simpa [f₁, hi₁, hi₂] using this
          rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
        have hf₁_img : S₁.image f₁ = (upperFilter Q).filter (fun Z => a ∈ Z.val) := by
          ext Z
          simp only [S₁, Finset.mem_image, Finset.mem_filter, mem_upperFilter]
          constructor
          · rintro ⟨Z', ⟨hZ'c, hQ'Z'⟩, rfl⟩
            rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hiZ'⟩
            simp only [f₁, hiZ', ↓reduceDIte]
            exact ⟨Finset.Subset.trans hQ'Z' (Finset.subset_insert a Z'),
              Finset.mem_insert_self a Z'⟩
          · rintro ⟨hQZ, haZ⟩
            have hZ'c : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
              mem_antimatroidContract_iff.mpr
                ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
            have hQ'er : Q' ⊆ Z.val.erase a := by
              intro u hu
              exact Finset.mem_erase.mpr ⟨fun h => haQ' (h ▸ hu), hQZ hu⟩
            have hi_er : insert a (Z.val.erase a) ∈ 𝒜 :=
              (Finset.insert_erase haZ).symm ▸ Z.property
            refine ⟨Z.val.erase a, ⟨hZ'c, hQ'er⟩, ?_⟩
            simp only [f₁, hi_er, ↓reduceDIte]
            exact AntimatroidLattice.ext (Finset.insert_erase haZ)
        change _ = S₁.card
        rw [← hf₁_img, Finset.card_image_of_injOn hf₁_inj]
      have h2 :
          ((upperFilter Q).filter (fun Z => a ∉ Z.val)).card =
            ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card := by
        let S₂ := (antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)
        let f₂ : Finset α → AntimatroidLattice 𝒜 := fun Y =>
          if h : Y ∈ 𝒜 then ⟨Y, h⟩ else Q
        have hf₂_inj : Set.InjOn f₂ (S₂ : Set (Finset α)) := by
          intro Y₁ hY₁ Y₂ hY₂ heq
          rw [Finset.mem_coe, Finset.mem_filter, mem_antimatroidAvoid] at hY₁ hY₂
          have := congrArg AntimatroidLattice.val heq
          simpa [f₂, hY₁.1.1, hY₂.1.1] using this
        have hf₂_img : S₂.image f₂ = (upperFilter Q).filter (fun Z => a ∉ Z.val) := by
          ext Z
          simp only [S₂, Finset.mem_image, Finset.mem_filter, mem_antimatroidAvoid,
            mem_upperFilter]
          constructor
          · rintro ⟨Y, ⟨⟨hY𝒜, haY⟩, hQ'Y⟩, rfl⟩
            simp only [f₂, hY𝒜, ↓reduceDIte]
            exact ⟨hQ'Y, haY⟩
          · rintro ⟨hQZ, haZ⟩
            refine ⟨Z.val, ⟨⟨Z.property, haZ⟩, hQZ⟩, ?_⟩
            simp [f₂, Z.property]
        change _ = S₂.card
        rw [← hf₂_img, Finset.card_image_of_injOn hf₂_inj]
      omega
    exact ⟨Q, hQ_irr, by omega⟩
  · simp only [hQ'𝒜, ↓reduceIte] at hbal
    let Q : AntimatroidLattice 𝒜 := ⟨insert a Q', hinsQ'⟩
    have hrem_eq :
        removableElems 𝒜 Q.val = removableElems (antimatroidContract 𝒜 a) Q' := by
      ext e
      simp only [Q, removableElems, Finset.mem_filter, mem_antimatroidContract_iff]
      by_cases hea : e = a
      · subst hea
        rw [Finset.erase_insert haQ']
        simp [haQ', hQ'𝒜]
      · have her_eq : (insert a Q').erase e = insert a (Q'.erase e) := by
          ext z
          by_cases hza : z = a
          · subst hza; simp [Ne.symm hea]
          · simp [Finset.mem_erase, Finset.mem_insert, hza]
        have ha_not_er : a ∉ Q'.erase e := fun h => haQ' (Finset.erase_subset e Q' h)
        simp [hea, her_eq, ha_not_er]
    have hQ_irr : SupIrred Q := by
      rw [antimatroid_supIrred_iff, hrem_eq]
      exact hQ'_irr
    have hcard_up :
        (upperFilter Q).card =
          ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card := by
      let S' := (antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')
      let f : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
        if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else Q
      have hf_inj : Set.InjOn f (S' : Set (Finset α)) := by
        intro Z₁ hZ₁ Z₂ hZ₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
        rcases mem_antimatroidContract_iff.mp hZ₁.1 with ⟨ha₁, hi₁⟩
        rcases mem_antimatroidContract_iff.mp hZ₂.1 with ⟨ha₂, hi₂⟩
        have hv : insert a Z₁ = insert a Z₂ := by
          have := congrArg AntimatroidLattice.val heq
          simpa [f, hi₁, hi₂] using this
        rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
      have hf_img : S'.image f = upperFilter Q := by
        ext Z
        simp only [S', Finset.mem_image, Finset.mem_filter, mem_upperFilter]
        constructor
        · rintro ⟨Z', ⟨hZ'c, hQ'Z'⟩, rfl⟩
          rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hiZ'⟩
          simp only [f, hiZ', ↓reduceDIte]
          exact Finset.insert_subset_insert a hQ'Z'
        · intro hQZ
          have haZ : a ∈ Z.val := hQZ (Finset.mem_insert_self a Q')
          have hZ'c : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
            mem_antimatroidContract_iff.mpr
              ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
          have hQ'er : Q' ⊆ Z.val.erase a := by
            intro u hu
            exact Finset.mem_erase.mpr
              ⟨fun h => haQ' (h ▸ hu), hQZ (Finset.mem_insert_of_mem hu)⟩
          have hi_er : insert a (Z.val.erase a) ∈ 𝒜 :=
            (Finset.insert_erase haZ).symm ▸ Z.property
          refine ⟨Z.val.erase a, ⟨hZ'c, hQ'er⟩, ?_⟩
          simp only [f, hi_er, ↓reduceDIte]
          exact AntimatroidLattice.ext (Finset.insert_erase haZ)
      change _ = S'.card
      rw [← hf_img, Finset.card_image_of_injOn hf_inj]
    exact ⟨Q, hQ_irr, by omega⟩

/-- **Converse Non-Atomic Join-Irreducible Contraction Projection**:
For any fixed atom `{a} ∈ 𝒜` and any non-atomic join-irreducible `Q ∈ J(𝒜)` (`Q.val ≠ {a}`)
containing `a`, `Q.val.erase a` lies in `(antimatroidContract 𝒜 a) \ 𝒜`, is join-irreducible in
`antimatroidContract 𝒜 a`, and has exact upper-filter size `(upperFilter Q).card` in `𝒜 / a`. -/
theorem supIrred_contract_erase_of_mem_atom [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (Q : AntimatroidLattice 𝒜) (hQ_irr : SupIrred Q)
    (haQ : a ∈ Q.val) (hne_atom : Q.val ≠ ({a} : Finset α)) :
    Q.val.erase a ∈ antimatroidContract 𝒜 a ∧
      Q.val.erase a ∉ 𝒜 ∧
      (removableElems (antimatroidContract 𝒜 a) (Q.val.erase a)).card = 1 ∧
      ((antimatroidContract 𝒜 a).filter (fun Z' => Q.val.erase a ⊆ Z')).card =
        (upperFilter Q).card := by
  have hQ'_mem : Q.val.erase a ∈ antimatroidContract 𝒜 a :=
    mem_antimatroidContract_iff.mpr
      ⟨Finset.notMem_erase a Q.val, (Finset.insert_erase haQ).symm ▸ Q.property⟩
  have hQ'_not𝒜 : Q.val.erase a ∉ 𝒜 := by
    intro her𝒜
    let A₁ : AntimatroidLattice 𝒜 := ⟨{a}, ha⟩
    let A₂ : AntimatroidLattice 𝒜 := ⟨Q.val.erase a, her𝒜⟩
    have hsup : A₁ ⊔ A₂ = Q := by
      apply AntimatroidLattice.ext
      rw [antimatroid_sup_val]
      change ({a} : Finset α) ∪ Q.val.erase a = Q.val
      ext z
      by_cases hza : z = a
      · subst hza; simp [haQ]
      · simp [hza]
    rcases hQ_irr.2 hsup with h1 | h2
    · exact hne_atom (congrArg AntimatroidLattice.val h1.symm)
    · have ha_er : a ∈ Q.val.erase a := by
        have hv := congrArg AntimatroidLattice.val h2
        dsimp only [A₂] at hv
        exact hv.symm ▸ haQ
      exact Finset.notMem_erase a Q.val ha_er
  have hrem_eq :
      removableElems (antimatroidContract 𝒜 a) (Q.val.erase a) = removableElems 𝒜 Q.val := by
    ext e
    simp only [removableElems, Finset.mem_filter, mem_antimatroidContract_iff]
    by_cases hea : e = a
    · subst hea
      simp [haQ, hQ'_not𝒜]
    · have her_comm : (Q.val.erase a).erase e = (Q.val.erase e).erase a :=
        Finset.erase_right_comm
      have ha_in_er : a ∈ Q.val.erase e := Finset.mem_erase.mpr ⟨Ne.symm hea, haQ⟩
      have hins_er : insert a ((Q.val.erase a).erase e) = Q.val.erase e := by
        rw [her_comm, Finset.insert_erase ha_in_er]
      have ha_not_er2 : a ∉ (Q.val.erase a).erase e :=
        fun h => Finset.notMem_erase a Q.val (Finset.erase_subset e _ h)
      simp [Finset.mem_erase, hea, ha_not_er2, hins_er]
  have hQ'_irr : (removableElems (antimatroidContract 𝒜 a) (Q.val.erase a)).card = 1 := by
    rw [hrem_eq]
    exact (antimatroid_supIrred_iff Q).mp hQ_irr
  have hcard_eq :
      ((antimatroidContract 𝒜 a).filter (fun Z' => Q.val.erase a ⊆ Z')).card =
        (upperFilter Q).card := by
    let S' := (antimatroidContract 𝒜 a).filter (fun Z' => Q.val.erase a ⊆ Z')
    let f : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
      if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else Q
    have hf_inj : Set.InjOn f (S' : Set (Finset α)) := by
      intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
      rcases mem_antimatroidContract_iff.mp hZ₁.1 with ⟨ha₁, hi₁⟩
      rcases mem_antimatroidContract_iff.mp hZ₂.1 with ⟨ha₂, hi₂⟩
      have hv : insert a Z₁ = insert a Z₂ := by
        have := congrArg AntimatroidLattice.val heq
        simpa [f, hi₁, hi₂] using this
      rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
    have hf_img : S'.image f = upperFilter Q := by
      ext Z
      simp only [S', Finset.mem_image, Finset.mem_filter, mem_upperFilter]
      constructor
      · rintro ⟨Z', ⟨hZ'c, hQ'Z'⟩, rfl⟩
        rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hiZ'⟩
        simp only [f, hiZ', ↓reduceDIte]
        change Q.val ⊆ insert a Z'
        rw [← Finset.insert_erase haQ]
        exact Finset.insert_subset_insert a hQ'Z'
      · intro hQZ
        have haZ : a ∈ Z.val := hQZ haQ
        have hZ'c : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
          mem_antimatroidContract_iff.mpr
            ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
        have hQ'er : Q.val.erase a ⊆ Z.val.erase a := Finset.erase_subset_erase a hQZ
        have hi_er : insert a (Z.val.erase a) ∈ 𝒜 :=
          (Finset.insert_erase haZ).symm ▸ Z.property
        refine ⟨Z.val.erase a, ⟨hZ'c, hQ'er⟩, ?_⟩
        simp only [f, hi_er, ↓reduceDIte]
        exact AntimatroidLattice.ext (Finset.insert_erase haZ)
    change S'.card = _
    rw [← hf_img, Finset.card_image_of_injOn hf_inj]
  exact ⟨hQ'_mem, hQ'_not𝒜, hQ'_irr, hcard_eq⟩

/-- The contraction-avoidance difference family
`contractDiff 𝒜 a = (antimatroidContract 𝒜 a) \ (antimatroidAvoid 𝒜 a)` consisting of subsets
`Y ⊆ (⋃ 𝒜) \ {a}` that become feasible after inserting `a` (`insert a Y ∈ 𝒜`) while not yet
feasible without `a` (`Y ∉ 𝒜`). -/
noncomputable def contractDiff (𝒜 : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  antimatroidContract 𝒜 a \ antimatroidAvoid 𝒜 a

lemma mem_contractDiff_iff {a : α} {Y : Finset α} :
    Y ∈ contractDiff 𝒜 a ↔ a ∉ Y ∧ insert a Y ∈ 𝒜 ∧ Y ∉ 𝒜 := by
  simp only [contractDiff, Finset.mem_sdiff, mem_antimatroidContract_iff, mem_antimatroidAvoid]
  tauto

lemma card_antimatroidContract_eq_avoid_add_contractDiff [IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    (antimatroidContract 𝒜 a).card =
        (antimatroidAvoid 𝒜 a).card + (contractDiff 𝒜 a).card ∧
      𝒜.card = 2 * (antimatroidAvoid 𝒜 a).card + (contractDiff 𝒜 a).card := by
  have hsub : antimatroidAvoid 𝒜 a ⊆ antimatroidContract 𝒜 a :=
    antimatroidAvoid_subset_contract ha
  have hc :
      (antimatroidContract 𝒜 a).card =
        (antimatroidAvoid 𝒜 a).card + (contractDiff 𝒜 a).card := by
    unfold contractDiff
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have htot := card_antimatroidContract_add_avoid 𝒜 a
  exact ⟨hc, by omega⟩

lemma card_filter_contract_eq_avoid_add_contractDiff [IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜) (S : Finset α) :
    ((antimatroidContract 𝒜 a).filter (fun Z' => S ⊆ Z')).card =
      ((antimatroidAvoid 𝒜 a).filter (fun Y => S ⊆ Y)).card +
        ((contractDiff 𝒜 a).filter (fun Z' => S ⊆ Z')).card := by
  have hsub : antimatroidAvoid 𝒜 a ⊆ antimatroidContract 𝒜 a :=
    antimatroidAvoid_subset_contract ha
  have hp :=
    Finset.card_filter_add_card_filter_not
      (s := (antimatroidContract 𝒜 a).filter (fun Z' => S ⊆ Z'))
      (p := fun Z' => Z' ∈ antimatroidAvoid 𝒜 a)
  have h_in :
      (((antimatroidContract 𝒜 a).filter (fun Z' => S ⊆ Z')).filter
        (fun Z' => Z' ∈ antimatroidAvoid 𝒜 a)) =
        (antimatroidAvoid 𝒜 a).filter (fun Y => S ⊆ Y) := by
    ext Y
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨_, hSY⟩, hYav⟩ => ⟨hYav, hSY⟩, fun ⟨hYav, hSY⟩ => ⟨⟨hsub hYav, hSY⟩, hYav⟩⟩
  have h_out :
      (((antimatroidContract 𝒜 a).filter (fun Z' => S ⊆ Z')).filter
        (fun Z' => Z' ∉ antimatroidAvoid 𝒜 a)) =
        (contractDiff 𝒜 a).filter (fun Z' => S ⊆ Z') := by
    ext Y
    simp only [contractDiff, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [h_in, h_out] at hp
  omega

lemma card_upperFilter_liftAvoid_eq_two_mul_avoid_add_contractDiff [IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a)) :
    (upperFilter (liftAvoid J₀)).card =
      2 * (upperFilter J₀).card +
        ((contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card := by
  have hlift := card_upperFilter_liftAvoid_eq (t := a) J₀
  have h_in :
      ((upperFilter (liftAvoid J₀)).filter (fun X => a ∈ X.val)).card =
        ((antimatroidContract 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card := by
    let S₁ := (antimatroidContract 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')
    let f₁ : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
      if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else liftAvoid J₀
    have haJ₀ : a ∉ J₀.val := (mem_antimatroidAvoid.mp J₀.property).2
    have hf₁_inj : Set.InjOn f₁ (S₁ : Set (Finset α)) := by
      intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
      rcases mem_antimatroidContract_iff.mp hZ₁.1 with ⟨ha₁, hi₁⟩
      rcases mem_antimatroidContract_iff.mp hZ₂.1 with ⟨ha₂, hi₂⟩
      have hv : insert a Z₁ = insert a Z₂ := by
        have := congrArg AntimatroidLattice.val heq
        simpa [f₁, hi₁, hi₂] using this
      rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
    have hf₁_img : S₁.image f₁ = (upperFilter (liftAvoid J₀)).filter (fun X => a ∈ X.val) := by
      ext Z
      simp only [S₁, Finset.mem_image, Finset.mem_filter, mem_upperFilter]
      constructor
      · rintro ⟨Z', ⟨hZ'c, hJ₀Z'⟩, rfl⟩
        rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hiZ'⟩
        simp only [f₁, hiZ', ↓reduceDIte]
        exact ⟨Finset.Subset.trans hJ₀Z' (Finset.subset_insert a Z'),
          Finset.mem_insert_self a Z'⟩
      · rintro ⟨hJ₀Z, haZ⟩
        have hZ'c : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
          mem_antimatroidContract_iff.mpr
            ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
        have hJ₀er : J₀.val ⊆ Z.val.erase a := by
          intro u hu
          exact Finset.mem_erase.mpr ⟨fun h => haJ₀ (h ▸ hu), hJ₀Z hu⟩
        have hi_er : insert a (Z.val.erase a) ∈ 𝒜 :=
          (Finset.insert_erase haZ).symm ▸ Z.property
        refine ⟨Z.val.erase a, ⟨hZ'c, hJ₀er⟩, ?_⟩
        simp only [f₁, hi_er, ↓reduceDIte]
        exact AntimatroidLattice.ext (Finset.insert_erase haZ)
    change _ = S₁.card
    rw [← hf₁_img, Finset.card_image_of_injOn hf₁_inj]
  have h_av :
      ((antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y)).card = (upperFilter J₀).card := by
    let f₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a) → Finset α := AntimatroidLattice.val
    have hf₀_inj : Set.InjOn f₀ ((upperFilter J₀) : Set _) :=
      fun _ _ _ _ h => AntimatroidLattice.ext h
    have hf₀_img : (upperFilter J₀).image f₀ = (antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y) := by
      ext Y
      simp only [f₀, Finset.mem_image, mem_upperFilter, Finset.mem_filter]
      exact ⟨fun ⟨Z, hZ, hZY⟩ => hZY ▸ ⟨Z.property, hZ⟩,
        fun ⟨hY, hJ₀Y⟩ => ⟨⟨Y, hY⟩, hJ₀Y, rfl⟩⟩
    rw [← hf₀_img, Finset.card_image_of_injOn hf₀_inj]
  have hsplit := card_filter_contract_eq_avoid_add_contractDiff ha J₀.val
  omega

/-- **Fixed-Atom Bilateral Half-Frequency Closure Theorem**:
For a *fixed* atom `{a} ∈ 𝒜`, if either `|𝒜 / a| ≤ |𝒜_{\bar{a}}|` (so `{a}` itself is
half-frequent in `𝒜`), or some `Q' ∈ J(𝒜 / a)` is half-frequent in `𝒜 / a` and either avoids
`𝒜_{\bar{a}}` or is also half-frequent in `𝒜_{\bar{a}}`, then `∃ Q ∈ J(𝒜)` with
`2 * (upperFilter Q).card ≤ 𝒜.card`. -/
theorem exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hbi :
      (antimatroidContract 𝒜 a).card ≤ (antimatroidAvoid 𝒜 a).card ∨
        ∃ Q' ∈ antimatroidContract 𝒜 a,
          (removableElems (antimatroidContract 𝒜 a) Q').card = 1 ∧
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
              (antimatroidContract 𝒜 a).card ∧
            (Q' ∉ 𝒜 ∨
              2 * ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card ≤
                (antimatroidAvoid 𝒜 a).card)) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  have htot := card_antimatroidContract_add_avoid 𝒜 a
  rcases hbi with hle | ⟨Q', hQ'c, hQ'irr, hQ'half, hQ'av⟩
  · let Qa : AntimatroidLattice 𝒜 := ⟨{a}, ha⟩
    have hQa_rem : removableElems 𝒜 Qa.val = {a} := by
      ext e
      simp only [Qa, removableElems, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, by simpa using h𝒜.empty_mem⟩
    have hQa_irr : SupIrred Qa := (antimatroid_supIrred_iff Qa).mpr (by simp [hQa_rem])
    have hQa_up : (upperFilter Qa).card = (antimatroidContract 𝒜 a).card := by
      let f : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
        if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else Qa
      have hf_inj : Set.InjOn f ((antimatroidContract 𝒜 a) : Set (Finset α)) := by
        intro Z₁ hZ₁ Z₂ hZ₂ heq
        rw [Finset.mem_coe] at hZ₁ hZ₂
        rcases mem_antimatroidContract_iff.mp hZ₁ with ⟨ha₁, hi₁⟩
        rcases mem_antimatroidContract_iff.mp hZ₂ with ⟨ha₂, hi₂⟩
        have hv : insert a Z₁ = insert a Z₂ := by
          have := congrArg AntimatroidLattice.val heq
          simpa [f, hi₁, hi₂] using this
        rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
      have hf_img : (antimatroidContract 𝒜 a).image f = upperFilter Qa := by
        ext Z
        simp only [Finset.mem_image, mem_upperFilter, antimatroid_le_iff, Qa]
        constructor
        · rintro ⟨Z', hZ'c, rfl⟩
          rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hiZ'⟩
          simp only [f, hiZ', ↓reduceDIte, Finset.singleton_subset_iff]
          exact Finset.mem_insert_self a Z'
        · intro haZ
          rw [Finset.singleton_subset_iff] at haZ
          have hZ'c : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
            mem_antimatroidContract_iff.mpr
              ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
          have hi_er : insert a (Z.val.erase a) ∈ 𝒜 :=
            (Finset.insert_erase haZ).symm ▸ Z.property
          refine ⟨Z.val.erase a, hZ'c, ?_⟩
          simp only [f, hi_er, ↓reduceDIte]
          exact AntimatroidLattice.ext (Finset.insert_erase haZ)
      rw [← hf_img, Finset.card_image_of_injOn hf_inj]
    exact ⟨Qa, hQa_irr, by omega⟩
  · apply exists_supIrred_two_mul_le_of_contract_avoid_balance ha hQ'c hQ'irr
    rcases hQ'av with hnot | hhalfB
    · simp only [hnot, ↓reduceIte]; omega
    · by_cases hmem : Q' ∈ 𝒜
      · simp only [hmem, ↓reduceIte]; omega
      · simp only [hmem, ↓reduceIte]; omega

/-- **Unconditional Fixed-Atom Inductive Step for `|contractDiff 𝒜 a| ≤ 1`**:
Let `{a} ∈ 𝒜` be a *fixed* atom of a finite antimatroid `𝒜` satisfying
`(contractDiff 𝒜 a).card ≤ 1` (i.e., `|𝒜 / a| ≤ |𝒜_{\bar{a}}| + 1`). Assuming *only* the
black-box `1/2` inductive hypotheses on the strictly smaller antimatroids `antimatroidContract 𝒜 a`
(when `2 ≤ |𝒜 / a|`) and `antimatroidAvoid 𝒜 a` (when `2 ≤ |𝒜_{\bar{a}}|`), there exists
`Q ∈ J(𝒜)` satisfying `2 * (upperFilter Q).card ≤ 𝒜.card` unconditionally. -/
theorem exists_supIrred_two_mul_le_of_fixed_atom_card_contractDiff_le_one [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hd1 : (contractDiff 𝒜 a).card ≤ 1)
    (ihC :
      2 ≤ (antimatroidContract 𝒜 a).card →
        ∃ Q' ∈ antimatroidContract 𝒜 a,
          (removableElems (antimatroidContract 𝒜 a) Q').card = 1 ∧
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
              (antimatroidContract 𝒜 a).card)
    (ihB :
      2 ≤ (antimatroidAvoid 𝒜 a).card →
        ∃ J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a),
          SupIrred J₀ ∧ 2 * (upperFilter J₀).card ≤ (antimatroidAvoid 𝒜 a).card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, hA_eq⟩
  have hB_pos : 1 ≤ (antimatroidAvoid 𝒜 a).card :=
    Finset.card_pos.mpr ⟨∅, mem_antimatroidAvoid.mpr ⟨h𝒜.empty_mem, Finset.notMem_empty a⟩⟩
  by_cases hd0 : (contractDiff 𝒜 a).card = 0
  · exact exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha (Or.inl (by omega))
  · have hdc1 : (contractDiff 𝒜 a).card = 1 := by omega
    have hC_ge2 : 2 ≤ (antimatroidContract 𝒜 a).card := by omega
    rcases ihC hC_ge2 with ⟨Q', hQ'c, hQ'irr, hQ'half⟩
    by_cases hB1 : (antimatroidAvoid 𝒜 a).card = 1
    · have hB_eq : antimatroidAvoid 𝒜 a = {∅} := by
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
      by_cases hC_odd : (antimatroidContract 𝒜 a).card % 2 = 1
      · have hstrictC :
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card + 1 ≤
              (antimatroidContract 𝒜 a).card := by omega
        have hB_le_C :
            ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card ≤
              ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card := by
          have hs := card_filter_contract_eq_avoid_add_contractDiff ha Q'
          omega
        apply exists_supIrred_two_mul_le_of_contract_avoid_balance ha hQ'c hQ'irr
        by_cases hmem : Q' ∈ 𝒜
        · simp only [hmem, ↓reduceIte]; omega
        · simp only [hmem, ↓reduceIte]; omega
      · have hB_odd : (antimatroidAvoid 𝒜 a).card % 2 = 1 := by omega
        rcases ihB hB_ge2 with ⟨J₀, hJ₀_irr, hJ₀_half⟩
        have hstrictB : 2 * (upperFilter J₀).card + 1 ≤ (antimatroidAvoid 𝒜 a).card := by omega
        have hD_le : ((contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤ 1 := by
          calc
            ((contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤ (contractDiff 𝒜 a).card :=
              Finset.card_filter_le _ _
            _ = 1 := hdc1
        have hup_lift := card_upperFilter_liftAvoid_eq_two_mul_avoid_add_contractDiff ha J₀
        have hQ_irr : SupIrred (liftAvoid J₀) :=
          (supIrred_antimatroidAvoid_iff a J₀).mp hJ₀_irr
        exact ⟨liftAvoid J₀, hQ_irr, by omega⟩

/-- **Fixed-Atom Bilateral Difference-Set Pinch Obstruction Theorem**:
Let `{a} ∈ 𝒜` be a *fixed* atom of a finite antimatroid `𝒜`, and suppose every join-irreducible
`Q ∈ J(𝒜)` violates the `1/2` bound (`𝒜.card < 2 * (upperFilter Q).card`). Then:
1. `1 ≤ (contractDiff 𝒜 a).card` (and if `𝒜 / a` and `𝒜_{\bar{a}}` satisfy the `1/2` bound when of
   size `≥ 2`, `2 ≤ (contractDiff 𝒜 a).card`);
2. Every half-frequent join-irreducible `Q'` of `antimatroidContract 𝒜 a` lies in
   `antimatroidAvoid 𝒜 a`, exceeds `1/2` in `antimatroidAvoid 𝒜 a`, and hits *strictly less than
   half* of `contractDiff 𝒜 a` (`2 * |contractDiff 𝒜 a ∩ ↑Q'| < (contractDiff 𝒜 a).card`);
3. Every half-frequent join-irreducible `J₀` of `antimatroidAvoid 𝒜 a` exceeds `1/2` in
   `antimatroidContract 𝒜 a` and hits *strictly more than half* of `contractDiff 𝒜 a`
   (`(contractDiff 𝒜 a).card < 2 * |contractDiff 𝒜 a ∩ ↑J₀|`). -/
theorem fixed_atom_counterexample_obstruction [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hfail : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card) :
    1 ≤ (contractDiff 𝒜 a).card ∧
      (∀ Q' ∈ antimatroidContract 𝒜 a,
        (removableElems (antimatroidContract 𝒜 a) Q').card = 1 →
        2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
          (antimatroidContract 𝒜 a).card →
        Q' ∈ antimatroidAvoid 𝒜 a ∧
          (antimatroidAvoid 𝒜 a).card <
            2 * ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card ∧
          2 * ((contractDiff 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card <
            (contractDiff 𝒜 a).card) ∧
      (∀ J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a),
        SupIrred J₀ →
        2 * (upperFilter J₀).card ≤ (antimatroidAvoid 𝒜 a).card →
        (antimatroidContract 𝒜 a).card <
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ∧
          (contractDiff 𝒜 a).card <
            2 * ((contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card) := by
  rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, hA_eq⟩
  have hd_pos : 1 ≤ (contractDiff 𝒜 a).card := by
    by_contra hlt
    have hd0 : (contractDiff 𝒜 a).card = 0 := by omega
    rcases exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha (Or.inl (by omega)) with
      ⟨Q, hQi, hQle⟩
    exact not_lt_of_ge hQle (hfail Q hQi)
  refine ⟨hd_pos, ?_, ?_⟩
  · intro Q' hQ'c hQ'irr hQ'half
    have hnot_bal :
        𝒜.card <
          2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card +
            2 * (if Q' ∈ 𝒜 then ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card else 0) := by
      by_contra hle
      push Not at hle
      rcases exists_supIrred_two_mul_le_of_contract_avoid_balance ha hQ'c hQ'irr hle with
        ⟨Q, hQi, hQle⟩
      exact not_lt_of_ge hQle (hfail Q hQi)
    have hQ'in𝒜 : Q' ∈ 𝒜 := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hnot_bal
      omega
    simp only [hQ'in𝒜, ↓reduceIte] at hnot_bal
    have ha_notQ' : a ∉ Q' := (mem_antimatroidContract_iff.mp hQ'c).1
    have hQ'inB : Q' ∈ antimatroidAvoid 𝒜 a := mem_antimatroidAvoid.mpr ⟨hQ'in𝒜, ha_notQ'⟩
    have hsplitQ' := card_filter_contract_eq_avoid_add_contractDiff ha Q'
    exact ⟨hQ'inB, by omega, by omega⟩
  · intro J₀ hJ₀_irr hJ₀_half
    have hQ_irr : SupIrred (liftAvoid J₀) := (supIrred_antimatroidAvoid_iff a J₀).mp hJ₀_irr
    have hfailJ₀ : 𝒜.card < 2 * (upperFilter (liftAvoid J₀)).card := hfail (liftAvoid J₀) hQ_irr
    have hup_lift := card_upperFilter_liftAvoid_eq_two_mul_avoid_add_contractDiff ha J₀
    have h_av :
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
    have hsplitJ₀ := card_filter_contract_eq_avoid_add_contractDiff ha J₀.val
    exact ⟨by omega, by omega⟩

/-- **Unconditional Fixed-Atom Inductive Step for `|contractDiff 𝒜 a| ≤ 2`**:
Let `{a} ∈ 𝒜` be a *fixed* atom of a finite antimatroid `𝒜` satisfying
`(contractDiff 𝒜 a).card ≤ 2` (i.e., `|𝒜 / a| ≤ |𝒜_{\bar{a}}| + 2`). Assuming *only* the
black-box `1/2` inductive hypotheses on the strictly smaller antimatroids `antimatroidContract 𝒜 a`
(when `2 ≤ |𝒜 / a|`) and `antimatroidAvoid 𝒜 a` (when `2 ≤ |𝒜_{\bar{a}}|`), there exists
`Q ∈ J(𝒜)` satisfying `2 * (upperFilter Q).card ≤ 𝒜.card` unconditionally. -/
theorem exists_supIrred_two_mul_le_of_fixed_atom_card_contractDiff_le_two [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hd2 : (contractDiff 𝒜 a).card ≤ 2)
    (ihC :
      2 ≤ (antimatroidContract 𝒜 a).card →
        ∃ Q' ∈ antimatroidContract 𝒜 a,
          (removableElems (antimatroidContract 𝒜 a) Q').card = 1 ∧
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
              (antimatroidContract 𝒜 a).card)
    (ihB :
      2 ≤ (antimatroidAvoid 𝒜 a).card →
        ∃ J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 a),
          SupIrred J₀ ∧ 2 * (upperFilter J₀).card ≤ (antimatroidAvoid 𝒜 a).card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases hd1 : (contractDiff 𝒜 a).card ≤ 1
  · exact exists_supIrred_two_mul_le_of_fixed_atom_card_contractDiff_le_one ha hd1 ihC ihB
  · have hdc2 : (contractDiff 𝒜 a).card = 2 := by omega
    rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, hA_eq⟩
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
      by_cases hC_odd : (antimatroidContract 𝒜 a).card % 2 = 1
      · rcases ihC hC_ge2 with ⟨Q', hQ'c, hQ'irr, hQ'half⟩
        have hB_le_C :
            ((antimatroidAvoid 𝒜 a).filter (fun Y => Q' ⊆ Y)).card ≤
              ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card := by
          have hs := card_filter_contract_eq_avoid_add_contractDiff ha Q'
          omega
        apply exists_supIrred_two_mul_le_of_contract_avoid_balance ha hQ'c hQ'irr
        by_cases hmem : Q' ∈ 𝒜
        · simp only [hmem, ↓reduceIte]; omega
        · simp only [hmem, ↓reduceIte]; omega
      · by_contra hno
        have hfail :
            ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → 𝒜.card < 2 * (upperFilter Q).card := by
          intro Q hQi
          by_contra hle
          exact hno ⟨Q, hQi, Nat.not_lt.mp hle⟩
        rcases fixed_atom_counterexample_obstruction ha hfail with ⟨_, _, hJ₀_obs⟩
        rcases ihB hB_ge2 with ⟨J₀, hJ₀_irr, hJ₀_half⟩
        have hD_gt : 2 < 2 * ((contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card := by
          have := (hJ₀_obs J₀ hJ₀_irr hJ₀_half).2
          omega
        have hD_le : ((contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤ 2 := by
          calc
            ((contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z')).card ≤
                (contractDiff 𝒜 a).card := Finset.card_filter_le _ _
            _ = 2 := hdc2
        have hD_eq :
            (contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z') = contractDiff 𝒜 a :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hD_ne : (contractDiff 𝒜 a).Nonempty := Finset.card_pos.mp (by omega)
        rcases Finset.exists_min_image (contractDiff 𝒜 a) Finset.card hD_ne with
          ⟨D₁, hD₁_mem, hD₁_min⟩
        have hJ₀_sub_D₁ : J₀.val ⊆ D₁ := by
          have : D₁ ∈ (contractDiff 𝒜 a).filter (fun Z' => J₀.val ⊆ Z') := hD_eq.symm ▸ hD₁_mem
          exact (Finset.mem_filter.mp this).2
        have hD₁_c : D₁ ∈ antimatroidContract 𝒜 a := (Finset.mem_sdiff.mp hD₁_mem).1
        have hD₁_not𝒜 : D₁ ∉ 𝒜 := (mem_contractDiff_iff.mp hD₁_mem).2.2
        have hD₁_min_c : ∀ Y' ∈ antimatroidContract 𝒜 a, Y' ⊂ D₁ → Y' ∈ 𝒜 := by
          intro Y' hY'c hY'ss
          by_contra hY'not
          have hY'D : Y' ∈ contractDiff 𝒜 a :=
            Finset.mem_sdiff.mpr
              ⟨hY'c, fun hav => hY'not (mem_antimatroidAvoid.mp hav).1⟩
          exact not_lt_of_ge (hD₁_min Y' hY'D) (Finset.card_lt_card hY'ss)
        have hD₁_irr : (removableElems (antimatroidContract 𝒜 a) D₁).card = 1 :=
          supIrred_contract_of_minimal_notMem_avoid ha hD₁_c hD₁_not𝒜 hD₁_min_c
        have hD₁_gt :
            (antimatroidContract 𝒜 a).card <
              2 * ((antimatroidContract 𝒜 a).filter (fun Z' => D₁ ⊆ Z')).card := by
          by_contra hle
          rcases exists_supIrred_two_mul_lt_of_contract_notMem ha hD₁_c hD₁_irr hD₁_not𝒜
              (Nat.not_lt.mp hle) with ⟨Q, hQi, _, hQlt⟩
          exact not_lt_of_ge (le_of_lt hQlt) (hfail Q hQi)
        have hsplitD₁ := card_filter_contract_eq_avoid_add_contractDiff ha D₁
        have hD₁_diff_le :
            ((contractDiff 𝒜 a).filter (fun Z' => D₁ ⊆ Z')).card ≤ 2 := by
          calc
            ((contractDiff 𝒜 a).filter (fun Z' => D₁ ⊆ Z')).card ≤
                (contractDiff 𝒜 a).card := Finset.card_filter_le _ _
            _ = 2 := hdc2
        have hJ₀_not_D₁ : ¬ D₁ ⊆ J₀.val := by
          intro hsub
          have heq : D₁ = J₀.val := Finset.Subset.antisymm hsub hJ₀_sub_D₁
          exact hD₁_not𝒜 (heq ▸ (mem_antimatroidAvoid.mp J₀.property).1)
        have hins_sub :
            insert J₀.val ((antimatroidAvoid 𝒜 a).filter (fun Y => D₁ ⊆ Y)) ⊆
              (antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y) := by
          intro Y hY
          rcases Finset.mem_insert.mp hY with rfl | hY'
          · exact Finset.mem_filter.mpr ⟨J₀.property, subset_rfl⟩
          · rcases Finset.mem_filter.mp hY' with ⟨hYav, hD₁Y⟩
            exact Finset.mem_filter.mpr ⟨hYav, le_trans hJ₀_sub_D₁ hD₁Y⟩
        have hJ₀_notMem_filt :
            J₀.val ∉ (antimatroidAvoid 𝒜 a).filter (fun Y => D₁ ⊆ Y) :=
          fun h => hJ₀_not_D₁ (Finset.mem_filter.mp h).2
        have hcard_lt :
            ((antimatroidAvoid 𝒜 a).filter (fun Y => D₁ ⊆ Y)).card + 1 ≤
              ((antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y)).card := by
          rw [← Finset.card_insert_of_notMem hJ₀_notMem_filt]
          exact Finset.card_le_card hins_sub
        have h_av :
            ((antimatroidAvoid 𝒜 a).filter (fun Y => J₀.val ⊆ Y)).card =
              (upperFilter J₀).card := by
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
        omega

/-- **Non-Inductive Minimal-Difference Complement Lifting Theorem**:
Let `{a} ∈ 𝒜` be a fixed atom of a finite antimatroid `𝒜`, and let `M ∈ contractDiff 𝒜 a` be
inclusion-minimal in `contractDiff 𝒜 a` (`∀ Y' ∈ contractDiff 𝒜 a, ¬ Y' ⊂ M`). Whenever
`(contractDiff 𝒜 a).card ≤ 2 * ((antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card`,
`insert a M` is join-irreducible in `𝒜` and satisfies `2 * (upperFilter Q).card ≤ 𝒜.card`
directly—without *any* inductive hypothesis on `𝒜 / a` or `𝒜_{\bar{a}}`. -/
theorem exists_supIrred_two_mul_le_of_contractDiff_le_two_mul_compl [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    {M : Finset α} (hM_mem : M ∈ contractDiff 𝒜 a)
    (hM_min : ∀ Y' ∈ contractDiff 𝒜 a, ¬ Y' ⊂ M)
    (hle :
      (contractDiff 𝒜 a).card ≤
        2 * ((antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧ Q.val = insert a M ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  rcases mem_contractDiff_iff.mp hM_mem with ⟨haM, hinsM, hM_not𝒜⟩
  have hM_c : M ∈ antimatroidContract 𝒜 a := (Finset.mem_sdiff.mp hM_mem).1
  have hM_min_c : ∀ Y' ∈ antimatroidContract 𝒜 a, Y' ⊂ M → Y' ∈ 𝒜 := by
    intro Y' hY'c hY'ss
    by_contra hY'not
    have hY'D : Y' ∈ contractDiff 𝒜 a :=
      Finset.mem_sdiff.mpr ⟨hY'c, fun hav => hY'not (mem_antimatroidAvoid.mp hav).1⟩
    exact hM_min Y' hY'D hY'ss
  have hM_irr : (removableElems (antimatroidContract 𝒜 a) M).card = 1 :=
    supIrred_contract_of_minimal_notMem_avoid ha hM_c hM_not𝒜 hM_min_c
  let Q : AntimatroidLattice 𝒜 := ⟨insert a M, hinsM⟩
  have hrem_eq : removableElems 𝒜 Q.val = removableElems (antimatroidContract 𝒜 a) M := by
    ext e
    simp only [Q, removableElems, Finset.mem_filter, mem_antimatroidContract_iff]
    by_cases hea : e = a
    · subst hea
      rw [Finset.erase_insert haM]
      simp [haM, hM_not𝒜]
    · have her_eq : (insert a M).erase e = insert a (M.erase e) := by
        ext z
        by_cases hza : z = a
        · subst hza; simp [Ne.symm hea]
        · simp [Finset.mem_erase, Finset.mem_insert, hza]
      have ha_not_er : a ∉ M.erase e := fun h => haM (Finset.erase_subset e M h)
      simp [hea, her_eq, ha_not_er]
  have hQ_irr : SupIrred Q := by
    rw [antimatroid_supIrred_iff, hrem_eq]
    exact hM_irr
  have hcard_up :
      (upperFilter Q).card =
        ((antimatroidContract 𝒜 a).filter (fun Z' => M ⊆ Z')).card := by
    let S' := (antimatroidContract 𝒜 a).filter (fun Z' => M ⊆ Z')
    let f : Finset α → AntimatroidLattice 𝒜 := fun Z' =>
      if h : insert a Z' ∈ 𝒜 then ⟨insert a Z', h⟩ else Q
    have hf_inj : Set.InjOn f (S' : Set (Finset α)) := by
      intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hZ₁ hZ₂
      rcases mem_antimatroidContract_iff.mp hZ₁.1 with ⟨ha₁, hi₁⟩
      rcases mem_antimatroidContract_iff.mp hZ₂.1 with ⟨ha₂, hi₂⟩
      have hv : insert a Z₁ = insert a Z₂ := by
        have := congrArg AntimatroidLattice.val heq
        simpa [f, hi₁, hi₂] using this
      rw [← Finset.erase_insert ha₁, hv, Finset.erase_insert ha₂]
    have hf_img : S'.image f = upperFilter Q := by
      ext Z
      simp only [S', Finset.mem_image, Finset.mem_filter, mem_upperFilter]
      constructor
      · rintro ⟨Z', ⟨hZ'c, hMZ'⟩, rfl⟩
        rcases mem_antimatroidContract_iff.mp hZ'c with ⟨_, hiZ'⟩
        simp only [f, hiZ', ↓reduceDIte]
        exact Finset.insert_subset_insert a hMZ'
      · intro hQZ
        have haZ : a ∈ Z.val := hQZ (Finset.mem_insert_self a M)
        have hZ'c : Z.val.erase a ∈ antimatroidContract 𝒜 a :=
          mem_antimatroidContract_iff.mpr
            ⟨Finset.notMem_erase a Z.val, (Finset.insert_erase haZ).symm ▸ Z.property⟩
        have hMer : M ⊆ Z.val.erase a := by
          intro u hu
          exact Finset.mem_erase.mpr
            ⟨fun h => haM (h ▸ hu), hQZ (Finset.mem_insert_of_mem hu)⟩
        have hi_er : insert a (Z.val.erase a) ∈ 𝒜 :=
          (Finset.insert_erase haZ).symm ▸ Z.property
        refine ⟨Z.val.erase a, ⟨hZ'c, hMer⟩, ?_⟩
        simp only [f, hi_er, ↓reduceDIte]
        exact AntimatroidLattice.ext (Finset.insert_erase haZ)
    change _ = S'.card
    rw [← hf_img, Finset.card_image_of_injOn hf_inj]
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := antimatroidContract 𝒜 a)
      (p := fun Y => M ⊆ Y)
  rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, hA_eq⟩
  exact ⟨Q, hQ_irr, rfl, by omega⟩

/-- The finset of singleton atoms `{b ∈ ⋃ 𝒜 : {b} ∈ 𝒜}` of a set family `𝒜`. -/
noncomputable def antimatroidAtoms (𝒜 : Finset (Finset α)) : Finset α :=
  (𝒜.biUnion id).filter (fun b => ({b} : Finset α) ∈ 𝒜)

lemma subset_atoms_mem [IsAntimatroid 𝒜] {T : Finset α}
    (hT : T ⊆ antimatroidAtoms 𝒜) : T ∈ 𝒜 := by
  let S : Finset (Finset α) := T.image (fun b => ({b} : Finset α))
  have hS_mem : ∀ C ∈ S, C ∈ 𝒜 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨b, hbT, rfl⟩
    exact (Finset.mem_filter.mp (hT hbT)).2
  have hbi : S.biUnion id = T := by
    ext x
    simp only [S, Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨C, ⟨b, hbT, rfl⟩, hxC⟩
      exact (Finset.mem_singleton.mp hxC) ▸ hbT
    · intro hxT
      exact ⟨{x}, ⟨x, hxT, rfl⟩, Finset.mem_singleton_self x⟩
  exact hbi ▸ biUnion_mem_of_isAntimatroid S hS_mem

/-- **Non-Inductive Exponential Atom-Count Bound (`|contractDiff 𝒜 a| ≤ 2^r`)**:
In *any* finite antimatroid `𝒜` with `r = (antimatroidAtoms 𝒜).card` singleton atoms and *any*
fixed atom `{a} ∈ 𝒜`, if `(contractDiff 𝒜 a).card ≤ 2 ^ (antimatroidAtoms 𝒜).card`, then there
exists `Q ∈ J(𝒜)` satisfying `2 * (upperFilter Q).card ≤ 𝒜.card` unconditionally—with **zero**
inductive hypotheses on `𝒜 / a` or `𝒜_{\bar{a}}` (because all `2^{r - 1}` subsets of the other
`r - 1` atoms lie in `𝒜_{\bar{a}} ⊆ 𝒜 / a` and cannot contain any `M ∈ contractDiff 𝒜 a`). -/
theorem exists_supIrred_two_mul_le_of_card_contractDiff_le_two_pow_atoms [IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hle_pow : (contractDiff 𝒜 a).card ≤ 2 ^ (antimatroidAtoms 𝒜).card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases hd0 : (contractDiff 𝒜 a).card = 0
  · rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, _⟩
    exact exists_supIrred_two_mul_le_of_fixed_atom_bilateral_half ha (Or.inl (by omega))
  · have hD_ne : (contractDiff 𝒜 a).Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_min_image (contractDiff 𝒜 a) Finset.card hD_ne with
      ⟨M, hM_mem, hM_min_card⟩
    have hM_min : ∀ Y' ∈ contractDiff 𝒜 a, ¬ Y' ⊂ M :=
      fun Y' hY' hss => not_lt_of_ge (hM_min_card Y' hY') (Finset.card_lt_card hss)
    have hM_not𝒜 : M ∉ 𝒜 := (mem_contractDiff_iff.mp hM_mem).2.2
    have ha_atom : a ∈ antimatroidAtoms 𝒜 :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨{a}, ha, Finset.mem_singleton_self a⟩, ha⟩
    let A' := (antimatroidAtoms 𝒜).erase a
    have hpow_sub :
        A'.powerset ⊆ (antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y) := by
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
    have hcard_pow :
        2 ^ A'.card ≤ ((antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card := by
      rw [← Finset.card_powerset]
      exact Finset.card_le_card hpow_sub
    have hA'_card : A'.card + 1 = (antimatroidAtoms 𝒜).card :=
      Finset.card_erase_add_one ha_atom
    have hpow_eq : 2 ^ (antimatroidAtoms 𝒜).card = 2 * 2 ^ A'.card := by
      rw [← hA'_card, pow_succ, Nat.mul_comm]
    have hle_compl :
        (contractDiff 𝒜 a).card ≤
          2 * ((antimatroidContract 𝒜 a).filter (fun Y => ¬ M ⊆ Y)).card :=
      le_trans hle_pow (hpow_eq ▸ Nat.mul_le_mul_left 2 hcard_pow)
    rcases exists_supIrred_two_mul_le_of_contractDiff_le_two_mul_compl ha hM_mem hM_min
        hle_compl with ⟨Q, hQi, _, hQle⟩
    exact ⟨Q, hQi, hQle⟩

/-- **Non-Inductive `|contractDiff 𝒜 a| ≤ 2` Exact `1/2` Theorem**:
For *any* atom `{a} ∈ 𝒜` with `(contractDiff 𝒜 a).card ≤ 2`, `∃ Q ∈ J(𝒜)` with
`2 * (upperFilter Q).card ≤ 𝒜.card` holds **unconditionally without any inductive hypotheses**. -/
theorem exists_supIrred_two_mul_le_of_card_contractDiff_le_two_unconditional [IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hd2 : (contractDiff 𝒜 a).card ≤ 2) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  have ha_atom : a ∈ antimatroidAtoms 𝒜 :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨{a}, ha, Finset.mem_singleton_self a⟩, ha⟩
  have hge1 : 1 ≤ (antimatroidAtoms 𝒜).card := Finset.card_pos.mpr ⟨a, ha_atom⟩
  have h2le : 2 ≤ 2 ^ (antimatroidAtoms 𝒜).card := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (antimatroidAtoms 𝒜).card := Nat.pow_le_pow_right (by omega) hge1
  exact exists_supIrred_two_mul_le_of_card_contractDiff_le_two_pow_atoms ha (le_trans hd2 h2le)

/-- In a finite antimatroid `𝒜` with at most one singleton atom `a`, *every* nonempty feasible
set contains `a`, so `antimatroidAvoid 𝒜 a = {∅}`. -/
lemma antimatroidAvoid_eq_singleton_empty_of_unique_atom [h𝒜 : IsAntimatroid 𝒜]
    {a : α} (huniq : ∀ b ∈ antimatroidAtoms 𝒜, b = a) :
    antimatroidAvoid 𝒜 a = {∅} := by
  have hall_mem : ∀ n : ℕ, ∀ X ∈ 𝒜, X.card = n → X.Nonempty → a ∈ X := by
    intro n
    induction n with
    | zero =>
      intro X _ h0 hne
      exact False.elim (Finset.card_ne_zero.mpr hne h0)
    | succ k ih =>
      intro X hX hk hne
      by_cases hk0 : k = 0
      · subst hk0
        rcases Finset.card_eq_one.mp hk with ⟨b, rfl⟩
        have hb_atom : b ∈ antimatroidAtoms 𝒜 :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨{b}, hX, Finset.mem_singleton_self b⟩, hX⟩
        rw [huniq b hb_atom]
        exact Finset.mem_singleton_self a
      · rcases h𝒜.accessible hX hne with ⟨e, heX, her_mem⟩
        have her_card : (X.erase e).card = k := by
          rw [Finset.card_erase_of_mem heX, hk]
          rfl
        have her_ne : (X.erase e).Nonempty :=
          Finset.card_pos.mp (by omega)
        exact Finset.erase_subset e X (ih (X.erase e) her_mem her_card her_ne)
  ext Y
  simp only [mem_antimatroidAvoid, Finset.mem_singleton]
  constructor
  · rintro ⟨hY, ha_notY⟩
    by_contra hne_emp
    have hne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
    exact ha_notY (hall_mem Y.card Y hY rfl hne)
  · rintro rfl
    exact ⟨h𝒜.empty_mem, Finset.notMem_empty a⟩

/-- **Unique-Atom Contraction Reduction Theorem**:
If `{a} ∈ 𝒜` is the unique singleton atom of `𝒜` (`∀ b ∈ antimatroidAtoms 𝒜, b = a`), then
`antimatroidAvoid 𝒜 a = {∅}`, and *every* half-frequent join-irreducible `Q'` of
`antimatroidContract 𝒜 a` lifts directly to `insert a Q' ∈ J(𝒜)` with strict inequality
`2 * (upperFilter Q).card < 𝒜.card` (requiring no `𝒜_{\bar{a}}` hypothesis and no upper bound on
`(contractDiff 𝒜 a).card`). -/
theorem exists_supIrred_two_mul_lt_of_unique_atom [IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (huniq : ∀ b ∈ antimatroidAtoms 𝒜, b = a)
    {Q' : Finset α} (hQ'c : Q' ∈ antimatroidContract 𝒜 a)
    (hQ'irr : (removableElems (antimatroidContract 𝒜 a) Q').card = 1)
    (hQ'half :
      2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
        (antimatroidContract 𝒜 a).card) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧ Q.val = insert a Q' ∧ 2 * (upperFilter Q).card < 𝒜.card := by
  have hB_eq : antimatroidAvoid 𝒜 a = {∅} :=
    antimatroidAvoid_eq_singleton_empty_of_unique_atom huniq
  have hQ'_ne : Q' ≠ ∅ := by
    intro hemp
    rw [hemp] at hQ'irr
    simp [removableElems] at hQ'irr
  have hQ'_not𝒜 : Q' ∉ 𝒜 := by
    intro hQ'in
    have ha_not : a ∉ Q' := (mem_antimatroidContract_iff.mp hQ'c).1
    have hinB : Q' ∈ antimatroidAvoid 𝒜 a := mem_antimatroidAvoid.mpr ⟨hQ'in, ha_not⟩
    rw [hB_eq, Finset.mem_singleton] at hinB
    exact hQ'_ne hinB
  exact exists_supIrred_two_mul_lt_of_contract_notMem ha hQ'c hQ'irr hQ'_not𝒜 hQ'half

/-- **Fixed-Atom `|contractDiff 𝒜 a| ≤ 4` Closure Theorem (Zero `ihB`, Non-Inductive for `r ≥ 2`)**:
For any fixed atom `{a} ∈ 𝒜` with `(contractDiff 𝒜 a).card ≤ 4`:
- when `2 ≤ (antimatroidAtoms 𝒜).card`, `∃ Q ∈ J(𝒜)` with `2 * |↑Q| ≤ |𝒜|` holds
  **with zero inductive hypotheses** (`4 ≤ 2^r`);
- when `(antimatroidAtoms 𝒜).card = 1`, `a` is the unique atom (`𝒜_{\bar{a}} = {∅}`) and
  `ihC` alone closes `2 * |↑Q| ≤ |𝒜|`. -/
theorem exists_supIrred_two_mul_le_of_fixed_atom_card_contractDiff_le_four [IsAntimatroid 𝒜]
    {a : α} (ha : ({a} : Finset α) ∈ 𝒜)
    (hd4 : (contractDiff 𝒜 a).card ≤ 4)
    (ihC :
      2 ≤ (antimatroidContract 𝒜 a).card →
        ∃ Q' ∈ antimatroidContract 𝒜 a,
          (removableElems (antimatroidContract 𝒜 a) Q').card = 1 ∧
            2 * ((antimatroidContract 𝒜 a).filter (fun Z' => Q' ⊆ Z')).card ≤
              (antimatroidContract 𝒜 a).card) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  by_cases hr2 : 2 ≤ (antimatroidAtoms 𝒜).card
  · have h4le : 4 ≤ 2 ^ (antimatroidAtoms 𝒜).card := by
      calc
        4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (antimatroidAtoms 𝒜).card := Nat.pow_le_pow_right (by omega) hr2
    exact exists_supIrred_two_mul_le_of_card_contractDiff_le_two_pow_atoms ha (le_trans hd4 h4le)
  · by_cases hd0 : (contractDiff 𝒜 a).card = 0
    · exact exists_supIrred_two_mul_le_of_card_contractDiff_le_two_unconditional ha (by omega)
    · have ha_atom : a ∈ antimatroidAtoms 𝒜 :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨{a}, ha, Finset.mem_singleton_self a⟩, ha⟩
      have hge1 : 1 ≤ (antimatroidAtoms 𝒜).card := Finset.card_pos.mpr ⟨a, ha_atom⟩
      have hc1 : (antimatroidAtoms 𝒜).card = 1 := by omega
      have huniq : ∀ b ∈ antimatroidAtoms 𝒜, b = a := by
        rcases Finset.card_eq_one.mp hc1 with ⟨b₀, hb₀⟩
        have hab₀ : a = b₀ := Finset.mem_singleton.mp (hb₀ ▸ ha_atom)
        subst hab₀
        intro b hb
        exact Finset.mem_singleton.mp (hb₀ ▸ hb)
      have hB_eq : antimatroidAvoid 𝒜 a = {∅} :=
        antimatroidAvoid_eq_singleton_empty_of_unique_atom huniq
      rcases card_antimatroidContract_eq_avoid_add_contractDiff ha with ⟨hC_eq, _⟩
      have hB1 : (antimatroidAvoid 𝒜 a).card = 1 := by simp [hB_eq]
      rcases ihC (by omega) with ⟨Q', hQ'c, hQ'irr, hQ'half⟩
      rcases exists_supIrred_two_mul_lt_of_unique_atom ha huniq hQ'c hQ'irr hQ'half with
        ⟨Q, hQi, _, hQlt⟩
      exact ⟨Q, hQi, le_of_lt hQlt⟩

/-! ### Top-Removable Coatom Structure, `|rem(E)| ≤ 2` Closure, and Coatom Seesaw -/

/-- No proper feasible set `X ⊂ ⋃ 𝒜` can contain all top-removable elements
`removableElems 𝒜 (⋃ 𝒜)` (since any maximal extension `W ⋖ ⋃ 𝒜` above `X` omits a top-removable
element). -/
lemma not_removableElems_top_subset_of_ssubset_top [h𝒜 : IsAntimatroid 𝒜]
    {X : Finset α} (hX : X ∈ 𝒜) (hss : X ⊂ 𝒜.biUnion id) :
    ¬ removableElems 𝒜 (𝒜.biUnion id) ⊆ X := by
  let E := 𝒜.biUnion id
  have hE : E ∈ 𝒜 := biUnion_mem_of_isAntimatroid 𝒜 (fun _ h => h)
  let T : Finset (Finset α) := 𝒜.filter (fun W => X ⊆ W ∧ W ⊂ E)
  have hT_ne : T.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, subset_rfl, hss⟩⟩
  rcases Finset.exists_max_image T Finset.card hT_ne with ⟨W, hWT, hWmax⟩
  rcases Finset.mem_filter.mp hWT with ⟨hW𝒜, hXW, hWss⟩
  rcases exists_insert_mem_of_not_subset hW𝒜 hE hWss.not_subset with
    ⟨u, hu_sdiff, hinsW⟩
  rcases Finset.mem_sdiff.mp hu_sdiff with ⟨huE, hu_notW⟩
  have hins_sub : insert u W ⊆ E := Finset.insert_subset_iff.mpr ⟨huE, hWss.subset⟩
  have hins_eq : insert u W = E := by
    by_contra hne
    have hss' : insert u W ⊂ E := lt_of_le_of_ne hins_sub hne
    have hinT' : insert u W ∈ T :=
      Finset.mem_filter.mpr ⟨hinsW, le_trans hXW (Finset.subset_insert u W), hss'⟩
    have hlt_c : W.card < (insert u W).card := by simp [hu_notW]
    exact not_lt_of_ge (hWmax (insert u W) hinT') hlt_c
  have her_eq : E.erase u = W := by rw [← hins_eq, Finset.erase_insert hu_notW]
  have hu_rem : u ∈ removableElems 𝒜 E :=
    Finset.mem_filter.mpr ⟨huE, her_eq ▸ hW𝒜⟩
  intro hsub_rem
  exact hu_notW (hXW (hsub_rem hu_rem))

/-- If a ground element `u ∈ ⋃ 𝒜` appears in at most half of `𝒜`
(`2 * |{X ∈ 𝒜 : u ∈ X}| ≤ |𝒜|`), any minimal feasible set `Q_u` containing `u` is join-irreducible
and satisfies `2 * (upperFilter Q_u).card ≤ 𝒜.card`. -/
theorem exists_supIrred_two_mul_le_of_two_mul_filter_mem_le [IsAntimatroid 𝒜]
    {u : α} (hu : u ∈ 𝒜.biUnion id)
    (hle : 2 * (𝒜.filter (fun X => u ∈ X)).card ≤ 𝒜.card) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧ u ∈ Q.val ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  let Su := 𝒜.filter (fun X => u ∈ X)
  have hSu_ne : Su.Nonempty := by
    rcases Finset.mem_biUnion.mp hu with ⟨X, hX, huX⟩
    exact ⟨X, Finset.mem_filter.mpr ⟨hX, huX⟩⟩
  rcases Finset.exists_min_image Su Finset.card hSu_ne with ⟨M, hMSu, hMmin⟩
  rcases Finset.mem_filter.mp hMSu with ⟨hM𝒜, huM⟩
  have hmin_u : ∀ Y ∈ 𝒜, Y ⊂ M → u ∉ Y := by
    intro Y hY hYM huY
    exact not_lt_of_ge (hMmin Y (Finset.mem_filter.mpr ⟨hY, huY⟩)) (Finset.card_lt_card hYM)
  let Q : AntimatroidLattice 𝒜 := ⟨M, hM𝒜⟩
  have hQ_irr : SupIrred Q := (supIrred_of_minimal_containing hM𝒜 huM hmin_u).2
  have hup_le : (upperFilter Q).card ≤ Su.card := by
    let f : AntimatroidLattice 𝒜 → Finset α := AntimatroidLattice.val
    have hf_inj : Set.InjOn f ((upperFilter Q) : Set _) :=
      fun _ _ _ _ h => AntimatroidLattice.ext h
    have hsub : (upperFilter Q).image f ⊆ Su := by
      intro X hX
      rcases Finset.mem_image.mp hX with ⟨Z, hQZ, rfl⟩
      rw [mem_upperFilter] at hQZ
      exact Finset.mem_filter.mpr ⟨Z.property, hQZ huM⟩
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card hsub
  exact ⟨Q, hQ_irr, huM, le_trans (Nat.mul_le_mul_left 2 hup_le) hle⟩

/-- **Small-Coatom-Degree (`|rem(⋃ 𝒜)| ≤ 2`) Exact `1/2` Theorem (Antimatroid Specialization of
Joshi–Waphare 2019, Theorem 1.3(A))**:
In any finite antimatroid `𝒜` (`2 ≤ |𝒜|`) whose top set `E = ⋃ 𝒜` has at most two removable
elements (`|removableElems 𝒜 E| ≤ 2` — so `E` is either join-irreducible or the join of two
join-irreducibles by `not_removableElems_top_subset_of_ssubset_top`, recovering the antimatroid
case of Joshi–Waphare *CGASA* 11(1), 2019, Theorem 1.3(A)), there exists a join-irreducible
`Q ∈ J(𝒜)` satisfying `2 * (upperFilter Q).card ≤ 𝒜.card` unconditionally. -/
theorem exists_supIrred_two_mul_le_of_card_removable_top_le_two [h𝒜 : IsAntimatroid 𝒜]
    (h2 : 2 ≤ 𝒜.card) (hrem2 : (removableElems 𝒜 (𝒜.biUnion id)).card ≤ 2) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  let E := 𝒜.biUnion id
  have hE : E ∈ 𝒜 := biUnion_mem_of_isAntimatroid 𝒜 (fun _ h => h)
  have hE_ne : E.Nonempty := by
    have hex : (𝒜.erase ∅).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem h𝒜.empty_mem]
      omega
    rcases hex with ⟨A, hAer⟩
    rcases Finset.mem_erase.mp hAer with ⟨hAne, hA𝒜⟩
    rcases Finset.nonempty_iff_ne_empty.mpr hAne with ⟨x, hxA⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hA𝒜, hxA⟩⟩
  rcases h𝒜.accessible hE hE_ne with ⟨r₀, hr₀E, hr₀_er⟩
  have hge1 : 1 ≤ (removableElems 𝒜 E).card :=
    Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨hr₀E, hr₀_er⟩⟩
  by_cases hc1 : (removableElems 𝒜 E).card = 1
  · let Q : AntimatroidLattice 𝒜 := ⟨E, hE⟩
    have hQ_irr : SupIrred Q := (antimatroid_supIrred_iff Q).mpr hc1
    have hup_sub : upperFilter Q ⊆ {Q} := by
      intro Z hQZ
      rw [mem_upperFilter] at hQZ
      have hZE : Z.val ⊆ E := fun z hz => Finset.mem_biUnion.mpr ⟨Z.val, Z.property, hz⟩
      exact Finset.mem_singleton.mpr (AntimatroidLattice.ext (Finset.Subset.antisymm hZE hQZ))
    have hup_le : (upperFilter Q).card ≤ 1 :=
      le_trans (Finset.card_le_card hup_sub) (by simp)
    exact ⟨Q, hQ_irr, by omega⟩
  · change (removableElems 𝒜 E).card ≤ 2 at hrem2
    have hc2 : (removableElems 𝒜 E).card = 2 := by omega
    rcases Finset.card_eq_two.mp hc2 with ⟨u₁, u₂, hne12, hrem_eq⟩
    have hu₁E : u₁ ∈ E := by
      have : u₁ ∈ removableElems 𝒜 E := by rw [hrem_eq]; simp
      exact (Finset.mem_filter.mp this).1
    have hu₂E : u₂ ∈ E := by
      have : u₂ ∈ removableElems 𝒜 E := by rw [hrem_eq]; simp
      exact (Finset.mem_filter.mp this).1
    let S₁ := 𝒜.filter (fun X => u₁ ∈ X)
    let S₂ := 𝒜.filter (fun X => u₂ ∈ X)
    have hinter_sub : S₁ ∩ S₂ ⊆ {E} := by
      intro X hX
      rcases Finset.mem_inter.mp hX with ⟨hX₁, hX₂⟩
      rcases Finset.mem_filter.mp hX₁ with ⟨hX𝒜, hu₁X⟩
      have hu₂X : u₂ ∈ X := (Finset.mem_filter.mp hX₂).2
      have hXE : X ⊆ E := fun z hz => Finset.mem_biUnion.mpr ⟨X, hX𝒜, hz⟩
      by_contra hneE
      rw [Finset.mem_singleton] at hneE
      have hss : X ⊂ E := lt_of_le_of_ne hXE hneE
      have hrem_sub : removableElems 𝒜 E ⊆ X := by
        rw [hrem_eq]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hu₁X
        · rcases Finset.mem_singleton.mp hz' with rfl
          exact hu₂X
      exact not_removableElems_top_subset_of_ssubset_top hX𝒜 hss hrem_sub
    have hinter_le : (S₁ ∩ S₂).card ≤ 1 :=
      le_trans (Finset.card_le_card hinter_sub) (by simp)
    have hunion_sub : S₁ ∪ S₂ ⊆ 𝒜.erase ∅ := by
      intro X hX
      rcases Finset.mem_union.mp hX with hX₁ | hX₂
      · rcases Finset.mem_filter.mp hX₁ with ⟨hX𝒜, hu₁X⟩
        exact Finset.mem_erase.mpr ⟨fun h => by simp [h] at hu₁X, hX𝒜⟩
      · rcases Finset.mem_filter.mp hX₂ with ⟨hX𝒜, hu₂X⟩
        exact Finset.mem_erase.mpr ⟨fun h => by simp [h] at hu₂X, hX𝒜⟩
    have hunion_le : (S₁ ∪ S₂).card ≤ 𝒜.card - 1 := by
      rw [← Finset.card_erase_of_mem h𝒜.empty_mem]
      exact Finset.card_le_card hunion_sub
    have hsum_le : S₁.card + S₂.card ≤ 𝒜.card := by
      have hadd := Finset.card_union_add_card_inter S₁ S₂
      omega
    by_cases hS₁ : 2 * S₁.card ≤ 𝒜.card
    · rcases exists_supIrred_two_mul_le_of_two_mul_filter_mem_le hu₁E hS₁ with ⟨Q, hQi, _, hQh⟩
      exact ⟨Q, hQi, hQh⟩
    · have hS₂ : 2 * S₂.card ≤ 𝒜.card := by omega
      rcases exists_supIrred_two_mul_le_of_two_mul_filter_mem_le hu₂E hS₂ with ⟨Q, hQi, _, hQh⟩
      exact ⟨Q, hQi, hQh⟩

/-- **Non-Boolean Non-Atom Top-Removable Element Existence Theorem**:
Whenever a finite antimatroid `𝒜` is non-Boolean (some ground element `v ∈ ⋃ 𝒜` is not a singleton
atom: `{v} ∉ 𝒜`), there exists at least one top-removable element `u ∈ removableElems 𝒜 (⋃ 𝒜)`
that is also not an atom (`{u} ∉ 𝒜`). -/
theorem exists_nonAtom_mem_removable_top_of_exists_not_singleton [h𝒜 : IsAntimatroid 𝒜]
    {v : α} (hv : v ∈ 𝒜.biUnion id) (hv_not : ({v} : Finset α) ∉ 𝒜) :
    ∃ u ∈ removableElems 𝒜 (𝒜.biUnion id), ({u} : Finset α) ∉ 𝒜 := by
  let E := 𝒜.biUnion id
  let Aset : Finset (Finset α) :=
    (E.filter (fun a => ({a} : Finset α) ∈ 𝒜)).image (fun a => ({a} : Finset α))
  have hAset_mem : Aset.biUnion id ∈ 𝒜 := by
    apply biUnion_mem_of_isAntimatroid
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  have hsubE : Aset.biUnion id ⊆ E := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨C, hC, hzC⟩
    rcases Finset.mem_image.mp hC with ⟨a, ha, rfl⟩
    dsimp only [id] at hzC
    rw [Finset.mem_singleton] at hzC
    exact hzC ▸ (Finset.mem_filter.mp ha).1
  have hv_notA : v ∉ Aset.biUnion id := by
    intro hvA
    rcases Finset.mem_biUnion.mp hvA with ⟨C, hC, hvC⟩
    rcases Finset.mem_image.mp hC with ⟨a, ha, rfl⟩
    dsimp only [id] at hvC
    rw [Finset.mem_singleton] at hvC
    exact hv_not (hvC ▸ (Finset.mem_filter.mp ha).2)
  have hss : Aset.biUnion id ⊂ E :=
    lt_of_le_of_ne hsubE (fun heq => hv_notA (heq ▸ hv))
  have hnot_sub := not_removableElems_top_subset_of_ssubset_top hAset_mem hss
  by_contra hall_atoms
  push Not at hall_atoms
  apply hnot_sub
  intro u hu_rem
  have huE : u ∈ E := (Finset.mem_filter.mp hu_rem).1
  have hu_atom : ({u} : Finset α) ∈ 𝒜 := hall_atoms u hu_rem
  exact Finset.mem_biUnion.mpr
    ⟨{u}, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huE, hu_atom⟩, rfl⟩,
      Finset.mem_singleton_self u⟩

/-- **Coatom Seesaw Exact `1/2` Closure Theorem**:
For any ground element `u ∈ ⋃ 𝒜`, either `|{X ∈ 𝒜 : u ∈ X}| ≤ |antimatroidAvoid 𝒜 u|` (closing
`2 * |↑Q_u| ≤ |𝒜|` immediately via a minimal `u`-containing join-irreducible `Q_u`), or any
half-frequent join-irreducible `J₀` of `antimatroidAvoid 𝒜 u` satisfying either
`|{X ∈ 𝒜 : u ∈ X ∧ J₀ ⊆ X}| ≤ |↑_{𝒜_{\bar{u}}} J₀|` or
`2 * |{X ∈ 𝒜 : u ∈ X ∧ J₀ ⊆ X}| ≤ |{X ∈ 𝒜 : u ∈ X}|` lifts via `liftAvoid J₀` to close
`2 * |↑(liftAvoid J₀)| ≤ |𝒜|`. -/
theorem exists_supIrred_two_mul_le_of_coatom_seesaw [IsAntimatroid 𝒜]
    {u : α} (hu : u ∈ 𝒜.biUnion id)
    (hseesaw :
      (𝒜.filter (fun X => u ∈ X)).card ≤ (antimatroidAvoid 𝒜 u).card ∨
        ∃ J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 u),
          SupIrred J₀ ∧
            2 * (upperFilter J₀).card ≤ (antimatroidAvoid 𝒜 u).card ∧
            ((𝒜.filter (fun X => u ∈ X ∧ J₀.val ⊆ X)).card ≤ (upperFilter J₀).card ∨
              2 * (𝒜.filter (fun X => u ∈ X ∧ J₀.val ⊆ X)).card ≤
                (𝒜.filter (fun X => u ∈ X)).card)) :
    ∃ Q : AntimatroidLattice 𝒜, SupIrred Q ∧ 2 * (upperFilter Q).card ≤ 𝒜.card := by
  have hpart :
      (𝒜.filter (fun X => u ∈ X)).card + (antimatroidAvoid 𝒜 u).card = 𝒜.card :=
    Finset.card_filter_add_card_filter_not (s := 𝒜) (p := fun X => u ∈ X)
  rcases hseesaw with hle_u | ⟨J₀, hJ₀_irr, hJ₀_half, hJ₀_u⟩
  · rcases exists_supIrred_two_mul_le_of_two_mul_filter_mem_le hu (by omega) with
      ⟨Q, hQi, _, hQh⟩
    exact ⟨Q, hQi, hQh⟩
  · let Q : AntimatroidLattice 𝒜 := ⟨J₀.val, (mem_antimatroidAvoid.mp J₀.property).1⟩
    have hQ_irr : SupIrred Q := (supIrred_antimatroidAvoid_iff u J₀).mp hJ₀_irr
    have hup_split :
        (upperFilter Q).card =
          (upperFilter J₀).card + (𝒜.filter (fun X => u ∈ X ∧ J₀.val ⊆ X)).card := by
      have hp :=
        Finset.card_filter_add_card_filter_not (s := upperFilter Q)
          (p := fun Z : AntimatroidLattice 𝒜 => u ∈ Z.val)
      have h_in :
          ((upperFilter Q).filter (fun Z => u ∈ Z.val)).card =
            (𝒜.filter (fun X => u ∈ X ∧ J₀.val ⊆ X)).card := by
        let S := 𝒜.filter (fun X => u ∈ X ∧ J₀.val ⊆ X)
        let f : Finset α → AntimatroidLattice 𝒜 := fun X =>
          if h : X ∈ 𝒜 then ⟨X, h⟩ else Q
        have hf_inj : Set.InjOn f (S : Set (Finset α)) := by
          intro X₁ hX₁ X₂ hX₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hX₁ hX₂
          have := congrArg AntimatroidLattice.val heq
          simpa [f, hX₁.1, hX₂.1] using this
        have hf_img : S.image f = (upperFilter Q).filter (fun Z => u ∈ Z.val) := by
          ext Z
          simp only [S, Finset.mem_image, Finset.mem_filter, mem_upperFilter]
          constructor
          · rintro ⟨X, ⟨hX𝒜, huX, hJ₀X⟩, rfl⟩
            simp only [f, hX𝒜, ↓reduceDIte]
            exact ⟨hJ₀X, huX⟩
          · rintro ⟨hQZ, huZ⟩
            exact ⟨Z.val, ⟨Z.property, huZ, hQZ⟩, by simp [f, Z.property]⟩
        change _ = S.card
        rw [← hf_img, Finset.card_image_of_injOn hf_inj]
      have h_out :
          ((upperFilter Q).filter (fun Z => u ∉ Z.val)).card = (upperFilter J₀).card := by
        let f₀ : AntimatroidLattice (antimatroidAvoid 𝒜 u) → AntimatroidLattice 𝒜 :=
          fun Y => ⟨Y.val, (mem_antimatroidAvoid.mp Y.property).1⟩
        have hf₀_inj : Set.InjOn f₀ ((upperFilter J₀) : Set _) := by
          intro Y₁ _ Y₂ _ h
          have hv : Y₁.val = Y₂.val := congrArg (fun Z : AntimatroidLattice 𝒜 => Z.val) h
          exact AntimatroidLattice.ext hv
        have hf₀_img : (upperFilter J₀).image f₀ = (upperFilter Q).filter (fun Z => u ∉ Z.val) := by
          ext Z
          simp only [f₀, Finset.mem_image, Finset.mem_filter, mem_upperFilter]
          constructor
          · rintro ⟨Y, hJ₀Y, rfl⟩
            exact ⟨hJ₀Y, (mem_antimatroidAvoid.mp Y.property).2⟩
          · rintro ⟨hQZ, huZ⟩
            exact ⟨⟨Z.val, mem_antimatroidAvoid.mpr ⟨Z.property, huZ⟩⟩, hQZ, rfl⟩
        rw [← hf₀_img, Finset.card_image_of_injOn hf₀_inj]
      omega
    by_cases hcmp : (𝒜.filter (fun X => u ∈ X)).card ≤ (antimatroidAvoid 𝒜 u).card
    · rcases exists_supIrred_two_mul_le_of_two_mul_filter_mem_le hu (by omega) with
        ⟨Qu, hQui, _, hQuh⟩
      exact ⟨Qu, hQui, hQuh⟩
    · rcases hJ₀_u with h1 | h2
      · exact ⟨Q, hQ_irr, by omega⟩
      · exact ⟨Q, hQ_irr, by omega⟩

end QuotientAndCoatomInduction

end TruthMines.UnionClosed
