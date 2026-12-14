import Mathlib.Data.Finset.Max
import TruthMines.UnionClosed.UpperSemimodular

/-!
# Antimatroids, Join-Distributive Upper Semimodular Lattices, and Exact Boundary-Cover Counting

A finite antimatroid `(E, 𝒜)` is a nonempty union-closed set system `𝒜 ⊆ 2^E` that is accessible
(`∀ X ∈ 𝒜, X ≠ ∅ → ∃ e ∈ X, X.erase e ∈ 𝒜`). Ordered by inclusion, finite antimatroids are
precisely the finite **join-distributive** (equivalently, upper locally distributive or
upper semimodular + meet-semidistributive) lattices (Dilworth 1940; Edelman 1980; Jamison 1980).

This module constructs the inclusion lattice `AntimatroidLattice 𝒜` of any finite antimatroid `𝒜`
and proves:
1. **Augmentation & Cover Characterization**: `X ⋖ Y` in `AntimatroidLattice 𝒜` iff
   `∃ e ∉ X.val, Y.val = insert e X.val`.
2. **Upper Semimodularity**: `IsUpperSemimodular (AntimatroidLattice 𝒜)` holds unconditionally.
3. **Join-Irreducible Root Characterization**: `SupIrred J` in `AntimatroidLattice 𝒜` iff `J` has a
   unique removable element (`(removableElems 𝒜 J.val).card = 1`).
4. **Exact Boundary-Cover Counting Identity**:
   `|∂(↑J)| = ∑ X ∈ ↑J, |removableElems 𝒜 X.val ∩ J.val|`,
   bridging `two_mul_card_upperFilter_le_of_le_boundaryCovers` directly to combinatorial removable-set
   counting on join-distributive lattices and anchoring `certificates/frankl-union-closed`.
5. **Element-Avoidance Sub-Antimatroid Induction & Coatom Surplus Decomposition**:
   For any `t : α`, `antimatroidAvoid 𝒜 t = {X ∈ 𝒜 : t ∉ X}` is a sub-antimatroid preserving
   `removableElems` and `SupIrred`, every minimal `t`-containing set in `𝒜` is join-irreducible with
   root `t`, and lifting `J₀` from `antimatroidAvoid 𝒜 t` to `J` in `𝒜` decomposes the boundary
   surplus into the `t`-avoiding base surplus plus `∑ X ∈ ↑J with t ∈ X, (|Rem_𝒜(X) ∩ J| - 1)`.
6. **Deletion-Filter Half-Size Criteria, Maximal Singleton Exact Split, & Rank-2 Core Factorization**:
   Connects the pure principal-filter formula `|∂(↑J)| + |J| * |↑J| = ∑_{e ∈ J} |{Z ∈ 𝒜 : J \ {e} ⊆ Z}|`
   directly to minimum-filter join-irreducibles `J* ∈ argmin_{Q ∈ J(𝒜)} |↑Q|` (with arbitrary deficit
   counts), proves that any maximal singleton join-irreducible `{r}` splits `𝒜` into exact halves
   (`2 * |↑{r}| = |𝒜|`), and establishes the canonical rank-2 core decomposition
   `X = J ∪ Core(X \ {r}) ∪ Core(X \ {a})`.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped BigOperators Classical

/-- A finite set family `𝒜` is an antimatroid if `∅ ∈ 𝒜`, `𝒜` is closed under binary unions, and
every nonempty feasible set admits a removable element. -/
class IsAntimatroid {α : Type*} (𝒜 : Finset (Finset α)) : Prop where
  empty_mem : ∅ ∈ 𝒜
  union_mem : ∀ ⦃X Y : Finset α⦄, X ∈ 𝒜 → Y ∈ 𝒜 → X ∪ Y ∈ 𝒜
  accessible : ∀ ⦃X : Finset α⦄, X ∈ 𝒜 → X.Nonempty → ∃ e ∈ X, X.erase e ∈ 𝒜

/-- The inclusion lattice of feasible sets of an antimatroid `𝒜`. -/
@[ext]
structure AntimatroidLattice {α : Type*} (𝒜 : Finset (Finset α)) where
  val : Finset α
  property : val ∈ 𝒜

section LatticeStructure

variable {α : Type*} {𝒜 : Finset (Finset α)}

noncomputable instance instFintypeAntimatroidLattice : Fintype (AntimatroidLattice 𝒜) :=
  Fintype.ofEquiv {X : Finset α // X ∈ 𝒜}
    { toFun := fun X => ⟨X.1, X.2⟩
      invFun := fun X => ⟨X.val, X.property⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma card_antimatroidLattice : Fintype.card (AntimatroidLattice 𝒜) = 𝒜.card := by
  have h1 : Fintype.card (AntimatroidLattice 𝒜) = Fintype.card {X : Finset α // X ∈ 𝒜} := by
    apply Fintype.card_congr
    exact
      { toFun := fun X => ⟨X.val, X.property⟩
        invFun := fun X => ⟨X.1, X.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h1, Fintype.card_coe]

lemma biUnion_mem_of_isAntimatroid [h𝒜 : IsAntimatroid 𝒜]
    (𝒮 : Finset (Finset α)) (h𝒮 : ∀ C ∈ 𝒮, C ∈ 𝒜) :
    𝒮.biUnion id ∈ 𝒜 := by
  induction 𝒮 using Finset.induction_on with
  | empty =>
    simpa using h𝒜.empty_mem
  | @insert A s _ ih =>
    rw [Finset.biUnion_insert]
    exact h𝒜.union_mem (h𝒮 A (Finset.mem_insert_self A s))
      (ih (fun C hC => h𝒮 C (Finset.mem_insert_of_mem hC)))

/-- The greatest feasible subset of `S` in an antimatroid `𝒜`. -/
noncomputable def feasibleCore (𝒜 : Finset (Finset α)) (S : Finset α) : Finset α :=
  (𝒜.filter (fun C => C ⊆ S)).biUnion id

lemma feasibleCore_mem [IsAntimatroid 𝒜] (S : Finset α) :
    feasibleCore 𝒜 S ∈ 𝒜 := by
  apply biUnion_mem_of_isAntimatroid
  intro C hC
  exact (Finset.mem_filter.mp hC).1

lemma feasibleCore_subset (𝒜 : Finset (Finset α)) (S : Finset α) :
    feasibleCore 𝒜 S ⊆ S := by
  intro x hx
  unfold feasibleCore at hx
  rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
  exact (Finset.mem_filter.mp hC).2 hxC

lemma subset_feasibleCore_of_mem {C S : Finset α} (hC : C ∈ 𝒜) (hsub : C ⊆ S) :
    C ⊆ feasibleCore 𝒜 S := by
  intro x hx
  unfold feasibleCore
  exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hsub⟩, hx⟩

/-- Lattice instance on `AntimatroidLattice 𝒜` with `⊔ = ∪` and `⊓ = feasibleCore (X ∩ Y)`. -/
noncomputable instance instLatticeAntimatroid [h𝒜 : IsAntimatroid 𝒜] :
    Lattice (AntimatroidLattice 𝒜) where
  le X Y := X.val ⊆ Y.val
  lt X Y := X.val ⊂ Y.val
  le_refl X := Finset.Subset.refl X.val
  le_trans _ _ _ := Finset.Subset.trans
  lt_iff_le_not_ge _ _ := Finset.ssubset_def
  le_antisymm _ _ h1 h2 := AntimatroidLattice.ext (Finset.Subset.antisymm h1 h2)
  sup X Y := ⟨X.val ∪ Y.val, h𝒜.union_mem X.property Y.property⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset
  inf X Y := ⟨feasibleCore 𝒜 (X.val ∩ Y.val), feasibleCore_mem (X.val ∩ Y.val)⟩
  inf_le_left X Y :=
    Finset.Subset.trans (feasibleCore_subset 𝒜 (X.val ∩ Y.val)) Finset.inter_subset_left
  inf_le_right X Y :=
    Finset.Subset.trans (feasibleCore_subset 𝒜 (X.val ∩ Y.val)) Finset.inter_subset_right
  le_inf Z _ _ hZX hZY :=
    subset_feasibleCore_of_mem Z.property (Finset.subset_inter hZX hZY)

noncomputable instance instOrderBotAntimatroid [h𝒜 : IsAntimatroid 𝒜] :
    OrderBot (AntimatroidLattice 𝒜) where
  bot := ⟨∅, h𝒜.empty_mem⟩
  bot_le _ := Finset.empty_subset _

@[simp]
lemma antimatroid_le_iff [IsAntimatroid 𝒜] {X Y : AntimatroidLattice 𝒜} :
    X ≤ Y ↔ X.val ⊆ Y.val := Iff.rfl

@[simp]
lemma antimatroid_lt_iff [IsAntimatroid 𝒜] {X Y : AntimatroidLattice 𝒜} :
    X < Y ↔ X.val ⊂ Y.val := Iff.rfl

@[simp]
lemma antimatroid_sup_val [IsAntimatroid 𝒜] (X Y : AntimatroidLattice 𝒜) :
    (X ⊔ Y).val = X.val ∪ Y.val := rfl

@[simp]
lemma antimatroid_bot_val [IsAntimatroid 𝒜] :
    (⊥ : AntimatroidLattice 𝒜).val = ∅ := rfl

/-- **Antimatroid Augmentation Lemma**: if `A, B ∈ 𝒜` with `¬ B ⊆ A`, there exists `e ∈ B \ A`
such that `insert e A ∈ 𝒜`. -/
theorem exists_insert_mem_of_not_subset [h𝒜 : IsAntimatroid 𝒜] {A B : Finset α}
    (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hnot : ¬ B ⊆ A) :
    ∃ e ∈ B \ A, insert e A ∈ 𝒜 := by
  let cands : Finset (Finset α) := 𝒜.filter (fun C => C ⊆ B ∧ ¬ C ⊆ A)
  have hcands_ne : cands.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hB, Finset.Subset.refl B, hnot⟩⟩
  rcases Finset.exists_min_image cands Finset.card hcands_ne with ⟨C, hC_mem, hC_min⟩
  have hC_props : C ∈ 𝒜 ∧ C ⊆ B ∧ ¬ C ⊆ A := by
    simpa [cands] using hC_mem
  have hC_ne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hC_props.2.2
    rw [hemp]
    exact Finset.empty_subset A
  rcases h𝒜.accessible hC_props.1 hC_ne with ⟨e, heC, herase_mem⟩
  have herase_sub_A : C.erase e ⊆ A := by
    by_contra hnotA
    have herase_in : C.erase e ∈ cands :=
      Finset.mem_filter.mpr
        ⟨herase_mem, Finset.Subset.trans (Finset.erase_subset e C) hC_props.2.1, hnotA⟩
    have hlt : (C.erase e).card < C.card := Finset.card_erase_lt_of_mem heC
    exact not_lt_of_ge (hC_min (C.erase e) herase_in) hlt
  have he_not_A : e ∉ A := by
    intro heA
    apply hC_props.2.2
    intro x hxC
    by_cases hxe : x = e
    · exact hxe ▸ heA
    · exact herase_sub_A (Finset.mem_erase.mpr ⟨hxe, hxC⟩)
  refine ⟨e, Finset.mem_sdiff.mpr ⟨hC_props.2.1 heC, he_not_A⟩, ?_⟩
  have hunion : A ∪ C = insert e A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hxA | hxC)
      · exact Or.inr hxA
      · by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr (herase_sub_A (Finset.mem_erase.mpr ⟨hxe, hxC⟩))
    · rintro (rfl | hxA)
      · exact Or.inr heC
      · exact Or.inl hxA
  rw [← hunion]
  exact h𝒜.union_mem hA hC_props.1

/-- Cover characterization in `AntimatroidLattice 𝒜`: `X ⋖ Y` iff `Y` adds a single new element to `X`. -/
theorem antimatroid_covBy_iff [IsAntimatroid 𝒜] (X Y : AntimatroidLattice 𝒜) :
    X ⋖ Y ↔ ∃ e ∉ X.val, Y.val = insert e X.val := by
  constructor
  · intro hcov
    have hnot : ¬ Y.val ⊆ X.val := fun hsub => not_le_of_gt hcov.lt hsub
    rcases exists_insert_mem_of_not_subset X.property Y.property hnot with ⟨e, he_sdiff, hins_mem⟩
    rcases Finset.mem_sdiff.mp he_sdiff with ⟨heY, henotX⟩
    let Z : AntimatroidLattice 𝒜 := ⟨insert e X.val, hins_mem⟩
    have hXZ : X < Z := Finset.ssubset_insert henotX
    have hZY : Z ≤ Y := Finset.insert_subset_iff.mpr ⟨heY, hcov.le⟩
    rcases hcov.eq_or_eq hXZ.le hZY with heq | heq
    · exact False.elim (hXZ.ne heq.symm)
    · refine ⟨e, henotX, ?_⟩
      exact (congrArg AntimatroidLattice.val heq).symm
  · rintro ⟨e, henotX, hYeq⟩
    refine ⟨?_, ?_⟩
    · rw [antimatroid_lt_iff, hYeq]
      exact Finset.ssubset_insert henotX
    · intro Z hXZ hZY
      rw [antimatroid_lt_iff] at hXZ hZY
      rw [hYeq] at hZY
      rcases (Finset.ssubset_iff_of_subset hXZ.1).mp hXZ with ⟨z, hzZ, hznotX⟩
      have hz_in_ins : z ∈ insert e X.val := hZY.1 hzZ
      rcases Finset.mem_insert.mp hz_in_ins with rfl | hzX
      · have hins_sub_Z : insert z X.val ⊆ Z.val := Finset.insert_subset_iff.mpr ⟨hzZ, hXZ.1⟩
        exact not_le_of_gt hZY hins_sub_Z
      · exact hznotX hzX

/-- **Upper Semimodularity of Finite Antimatroid (Join-Distributive) Lattices**:
For every finite antimatroid `𝒜`, `AntimatroidLattice 𝒜` is upper semimodular. -/
theorem isUpperSemimodular_antimatroidLattice [IsAntimatroid 𝒜] :
    IsUpperSemimodular (AntimatroidLattice 𝒜) := by
  intro A B hcov
  rcases (antimatroid_covBy_iff (A ⊓ B) A).mp hcov with ⟨e, _, hA_eq⟩
  have hinf_sub_B : (A ⊓ B).val ⊆ B.val := inf_le_right (a := A) (b := B)
  have he_not_B : e ∉ B.val := by
    intro heB
    have hA_sub_B : A.val ⊆ B.val := by
      rw [hA_eq]
      exact Finset.insert_subset_iff.mpr ⟨heB, hinf_sub_B⟩
    have hA_le_inf : A ≤ A ⊓ B := le_inf (le_refl A) hA_sub_B
    exact not_le_of_gt hcov.lt hA_le_inf
  apply (antimatroid_covBy_iff B (A ⊔ B)).mpr
  refine ⟨e, he_not_B, ?_⟩
  rw [antimatroid_sup_val, hA_eq, Finset.insert_union, Finset.union_eq_right.mpr hinf_sub_B]

/-- The set `Rem(X) = {e ∈ X : X.erase e ∈ 𝒜}` of removable elements of a feasible set `X`. -/
noncomputable def removableElems (𝒜 : Finset (Finset α)) (X : Finset α) : Finset α :=
  X.filter (fun e => X.erase e ∈ 𝒜)

/-- Characterization of join-irreducibles (`SupIrred`) in `AntimatroidLattice 𝒜` as feasible sets
with a unique removable element. -/
theorem antimatroid_supIrred_iff [h𝒜 : IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜) :
    SupIrred J ↔ (removableElems 𝒜 J.val).card = 1 := by
  constructor
  · intro hj
    have hJ_ne : J.val.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hJ_bot : J = ⊥ := AntimatroidLattice.ext hemp
      exact (bot_lt_of_supIrred hj).ne hJ_bot.symm
    rcases h𝒜.accessible J.property hJ_ne with ⟨r, hrJ, hrerase⟩
    have hr_rem : r ∈ removableElems 𝒜 J.val := Finset.mem_filter.mpr ⟨hrJ, hrerase⟩
    rw [Finset.card_eq_one]
    refine ⟨r, ?_⟩
    ext e
    simp only [Finset.mem_singleton]
    constructor
    · intro he_rem
      rcases Finset.mem_filter.mp he_rem with ⟨heJ, heerase⟩
      let Yr : AntimatroidLattice 𝒜 := ⟨J.val.erase r, hrerase⟩
      let Ye : AntimatroidLattice 𝒜 := ⟨J.val.erase e, heerase⟩
      have hcov_r : Yr ⋖ J :=
        (antimatroid_covBy_iff Yr J).mpr ⟨r, by dsimp [Yr]; simp, (Finset.insert_erase hrJ).symm⟩
      have hcov_e : Ye ⋖ J :=
        (antimatroid_covBy_iff Ye J).mpr ⟨e, by dsimp [Ye]; simp, (Finset.insert_erase heJ).symm⟩
      have heq_pred : Ye = Yr := by
        rw [(covBy_iff_eq_lowerPred hj).mp hcov_e, (covBy_iff_eq_lowerPred hj).mp hcov_r]
      have hval_eq : J.val.erase e = J.val.erase r := congrArg AntimatroidLattice.val heq_pred
      by_contra hne
      have hr_in : r ∈ J.val.erase e := Finset.mem_erase.mpr ⟨Ne.symm hne, hrJ⟩
      rw [hval_eq] at hr_in
      simp at hr_in
    · rintro rfl
      exact hr_rem
  · intro hcard1
    rcases Finset.card_eq_one.mp hcard1 with ⟨r, hrem_eq⟩
    have hr_in_rem : r ∈ removableElems 𝒜 J.val := by rw [hrem_eq]; simp
    rcases Finset.mem_filter.mp hr_in_rem with ⟨hrJ, _⟩
    have hsub_erase : ∀ Z : AntimatroidLattice 𝒜, Z < J → Z.val ⊆ J.val.erase r := by
      intro Z hZJ
      let T : Finset (AntimatroidLattice 𝒜) :=
        Finset.univ.filter (fun W : AntimatroidLattice 𝒜 => Z ≤ W ∧ W < J)
      rcases Finset.exists_max_image T (fun W => W.val.card)
          ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, le_rfl, hZJ⟩⟩ with
        ⟨W, hWT, hWmax⟩
      have hW_props : Z ≤ W ∧ W < J := (Finset.mem_filter.mp hWT).2
      have hnot : ¬ J.val ⊆ W.val := fun h => not_le_of_gt hW_props.2 h
      rcases exists_insert_mem_of_not_subset W.property J.property hnot with
        ⟨e, he_sdiff, hins_mem⟩
      rcases Finset.mem_sdiff.mp he_sdiff with ⟨heJ, henotW⟩
      let Wins : AntimatroidLattice 𝒜 := ⟨insert e W.val, hins_mem⟩
      have hWins_le_J : Wins ≤ J := Finset.insert_subset_iff.mpr ⟨heJ, hW_props.2.le⟩
      have hWins_eq_J : Wins = J := by
        by_contra hne
        have hlt : Wins < J := lt_of_le_of_ne hWins_le_J hne
        have hinT : Wins ∈ T := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨le_trans hW_props.1 (Finset.subset_insert e W.val), hlt⟩
        have hcard_lt : W.val.card < Wins.val.card := by
          show W.val.card < (insert e W.val).card
          simp [henotW]
        exact not_lt_of_ge (hWmax Wins hinT) hcard_lt
      have hW_eq_erase : W.val = J.val.erase e := by
        have hJval : insert e W.val = J.val := congrArg AntimatroidLattice.val hWins_eq_J
        rw [← hJval, Finset.erase_insert henotW]
      have he_rem : e ∈ removableElems 𝒜 J.val := by
        rw [removableElems, Finset.mem_filter, ← hW_eq_erase]
        exact ⟨heJ, W.property⟩
      rw [hrem_eq, Finset.mem_singleton] at he_rem
      subst he_rem
      rw [← hW_eq_erase]
      exact hW_props.1
    refine ⟨?_, ?_⟩
    · intro hmin
      have hle : J ≤ ⊥ := hmin bot_le
      have hemp : J.val = ∅ := Finset.subset_empty.mp hle
      rw [hemp] at hrJ
      simp at hrJ
    · intro B C hBC
      by_contra hnot
      push Not at hnot
      have hBlt : B < J := lt_of_le_of_ne (hBC ▸ le_sup_left) hnot.1
      have hClt : C < J := lt_of_le_of_ne (hBC ▸ le_sup_right) hnot.2
      have hBC_sub : (B ⊔ C).val ⊆ J.val.erase r :=
        Finset.union_subset (hsub_erase B hBlt) (hsub_erase C hClt)
      rw [hBC] at hBC_sub
      have hrin : r ∈ J.val.erase r := hBC_sub hrJ
      simp at hrin

/-- **Exact Antimatroid Boundary-Cover Counting Formula**:
In `AntimatroidLattice 𝒜`, the number of boundary covering edges `|∂(↑J)|` equals
`∑ X ∈ ↑J, |removableElems 𝒜 X.val ∩ J.val|`. -/
theorem card_boundaryCovers_antimatroid_eq_sum [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) :
    (boundaryCovers J).card =
      ∑ X ∈ upperFilter J, (removableElems 𝒜 X.val ∩ J.val).card := by
  let fiber (X : AntimatroidLattice 𝒜) : Finset (AntimatroidLattice 𝒜 × AntimatroidLattice 𝒜) :=
    (Finset.univ.filter (fun Y : AntimatroidLattice 𝒜 => Y ⋖ X ∧ ¬ J ≤ Y)).image
      (fun Y => (Y, X))
  have hpart : boundaryCovers J = (upperFilter J).biUnion fiber := by
    ext ⟨Y, X⟩
    simp only [fiber, mem_boundaryCovers, Finset.mem_biUnion, mem_upperFilter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hcov, hJX, hnotJY⟩
      exact ⟨X, hJX, Y, ⟨hcov, hnotJY⟩, rfl, rfl⟩
    · rintro ⟨X', hJX', Y', ⟨hcov, hnotJY'⟩, rfl, rfl⟩
      exact ⟨hcov, hJX', hnotJY'⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro X hX
    have hJX : J ≤ X := mem_upperFilter.mp hX
    have hcard_fiber :
        (fiber X).card =
          (Finset.univ.filter (fun Y : AntimatroidLattice 𝒜 => Y ⋖ X ∧ ¬ J ≤ Y)).card := by
      unfold fiber
      apply Finset.card_image_of_injOn
      intro Y₁ _ Y₂ _ heq
      exact (Prod.mk.inj heq).1
    rw [hcard_fiber]
    symm
    let S : Finset α := removableElems 𝒜 X.val ∩ J.val
    let f : α → AntimatroidLattice 𝒜 := fun e =>
      if hmem : X.val.erase e ∈ 𝒜 then ⟨X.val.erase e, hmem⟩ else X
    have hf_inj : Set.InjOn f (S : Set α) := by
      intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_coe] at he₁ he₂
      simp only [S, Finset.mem_inter, removableElems, Finset.mem_filter] at he₁ he₂
      have hm₁ : X.val.erase e₁ ∈ 𝒜 := he₁.1.2
      have hm₂ : X.val.erase e₂ ∈ 𝒜 := he₂.1.2
      have hval : X.val.erase e₁ = X.val.erase e₂ := by
        have := congrArg AntimatroidLattice.val heq
        simpa [f, hm₁, hm₂] using this
      by_contra hne
      have hin : e₁ ∈ X.val.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁.1.1⟩
      rw [← hval] at hin
      simp at hin
    have hf_img :
        S.image f = Finset.univ.filter (fun Y : AntimatroidLattice 𝒜 => Y ⋖ X ∧ ¬ J ≤ Y) := by
      ext Y
      simp only [S, Finset.mem_image, Finset.mem_inter, removableElems, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨⟨heX, herase⟩, heJ⟩, rfl⟩
        simp only [f, herase, ↓reduceDIte]
        refine ⟨?_, ?_⟩
        · apply (antimatroid_covBy_iff ⟨X.val.erase e, herase⟩ X).mpr
          exact ⟨e, by simp, (Finset.insert_erase heX).symm⟩
        · intro hJY
          have : e ∈ X.val.erase e := hJY heJ
          simp at this
      · rintro ⟨hcov, hnotJY⟩
        rcases (antimatroid_covBy_iff Y X).mp hcov with ⟨e, henotY, hXeq⟩
        have heX : e ∈ X.val := by
          rw [hXeq]; exact Finset.mem_insert_self e Y.val
        have hY_erase : Y.val = X.val.erase e := by
          rw [hXeq, Finset.erase_insert henotY]
        have herase_mem : X.val.erase e ∈ 𝒜 := hY_erase ▸ Y.property
        have heJ : e ∈ J.val := by
          by_contra henotJ
          apply hnotJY
          intro u huJ
          have huX : u ∈ X.val := hJX huJ
          rw [hXeq] at huX
          rcases Finset.mem_insert.mp huX with rfl | huY
          · exact False.elim (henotJ huJ)
          · exact huY
        refine ⟨e, ⟨⟨heX, herase_mem⟩, heJ⟩, ?_⟩
        simp only [f, herase_mem, ↓reduceDIte]
        exact AntimatroidLattice.ext hY_erase.symm
    change S.card = _
    rw [← hf_img, Finset.card_image_of_injOn hf_inj]
  · intro X₁ _ X₂ _ hne
    change Disjoint (fiber X₁) (fiber X₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [fiber, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨Y₁, _, rfl⟩
    rcases hp₂ with ⟨Y₂, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm

/-- **Combinatorial Antimatroid Half-Size Criterion**:
If `(upperFilter J).card ≤ ∑ X ∈ upperFilter J, |removableElems 𝒜 X.val ∩ J.val|`, then
`2 * (upperFilter J).card ≤ 𝒜.card`. -/
theorem two_mul_card_upperFilter_antimatroid_le_of_sum_removable [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜)
    (hsum : (upperFilter J).card ≤
      ∑ X ∈ upperFilter J, (removableElems 𝒜 X.val ∩ J.val).card) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  have hbd : (upperFilter J).card ≤ (boundaryCovers J).card := by
    rw [card_boundaryCovers_antimatroid_eq_sum J]
    exact hsum
  have hle := two_mul_card_upperFilter_le_of_le_boundaryCovers hbd
  rwa [card_antimatroidLattice] at hle

end LatticeStructure

/-! ### Element-Avoidance Sub-Antimatroid Induction and Exact Surplus Decomposition -/

section ElementAvoidanceInduction

variable {α : Type*} {𝒜 : Finset (Finset α)}

/-- The `t`-avoiding trace `𝒜 \ t = {X ∈ 𝒜 : t ∉ X}` of a finite antimatroid `𝒜`. -/
noncomputable def antimatroidAvoid (𝒜 : Finset (Finset α)) (t : α) : Finset (Finset α) :=
  𝒜.filter (fun X => t ∉ X)

@[simp]
lemma mem_antimatroidAvoid {t : α} {X : Finset α} :
    X ∈ antimatroidAvoid 𝒜 t ↔ X ∈ 𝒜 ∧ t ∉ X :=
  Finset.mem_filter

/-- For every element `t`, `antimatroidAvoid 𝒜 t` is unconditionally an antimatroid. -/
instance instIsAntimatroidAvoid [h𝒜 : IsAntimatroid 𝒜] (t : α) :
    IsAntimatroid (antimatroidAvoid 𝒜 t) where
  empty_mem := Finset.mem_filter.mpr ⟨h𝒜.empty_mem, by simp⟩
  union_mem := by
    intro X Y hX hY
    rcases Finset.mem_filter.mp hX with ⟨hX𝒜, htX⟩
    rcases Finset.mem_filter.mp hY with ⟨hY𝒜, htY⟩
    refine Finset.mem_filter.mpr ⟨h𝒜.union_mem hX𝒜 hY𝒜, ?_⟩
    simp [htX, htY]
  accessible := by
    intro X hX hXne
    rcases Finset.mem_filter.mp hX with ⟨hX𝒜, htX⟩
    rcases h𝒜.accessible hX𝒜 hXne with ⟨e, heX, herase⟩
    refine ⟨e, heX, Finset.mem_filter.mpr ⟨herase, ?_⟩⟩
    intro ht_er
    exact htX (Finset.mem_of_mem_erase ht_er)

/-- Removable elements of any `t`-avoiding set `X` are identical in `antimatroidAvoid 𝒜 t` and `𝒜`. -/
lemma removableElems_antimatroidAvoid {t : α} {X : Finset α} (ht : t ∉ X) :
    removableElems (antimatroidAvoid 𝒜 t) X = removableElems 𝒜 X := by
  ext e
  simp only [removableElems, Finset.mem_filter, mem_antimatroidAvoid]
  constructor
  · rintro ⟨heX, herase, _⟩
    exact ⟨heX, herase⟩
  · rintro ⟨heX, herase⟩
    refine ⟨heX, herase, ?_⟩
    intro ht_er
    exact ht (Finset.mem_of_mem_erase ht_er)

/-- Canonical inclusion lift of a feasible set from `antimatroidAvoid 𝒜 t` to `𝒜`. -/
def liftAvoid {t : α} (X : AntimatroidLattice (antimatroidAvoid 𝒜 t)) :
    AntimatroidLattice 𝒜 :=
  ⟨X.val, (Finset.mem_filter.mp X.property).1⟩

lemma not_mem_of_avoid {t : α} (X : AntimatroidLattice (antimatroidAvoid 𝒜 t)) :
    t ∉ X.val :=
  (Finset.mem_filter.mp X.property).2

/-- A `t`-avoiding feasible set is join-irreducible in `antimatroidAvoid 𝒜 t` iff its lift is
join-irreducible in `𝒜`. -/
theorem supIrred_antimatroidAvoid_iff [IsAntimatroid 𝒜] (t : α)
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 t)) :
    SupIrred J₀ ↔ SupIrred (liftAvoid J₀) := by
  rw [antimatroid_supIrred_iff, antimatroid_supIrred_iff]
  change (removableElems (antimatroidAvoid 𝒜 t) J₀.val).card = 1 ↔
    (removableElems 𝒜 J₀.val).card = 1
  rw [removableElems_antimatroidAvoid (not_mem_of_avoid J₀)]

/-- Every minimal `t`-containing feasible set in `𝒜` has unique removable element `t` and is
therefore join-irreducible in `AntimatroidLattice 𝒜`. -/
theorem supIrred_of_minimal_containing [h𝒜 : IsAntimatroid 𝒜] {t : α} {M : Finset α}
    (hM : M ∈ 𝒜) (htM : t ∈ M) (hmin : ∀ Y ∈ 𝒜, Y ⊂ M → t ∉ Y) :
    removableElems 𝒜 M = {t} ∧ SupIrred (⟨M, hM⟩ : AntimatroidLattice 𝒜) := by
  rcases h𝒜.accessible hM ⟨t, htM⟩ with ⟨e, heM, herase⟩
  have hsub : M.erase e ⊂ M := Finset.erase_ssubset heM
  have ht_not_er : t ∉ M.erase e := hmin (M.erase e) herase hsub
  have het : e = t := by
    by_contra hne
    exact ht_not_er (Finset.mem_erase.mpr ⟨Ne.symm hne, htM⟩)
  subst het
  have hrem_eq : removableElems 𝒜 M = {e} := by
    ext u
    simp only [removableElems, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨huM, huerase⟩
      have husub : M.erase u ⊂ M := Finset.erase_ssubset huM
      have he_not : e ∉ M.erase u := hmin (M.erase u) huerase husub
      by_contra hne
      exact he_not (Finset.mem_erase.mpr ⟨Ne.symm hne, htM⟩)
    · rintro rfl
      exact ⟨htM, herase⟩
  refine ⟨hrem_eq, ?_⟩
  rw [antimatroid_supIrred_iff]
  change (removableElems 𝒜 M).card = 1
  rw [hrem_eq, Finset.card_singleton]

/-- Upper-filter decomposition when lifting `J₀` from `antimatroidAvoid 𝒜 t` to `𝒜`. -/
theorem card_upperFilter_liftAvoid_eq [IsAntimatroid 𝒜] {t : α}
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 t)) :
    (upperFilter (liftAvoid J₀)).card =
      (upperFilter J₀).card +
        ((upperFilter (liftAvoid J₀)).filter (fun X => t ∈ X.val)).card := by
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := upperFilter (liftAvoid J₀))
      (p := fun X : AntimatroidLattice 𝒜 => t ∉ X.val)
  have h0_eq :
      ((upperFilter (liftAvoid J₀)).filter (fun X => t ∉ X.val)).card =
        (upperFilter J₀).card := by
    symm
    let f : AntimatroidLattice (antimatroidAvoid 𝒜 t) → AntimatroidLattice 𝒜 := liftAvoid
    have hf_inj : Function.Injective f := by
      intro A B heq
      apply AntimatroidLattice.ext
      simpa [f, liftAvoid] using congrArg (fun Z : AntimatroidLattice 𝒜 => Z.val) heq
    have hf_img :
        (upperFilter J₀).image f =
          (upperFilter (liftAvoid J₀)).filter (fun X => t ∉ X.val) := by
      ext X
      simp only [f, liftAvoid, Finset.mem_image, mem_upperFilter, Finset.mem_filter,
        antimatroid_le_iff]
      constructor
      · rintro ⟨Y, hJ₀Y, rfl⟩
        exact ⟨hJ₀Y, not_mem_of_avoid Y⟩
      · rintro ⟨hJ₀X, htX⟩
        exact ⟨⟨X.val, Finset.mem_filter.mpr ⟨X.property, htX⟩⟩, hJ₀X, rfl⟩
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj]
  have h1_eq :
      (upperFilter (liftAvoid J₀)).filter (fun X => ¬ t ∉ X.val) =
        (upperFilter (liftAvoid J₀)).filter (fun X => t ∈ X.val) := by
    ext X
    simp
  rw [← hsplit, h0_eq, h1_eq]

/-- **Exact Coatom / Element-Avoidance Boundary-Cover Decomposition**:
Lifting `J₀` from `antimatroidAvoid 𝒜 t` to `J = liftAvoid J₀` in `𝒜` splits `|∂_𝒜(↑J)|` into
`|∂_{𝒜 \ t}(↑J₀)|` plus the removable-intersection sum over `t`-containing sets above `J`. -/
theorem card_boundaryCovers_liftAvoid_eq [IsAntimatroid 𝒜] {t : α}
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 t)) :
    (boundaryCovers (liftAvoid J₀)).card =
      (boundaryCovers J₀).card +
        ∑ X ∈ (upperFilter (liftAvoid J₀)).filter (fun X => t ∈ X.val),
          (removableElems 𝒜 X.val ∩ J₀.val).card := by
  rw [card_boundaryCovers_antimatroid_eq_sum (liftAvoid J₀),
    card_boundaryCovers_antimatroid_eq_sum J₀]
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (s := upperFilter (liftAvoid J₀))
      (p := fun X : AntimatroidLattice 𝒜 => t ∉ X.val)
      (f := fun X : AntimatroidLattice 𝒜 => (removableElems 𝒜 X.val ∩ J₀.val).card)).symm
  change ∑ X ∈ upperFilter (liftAvoid J₀), (removableElems 𝒜 X.val ∩ J₀.val).card = _
  rw [hsplit]
  congr 1
  · symm
    let f : AntimatroidLattice (antimatroidAvoid 𝒜 t) → AntimatroidLattice 𝒜 := liftAvoid
    have hf_inj : Function.Injective f := by
      intro A B heq
      apply AntimatroidLattice.ext
      simpa [f, liftAvoid] using congrArg (fun Z : AntimatroidLattice 𝒜 => Z.val) heq
    have hf_img :
        (upperFilter J₀).image f =
          (upperFilter (liftAvoid J₀)).filter (fun X => t ∉ X.val) := by
      ext X
      simp only [f, liftAvoid, Finset.mem_image, mem_upperFilter, Finset.mem_filter,
        antimatroid_le_iff]
      constructor
      · rintro ⟨Y, hJ₀Y, rfl⟩
        exact ⟨hJ₀Y, not_mem_of_avoid Y⟩
      · rintro ⟨hJ₀X, htX⟩
        exact ⟨⟨X.val, Finset.mem_filter.mpr ⟨X.property, htX⟩⟩, hJ₀X, rfl⟩
    rw [← hf_img, Finset.sum_image (fun A _ B _ h => hf_inj h)]
    refine Finset.sum_congr rfl ?_
    intro Y _
    dsimp [f, liftAvoid]
    rw [removableElems_antimatroidAvoid (not_mem_of_avoid Y)]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext X
    simp

/-- **Exact Coatom Surplus Decomposition Identity**:
For any `J₀` in `antimatroidAvoid 𝒜 t`, the net boundary surplus `|∂(↑J)| - |↑J|` in `𝒜` equals
the base surplus `|∂(↑J₀)| - |↑J₀|` in `antimatroidAvoid 𝒜 t` plus
`∑_{X ∈ ↑J, t ∈ X} (|Rem_𝒜(X) ∩ J₀| - 1)`. -/
theorem boundarySurplus_liftAvoid_eq [IsAntimatroid 𝒜] {t : α}
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 t)) :
    ((boundaryCovers (liftAvoid J₀)).card : ℤ) - ((upperFilter (liftAvoid J₀)).card : ℤ) =
      (((boundaryCovers J₀).card : ℤ) - ((upperFilter J₀).card : ℤ)) +
        ∑ X ∈ (upperFilter (liftAvoid J₀)).filter (fun X => t ∈ X.val),
          (((removableElems 𝒜 X.val ∩ J₀.val).card : ℤ) - 1) := by
  rw [card_boundaryCovers_liftAvoid_eq J₀, card_upperFilter_liftAvoid_eq J₀]
  have hsum_int :
      ∀ s : Finset (AntimatroidLattice 𝒜),
        ∑ X ∈ s, (((removableElems 𝒜 X.val ∩ J₀.val).card : ℤ) - 1) =
          ((∑ X ∈ s, (removableElems 𝒜 X.val ∩ J₀.val).card : ℕ) : ℤ) - (s.card : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s hnot ih =>
      rw [Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, ih]
      omega
  rw [hsum_int]
  omega

/-- Inductive half-size transfer along `t`-deletion with net surplus cancellation: if the base
boundary surplus `|∂(↑J₀)| - |↑J₀|` in `antimatroidAvoid 𝒜 t` offsets any `t`-fiber deficit so
that the total net surplus in `𝒜` is nonnegative, then `2 * |↑(liftAvoid J₀)| ≤ |𝒜|`. -/
theorem two_mul_card_upperFilter_liftAvoid_le_of_nonneg_net_surplus [IsAntimatroid 𝒜] {t : α}
    (J₀ : AntimatroidLattice (antimatroidAvoid 𝒜 t))
    (hnet :
      (0 : ℤ) ≤
        (((boundaryCovers J₀).card : ℤ) - ((upperFilter J₀).card : ℤ)) +
          ∑ X ∈ (upperFilter (liftAvoid J₀)).filter (fun X => t ∈ X.val),
            (((removableElems 𝒜 X.val ∩ J₀.val).card : ℤ) - 1)) :
    2 * (upperFilter (liftAvoid J₀)).card ≤ 𝒜.card := by
  have hsurp := boundarySurplus_liftAvoid_eq J₀
  have hbd_int : (0 : ℤ) ≤
      ((boundaryCovers (liftAvoid J₀)).card : ℤ) - ((upperFilter (liftAvoid J₀)).card : ℤ) := by
    rw [hsurp]
    exact hnet
  have hbd : (upperFilter (liftAvoid J₀)).card ≤ (boundaryCovers (liftAvoid J₀)).card := by
    omega
  have hle := two_mul_card_upperFilter_le_of_le_boundaryCovers hbd
  rwa [card_antimatroidLattice] at hle

/-- **Exact Deletion-Filter Boundary Identity**:
By union closure with `J`, `|∂(↑J)|` equals the sum over `e ∈ J` of the number of feasible sets
`Y ∈ 𝒜` containing `J \ {e}` and avoiding `e` (eliminating `removableElems` completely). -/
theorem card_boundaryCovers_antimatroid_eq_sum_erase [h𝒜 : IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) :
    (boundaryCovers J).card =
      ∑ e ∈ J.val, (𝒜.filter (fun Y => J.val.erase e ⊆ Y ∧ e ∉ Y)).card := by
  rw [card_boundaryCovers_antimatroid_eq_sum J]
  have hinter :
      ∀ X ∈ upperFilter J,
        (removableElems 𝒜 X.val ∩ J.val).card =
          ∑ e ∈ J.val, if e ∈ removableElems 𝒜 X.val then (1 : ℕ) else 0 := by
    intro X _
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, card_filter_eq_sum_ite]
  rw [Finset.sum_congr rfl hinter, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e heJ
  rw [← card_filter_eq_sum_ite]
  let L_e : Finset (AntimatroidLattice 𝒜) :=
    (upperFilter J).filter (fun X => e ∈ removableElems 𝒜 X.val)
  let R_e : Finset (Finset α) :=
    𝒜.filter (fun Y => J.val.erase e ⊆ Y ∧ e ∉ Y)
  change L_e.card = R_e.card
  let g : AntimatroidLattice 𝒜 → Finset α := fun X => X.val.erase e
  have hg_inj : Set.InjOn g (L_e : Set (AntimatroidLattice 𝒜)) := by
    intro X₁ hX₁ X₂ hX₂ heq
    rw [Finset.mem_coe] at hX₁ hX₂
    have heX₁ : e ∈ X₁.val := (mem_upperFilter.mp (Finset.mem_filter.mp hX₁).1) heJ
    have heX₂ : e ∈ X₂.val := (mem_upperFilter.mp (Finset.mem_filter.mp hX₂).1) heJ
    apply AntimatroidLattice.ext
    rw [← Finset.insert_erase heX₁, ← Finset.insert_erase heX₂]
    exact congrArg (insert e) heq
  have hg_img : L_e.image g = R_e := by
    ext Y
    simp only [g, L_e, R_e, Finset.mem_image, Finset.mem_filter, mem_upperFilter,
      antimatroid_le_iff, removableElems]
    constructor
    · rintro ⟨X, ⟨hJX, _, herase⟩, rfl⟩
      exact ⟨herase, Finset.erase_subset_erase e hJX, Finset.notMem_erase e X.val⟩
    · rintro ⟨hY𝒜, hsub, henotY⟩
      have hunion_eq : Y ∪ J.val = insert e Y := by
        ext u
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (huY | huJ)
          · exact Or.inr huY
          · by_cases hue : u = e
            · exact Or.inl hue
            · exact Or.inr (hsub (Finset.mem_erase.mpr ⟨hue, huJ⟩))
        · rintro (rfl | huY)
          · exact Or.inr heJ
          · exact Or.inl huY
      let X : AntimatroidLattice 𝒜 := ⟨Y ∪ J.val, h𝒜.union_mem hY𝒜 J.property⟩
      have hX_erase : X.val.erase e = Y := by
        change (Y ∪ J.val).erase e = Y
        rw [hunion_eq, Finset.erase_insert henotY]
      refine ⟨X, ⟨Finset.subset_union_right, Finset.subset_union_right heJ, ?_⟩, hX_erase⟩
      rw [hX_erase]
      exact hY𝒜
  rw [← hg_img, Finset.card_image_of_injOn hg_inj]

/-- Pure principal-filter form of the antimatroid boundary-cover count:
`|∂(↑J)| + |J| * |↑J| = ∑_{e ∈ J} |{Z ∈ 𝒜 : J \ {e} ⊆ Z}|`. -/
theorem card_boundaryCovers_add_mul_upperFilter_eq_sum_erase [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) :
    (boundaryCovers J).card + J.val.card * (upperFilter J).card =
      ∑ e ∈ J.val, (𝒜.filter (fun Z => J.val.erase e ⊆ Z)).card := by
  rw [card_boundaryCovers_antimatroid_eq_sum_erase J]
  have hmul : J.val.card * (upperFilter J).card = ∑ _e ∈ J.val, (upperFilter J).card := by
    simp
  rw [hmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e heJ
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := 𝒜.filter (fun Z => J.val.erase e ⊆ Z))
      (p := fun Z : Finset α => e ∉ Z)
  rw [← hsplit]
  congr 1
  · congr 1
    ext Z
    simp only [Finset.mem_filter]
    tauto
  · let h : AntimatroidLattice 𝒜 → Finset α := fun X => X.val
    have hh_inj : Function.Injective h := fun A B heq => AntimatroidLattice.ext heq
    have hh_img :
        (upperFilter J).image h =
          (𝒜.filter (fun Z => J.val.erase e ⊆ Z)).filter (fun Z => ¬ e ∉ Z) := by
      ext Z
      simp only [h, Finset.mem_image, mem_upperFilter, antimatroid_le_iff, Finset.mem_filter,
        Classical.not_not]
      constructor
      · rintro ⟨X, hJX, rfl⟩
        exact ⟨⟨X.property, Finset.Subset.trans (Finset.erase_subset e J.val) hJX⟩, hJX heJ⟩
      · rintro ⟨⟨hZ𝒜, hsub⟩, heZ⟩
        refine ⟨⟨Z, hZ𝒜⟩, ?_, rfl⟩
        rw [← Finset.insert_erase heJ]
        exact Finset.insert_subset_iff.mpr ⟨heZ, hsub⟩
    rw [← Finset.card_image_of_injective (upperFilter J) hh_inj, hh_img]

/-- **Deletion-Filter Half-Size Criterion (Multi-Deficit Ready)**:
For *any* feasible set `J` in an antimatroid `𝒜` (with arbitrarily many deficit elements), if
`(|J| + 1) * |↑J| ≤ ∑_{e ∈ J} |{Z ∈ 𝒜 : J \ {e} ⊆ Z}|`, then `|↑J| ≤ |∂(↑J)|` and
`2 * |↑J| ≤ |𝒜|`. -/
theorem two_mul_card_upperFilter_antimatroid_le_of_sum_erase [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜)
    (hsum : (J.val.card + 1) * (upperFilter J).card ≤
      ∑ e ∈ J.val, (𝒜.filter (fun Z => J.val.erase e ⊆ Z)).card) :
    (upperFilter J).card ≤ (boundaryCovers J).card ∧
      2 * (upperFilter J).card ≤ 𝒜.card := by
  have hid := card_boundaryCovers_add_mul_upperFilter_eq_sum_erase J
  have hmul : (J.val.card + 1) * (upperFilter J).card =
      J.val.card * (upperFilter J).card + (upperFilter J).card := by
    rw [Nat.add_one_mul]
  have hbd : (upperFilter J).card ≤ (boundaryCovers J).card := by
    omega
  have hle := two_mul_card_upperFilter_le_of_le_boundaryCovers hbd
  rw [card_antimatroidLattice] at hle
  exact ⟨hbd, hle⟩

/-- **Minimum-Filter Master Deletion-Filter Reduction**:
Let `J*` be a minimum-filter join-irreducible (`∀ Q ∈ J(𝒜), |↑J*| ≤ |↑Q|`). Whenever a witness
assignment `φ : α → AntimatroidLattice 𝒜` with `SupIrred (φ e)` for `e ∈ J*` satisfies
`|↑J*| + ∑_{e ∈ J*} |↑(φ e)| ≤ ∑_{e ∈ J*} |{Z ∈ 𝒜 : J* \ {e} ⊆ Z}|`, minimality of `|↑J*|`
cancels `∑ |↑(φ e)| ≥ |J*| * |↑J*|` globally (without requiring order-lowering matchings on proper
lower ideals) and yields `|↑J*| ≤ |∂(↑J*)|` and `2 * |↑J*| ≤ |𝒜|`. -/
theorem two_mul_card_upperFilter_of_min_upperFilter_of_master_erase_bound [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜)
    (hmin : ∀ Q ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter Q).card)
    (φ : α → AntimatroidLattice 𝒜)
    (hφ_irr : ∀ e ∈ J.val, SupIrred (φ e))
    (hmaster :
      (upperFilter J).card + ∑ e ∈ J.val, (upperFilter (φ e)).card ≤
        ∑ e ∈ J.val, (𝒜.filter (fun Z => J.val.erase e ⊆ Z)).card) :
    (upperFilter J).card ≤ (boundaryCovers J).card ∧
      2 * (upperFilter J).card ≤ 𝒜.card := by
  apply two_mul_card_upperFilter_antimatroid_le_of_sum_erase J
  have hle_sum :
      J.val.card * (upperFilter J).card ≤ ∑ e ∈ J.val, (upperFilter (φ e)).card := by
    have hconst : J.val.card * (upperFilter J).card = ∑ _e ∈ J.val, (upperFilter J).card := by
      simp
    rw [hconst]
    apply Finset.sum_le_sum
    intro e he
    exact hmin (φ e) (mem_supIrredFinset.mpr (hφ_irr e he))
  have hmul : (J.val.card + 1) * (upperFilter J).card =
      J.val.card * (upperFilter J).card + (upperFilter J).card := by
    rw [Nat.add_one_mul]
  omega

/-- **Maximal Singleton Exact Half-Split Theorem**:
Any singleton feasible set `J = {r}` that is maximal among join-irreducibles of `𝒜` (in particular,
any rank-1 minimum-filter join-irreducible `J* ∈ argmin_{Q ∈ J(𝒜)} |↑Q|`) belongs to `D(L)`, has
`|∂(↑J)| = |↑J|`, and splits `𝒜` into two exact halves: `2 * |↑J| = |𝒜|`. -/
theorem mem_dl_and_two_mul_card_upperFilter_eq_of_maximal_singleton [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) (hcard1 : J.val.card = 1)
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J) :
    (∀ X : AntimatroidLattice 𝒜, J ≤ X → ∃ Y : AntimatroidLattice 𝒜, Y ⋖ X ∧ ¬ J ≤ Y) ∧
      (boundaryCovers J).card = (upperFilter J).card ∧
      2 * (upperFilter J).card = 𝒜.card := by
  rcases Finset.card_eq_one.mp hcard1 with ⟨r, hJr⟩
  have hdl : ∀ X : AntimatroidLattice 𝒜, J ≤ X →
      ∃ Y : AntimatroidLattice 𝒜, Y ⋖ X ∧ ¬ J ≤ Y := by
    intro X hJX
    let Y : AntimatroidLattice 𝒜 :=
      ⟨feasibleCore 𝒜 (X.val.erase r), feasibleCore_mem (X.val.erase r)⟩
    have hr_not_Y : r ∉ Y.val := by
      intro hrY
      have hr_er : r ∈ X.val.erase r := feasibleCore_subset 𝒜 (X.val.erase r) hrY
      exact Finset.notMem_erase r X.val hr_er
    have hX_le_JY : X ≤ J ⊔ Y := by
      rw [← sup_supIrred_le_eq X]
      apply Finset.sup_le
      intro Q hQ
      rcases Finset.mem_filter.mp hQ with ⟨hQ_mem, hQX⟩
      have hQ_irr : SupIrred Q := mem_supIrredFinset.mp hQ_mem
      by_cases hJQ : J ≤ Q
      · rw [hJ_max Q hQ_irr hJQ]
        exact le_sup_left
      · have hr_not_Q : r ∉ Q.val := by
          intro hrQ
          apply hJQ
          change J.val ⊆ Q.val
          rw [hJr, Finset.singleton_subset_iff]
          exact hrQ
        have hQ_sub_er : Q.val ⊆ X.val.erase r := by
          intro u huQ
          have hu_ne_r : u ≠ r := fun heq => hr_not_Q (heq ▸ huQ)
          exact Finset.mem_erase.mpr ⟨hu_ne_r, hQX huQ⟩
        have hQ_le_Y : Q ≤ Y := subset_feasibleCore_of_mem Q.property hQ_sub_er
        exact le_trans hQ_le_Y le_sup_right
    have hJY_eq_X : J ⊔ Y = X :=
      le_antisymm
        (sup_le hJX (Finset.Subset.trans (feasibleCore_subset 𝒜 (X.val.erase r))
          (Finset.erase_subset r X.val)))
        hX_le_JY
    refine ⟨Y, ?_, ?_⟩
    · apply (antimatroid_covBy_iff Y X).mpr
      refine ⟨r, hr_not_Y, ?_⟩
      have hval := (congrArg AntimatroidLattice.val hJY_eq_X).symm
      rw [antimatroid_sup_val, hJr, Finset.singleton_union] at hval
      exact hval
    · intro hJY
      have : r ∈ Y.val := hJY (by rw [hJr]; simp)
      exact hr_not_Y this
  have hle_bd : (upperFilter J).card ≤ (boundaryCovers J).card :=
    card_upperFilter_le_boundaryCovers_of_forall_exists_covBy hdl
  have hbd_le : (boundaryCovers J).card ≤ (upperFilter J).card := by
    rw [card_boundaryCovers_antimatroid_eq_sum J]
    have hconst : (upperFilter J).card = ∑ _X ∈ upperFilter J, (1 : ℕ) := by simp
    rw [hconst]
    apply Finset.sum_le_sum
    intro X _
    calc
      (removableElems 𝒜 X.val ∩ J.val).card ≤ J.val.card :=
        Finset.card_le_card Finset.inter_subset_right
      _ = 1 := hcard1
  have hbd_eq : (boundaryCovers J).card = (upperFilter J).card := le_antisymm hbd_le hle_bd
  have hid := card_boundaryCovers_add_mul_upperFilter_eq_sum_erase J
  rw [hcard1, one_mul, hbd_eq, hJr] at hid
  have hsum_univ :
      ∑ e ∈ ({r} : Finset α), (𝒜.filter (fun Z => ({r} : Finset α).erase e ⊆ Z)).card =
        𝒜.card := by
    simp
  rw [hsum_univ] at hid
  exact ⟨hdl, hbd_eq, by omega⟩

/-- **Rank-2 Canonical Core Decomposition for Maximal Join-Irreducibles**:
If `J = {a, r}` (`a ≠ r`) is maximal among join-irreducibles of `𝒜`, every feasible superset
`X ≥ J` factors as `X = J ∪ feasibleCore 𝒜 (X \ {r}) ∪ feasibleCore 𝒜 (X \ {a})`. -/
theorem eq_union_feasibleCore_erase_of_rank_two_maximal [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) {a r : α} (hJr : J.val = {a, r})
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    {X : AntimatroidLattice 𝒜} (hJX : J ≤ X) :
    X.val =
      J.val ∪ feasibleCore 𝒜 (X.val.erase r) ∪ feasibleCore 𝒜 (X.val.erase a) := by
  let Cr : AntimatroidLattice 𝒜 :=
    ⟨feasibleCore 𝒜 (X.val.erase r), feasibleCore_mem (X.val.erase r)⟩
  let Ca : AntimatroidLattice 𝒜 :=
    ⟨feasibleCore 𝒜 (X.val.erase a), feasibleCore_mem (X.val.erase a)⟩
  have hRHS_le_X : J ⊔ Cr ⊔ Ca ≤ X := by
    apply sup_le
    · apply sup_le hJX
      exact Finset.Subset.trans (feasibleCore_subset 𝒜 (X.val.erase r))
        (Finset.erase_subset r X.val)
    · exact Finset.Subset.trans (feasibleCore_subset 𝒜 (X.val.erase a))
        (Finset.erase_subset a X.val)
  have hX_le_RHS : X ≤ J ⊔ Cr ⊔ Ca := by
    rw [← sup_supIrred_le_eq X]
    apply Finset.sup_le
    intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨hQ_mem, hQX⟩
    have hQ_irr : SupIrred Q := mem_supIrredFinset.mp hQ_mem
    by_cases hJQ : J ≤ Q
    · rw [hJ_max Q hQ_irr hJQ]
      exact le_trans le_sup_left le_sup_left
    · have hnot_both : ¬ (a ∈ Q.val ∧ r ∈ Q.val) := by
        rintro ⟨haQ, hrQ⟩
        apply hJQ
        change J.val ⊆ Q.val
        rw [hJr]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hur
        · exact haQ
        · rw [Finset.mem_singleton.mp hur]
          exact hrQ
      by_cases haQ : a ∈ Q.val
      · have hr_not_Q : r ∉ Q.val := fun hrQ => hnot_both ⟨haQ, hrQ⟩
        have hsub : Q.val ⊆ X.val.erase r := fun u huQ =>
          Finset.mem_erase.mpr ⟨fun heq => hr_not_Q (heq ▸ huQ), hQX huQ⟩
        have hQCr : Q ≤ Cr := subset_feasibleCore_of_mem Q.property hsub
        exact le_trans (le_trans hQCr le_sup_right) le_sup_left
      · have hsub : Q.val ⊆ X.val.erase a := fun u huQ =>
          Finset.mem_erase.mpr ⟨fun heq => haQ (heq ▸ huQ), hQX huQ⟩
        have hQCa : Q ≤ Ca := subset_feasibleCore_of_mem Q.property hsub
        exact le_trans hQCa le_sup_right
  have heq : X = J ⊔ Cr ⊔ Ca := le_antisymm hX_le_RHS hRHS_le_X
  exact congrArg AntimatroidLattice.val heq

/-- **Antimatroid Root-Capture Obstruction Theorem**:
Let `J` be maximal among join-irreducibles of `𝒜` with unique removable root `r`
(`removableElems 𝒜 J.val = {r}`). Whenever `X ≥ J` fails to have `r` removable
(`r ∉ removableElems 𝒜 X.val`), there exists a join-irreducible `Q ≤ X` with unique removable
root `v ≠ r` that captures `r` inside its predecessor (`r ∈ Q.val.erase v ⊆ Q.val`) while avoiding
at least one element of `J` (`¬ J ≤ Q`). -/
theorem root_capture_of_not_mem_removableElems [h𝒜 : IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) {r : α} (hremJ : removableElems 𝒜 J.val = {r})
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    {X : AntimatroidLattice 𝒜} (hJX : J ≤ X)
    (hr_not_rem : r ∉ removableElems 𝒜 X.val) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧ Q ≤ X ∧ ¬ J ≤ Q ∧ r ∈ Q.val ∧
        ∃ v : α, v ≠ r ∧ removableElems 𝒜 Q.val = {v} ∧ r ∈ Q.val.erase v := by
  have hr_mem_remJ : r ∈ removableElems 𝒜 J.val := by rw [hremJ]; simp
  rcases Finset.mem_filter.mp hr_mem_remJ with ⟨hrJ, hJer_mem⟩
  let C : Finset α := feasibleCore 𝒜 (X.val.erase r)
  have hC_mem : C ∈ 𝒜 := feasibleCore_mem (X.val.erase r)
  have hC_sub_er : C ⊆ X.val.erase r := feasibleCore_subset 𝒜 (X.val.erase r)
  have hr_not_C : r ∉ C := fun hrC => Finset.notMem_erase r X.val (hC_sub_er hrC)
  have hJer_sub_C : J.val.erase r ⊆ C :=
    subset_feasibleCore_of_mem hJer_mem (Finset.erase_subset_erase r hJX)
  have hCJ_eq : C ∪ J.val = insert r C := by
    ext u
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (huC | huJ)
      · exact Or.inr huC
      · by_cases hur : u = r
        · exact Or.inl hur
        · exact Or.inr (hJer_sub_C (Finset.mem_erase.mpr ⟨hur, huJ⟩))
    · rintro (rfl | huC)
      · exact Or.inr hrJ
      · exact Or.inl huC
  let Y : AntimatroidLattice 𝒜 := ⟨C ∪ J.val, h𝒜.union_mem hC_mem J.property⟩
  have hY_val : Y.val = insert r C := hCJ_eq
  have hnot_X_le_Y : ¬ X ≤ Y := by
    intro hXY
    change X.val ⊆ Y.val at hXY
    rw [hY_val] at hXY
    have hins_sub_X : insert r C ⊆ X.val :=
      Finset.insert_subset_iff.mpr
        ⟨hJX hrJ, Finset.Subset.trans hC_sub_er (Finset.erase_subset r X.val)⟩
    have hX_eq_ins : X.val = insert r C := Finset.Subset.antisymm hXY hins_sub_X
    have hXer_eq_C : X.val.erase r = C := by
      rw [hX_eq_ins, Finset.erase_insert hr_not_C]
    apply hr_not_rem
    rw [removableElems, Finset.mem_filter, hXer_eq_C]
    exact ⟨hJX hrJ, hC_mem⟩
  let cands : Finset (AntimatroidLattice 𝒜) :=
    (supIrredFinset (AntimatroidLattice 𝒜)).filter (fun Q => Q ≤ X ∧ ¬ Q ≤ Y)
  have hcands_ne : cands.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnot_X_le_Y
    rw [← sup_supIrred_le_eq X]
    apply Finset.sup_le
    intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨hQ1, hQ2⟩
    by_contra hQY
    have hQc : Q ∈ cands := Finset.mem_filter.mpr ⟨hQ1, hQ2, hQY⟩
    rw [hemp] at hQc
    simp at hQc
  rcases Finset.exists_min_image cands (fun Q => Q.val.card) hcands_ne with ⟨Q, hQc, hQmin⟩
  rcases Finset.mem_filter.mp hQc with ⟨hQ_mem, hQX, hnot_QY⟩
  have hQ_irr : SupIrred Q := mem_supIrredFinset.mp hQ_mem
  have hrQ : r ∈ Q.val := by
    by_contra hr_not_Q
    apply hnot_QY
    have hQ_sub_er : Q.val ⊆ X.val.erase r := fun u huQ =>
      Finset.mem_erase.mpr ⟨fun heq => hr_not_Q (heq ▸ huQ), hQX huQ⟩
    have hQ_sub_C : Q.val ⊆ C := subset_feasibleCore_of_mem Q.property hQ_sub_er
    change Q.val ⊆ Y.val
    rw [hY_val]
    exact Finset.Subset.trans hQ_sub_C (Finset.subset_insert r C)
  have hnot_JQ : ¬ J ≤ Q := by
    intro hJQ
    rw [hJ_max Q hQ_irr hJQ] at hnot_QY
    exact hnot_QY Finset.subset_union_right
  rcases Finset.card_eq_one.mp ((antimatroid_supIrred_iff Q).mp hQ_irr) with ⟨v, hremQ⟩
  have hv_in_rem : v ∈ removableElems 𝒜 Q.val := by rw [hremQ]; simp
  rcases Finset.mem_filter.mp hv_in_rem with ⟨hvQ, hQer_mem⟩
  let Qpred : AntimatroidLattice 𝒜 := ⟨Q.val.erase v, hQer_mem⟩
  have hQpred_le_Y : Qpred ≤ Y := by
    rw [← sup_supIrred_le_eq Qpred]
    apply Finset.sup_le
    intro W hW
    rcases Finset.mem_filter.mp hW with ⟨hW1, hWQpred⟩
    by_contra hWY
    have hWX : W ≤ X := le_trans hWQpred (le_trans (Finset.erase_subset v Q.val) hQX)
    have hWc : W ∈ cands := Finset.mem_filter.mpr ⟨hW1, hWX, hWY⟩
    have hcard_lt : W.val.card < Q.val.card :=
      lt_of_le_of_lt (Finset.card_le_card hWQpred) (Finset.card_erase_lt_of_mem hvQ)
    exact not_lt_of_ge (hQmin W hWc) hcard_lt
  have hv_ne_r : v ≠ r := by
    rintro rfl
    apply hnot_QY
    change Q.val ⊆ Y.val
    rw [hY_val, ← Finset.insert_erase hvQ]
    have hsub : Q.val.erase v ⊆ insert v C := by
      rw [← hY_val]
      exact hQpred_le_Y
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self v C, hsub⟩
  exact ⟨Q, hQ_irr, hQX, hnot_JQ, hrQ,
    ⟨v, hv_ne_r, hremQ, Finset.mem_erase.mpr ⟨hv_ne_r.symm, hrQ⟩⟩⟩

/-- **Root-Isolation `D(L)` and Exact `1/2` Closure Theorem**:
Let `J` be maximal among join-irreducibles of `𝒜` with unique removable root `r`
(`removableElems 𝒜 J.val = {r}`). If no join-irreducible avoiding `J` contains `r`
(`∀ Q, SupIrred Q → r ∈ Q.val → J ≤ Q`), then `r` remains removable from every feasible superset
`X ≥ J`; hence `J ∈ D(L)`, `|↑J| ≤ |∂(↑J)|`, and `2 * |↑J| ≤ |𝒜|`. -/
theorem mem_dl_and_two_mul_card_upperFilter_le_of_root_isolated [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) {r : α} (hremJ : removableElems 𝒜 J.val = {r})
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    (hiso : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → r ∈ Q.val → J ≤ Q) :
    (∀ X : AntimatroidLattice 𝒜, J ≤ X → ∃ Y : AntimatroidLattice 𝒜, Y ⋖ X ∧ ¬ J ≤ Y) ∧
      (upperFilter J).card ≤ (boundaryCovers J).card ∧
      2 * (upperFilter J).card ≤ 𝒜.card := by
  have hr_in_remJ : r ∈ removableElems 𝒜 J.val := by rw [hremJ]; simp
  have hrJ : r ∈ J.val := (Finset.mem_filter.mp hr_in_remJ).1
  have hdl : ∀ X : AntimatroidLattice 𝒜, J ≤ X →
      ∃ Y : AntimatroidLattice 𝒜, Y ⋖ X ∧ ¬ J ≤ Y := by
    intro X hJX
    have hr_remX : r ∈ removableElems 𝒜 X.val := by
      by_contra hr_not
      rcases root_capture_of_not_mem_removableElems J hremJ hJ_max hJX hr_not with
        ⟨Q, hQ_irr, _, hnot_JQ, hrQ, _⟩
      exact hnot_JQ (hiso Q hQ_irr hrQ)
    rcases Finset.mem_filter.mp hr_remX with ⟨hrX, hXer_mem⟩
    let Y : AntimatroidLattice 𝒜 := ⟨X.val.erase r, hXer_mem⟩
    refine ⟨Y, ?_, ?_⟩
    · apply (antimatroid_covBy_iff Y X).mpr
      exact ⟨r, Finset.notMem_erase r X.val, (Finset.insert_erase hrX).symm⟩
    · intro hJY
      exact Finset.notMem_erase r X.val (hJY hrJ)
  have hbd : (upperFilter J).card ≤ (boundaryCovers J).card :=
    card_upperFilter_le_boundaryCovers_of_forall_exists_covBy hdl
  have hle := two_mul_card_upperFilter_le_of_le_boundaryCovers hbd
  rw [card_antimatroidLattice] at hle
  exact ⟨hdl, hbd, hle⟩

/-- **General Canonical Core Decomposition for Arbitrary-Size Maximal Join-Irreducibles**:
For *every* maximal join-irreducible `J ∈ max(J(𝒜))` of arbitrary cardinality `|J| ≥ 1` and *every*
feasible superset `X ≥ J`, `X` decomposes as `J` together with the single-element deletion cores
`⋃_{e ∈ J} feasibleCore 𝒜 (X \ {e})` (generalizing `eq_union_feasibleCore_erase_of_rank_two_maximal`). -/
theorem eq_union_biUnion_feasibleCore_erase_of_maximal [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜)
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    {X : AntimatroidLattice 𝒜} (hJX : J ≤ X) :
    X.val = J.val ∪ J.val.biUnion (fun e => feasibleCore 𝒜 (X.val.erase e)) := by
  have hC_mem : J.val ∪ J.val.biUnion (fun e => feasibleCore 𝒜 (X.val.erase e)) ∈ 𝒜 := by
    apply IsAntimatroid.union_mem J.property
    have hbi := biUnion_mem_of_isAntimatroid
      (𝒜 := 𝒜)
      (J.val.image (fun e => feasibleCore 𝒜 (X.val.erase e)))
      (by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨e, _, rfl⟩
        exact feasibleCore_mem (X.val.erase e))
    have heq_bi :
        (J.val.image (fun e => feasibleCore 𝒜 (X.val.erase e))).biUnion id =
          J.val.biUnion (fun e => feasibleCore 𝒜 (X.val.erase e)) := by
      ext u
      simp
    rwa [heq_bi] at hbi
  let RHS : AntimatroidLattice 𝒜 :=
    ⟨J.val ∪ J.val.biUnion (fun e => feasibleCore 𝒜 (X.val.erase e)), hC_mem⟩
  have hRHS_le_X : RHS ≤ X := by
    change RHS.val ⊆ X.val
    apply Finset.union_subset hJX
    apply Finset.biUnion_subset.mpr
    intro e _
    exact Finset.Subset.trans (feasibleCore_subset 𝒜 (X.val.erase e)) (Finset.erase_subset e X.val)
  have hX_le_RHS : X ≤ RHS := by
    rw [← sup_supIrred_le_eq X]
    apply Finset.sup_le
    intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨hQ_mem, hQX⟩
    have hQ_irr : SupIrred Q := mem_supIrredFinset.mp hQ_mem
    by_cases hJQ : J ≤ Q
    · rw [hJ_max Q hQ_irr hJQ]
      exact Finset.subset_union_left
    · change ¬ J.val ⊆ Q.val at hJQ
      rcases Finset.not_subset.mp hJQ with ⟨e, heJ, he_not_Q⟩
      have hQ_sub_er : Q.val ⊆ X.val.erase e := fun u huQ =>
        Finset.mem_erase.mpr ⟨fun heq => he_not_Q (heq ▸ huQ), hQX huQ⟩
      have hQ_sub_core : Q.val ⊆ feasibleCore 𝒜 (X.val.erase e) :=
        subset_feasibleCore_of_mem Q.property hQ_sub_er
      change Q.val ⊆ RHS.val
      exact Finset.Subset.trans hQ_sub_core
        (Finset.Subset.trans (Finset.subset_biUnion_of_mem
          (fun e => feasibleCore 𝒜 (X.val.erase e)) heJ) Finset.subset_union_right)
  exact congrArg AntimatroidLattice.val (le_antisymm hX_le_RHS hRHS_le_X)

/-- **General Element-Capture Obstruction Theorem (`|J| ≥ 1`)**:
Let `J ∈ max(J(𝒜))`, `X ≥ J`, and `e ∈ J`. Whenever `J \ {e} ⊆ feasibleCore 𝒜 (X \ {e})` (which
holds automatically at the removable root `e = r` and whenever the remaining elements of `J` do not
require `e` inside `X`) yet `e ∉ removableElems 𝒜 X.val`, there exists a `J`-avoiding
join-irreducible `Q ≤ X` (`¬ J ≤ Q`) with unique removable root `v ≠ e` that captures `e` inside
its predecessor `e ∈ Q.val.erase v ⊆ Q.val`. -/
theorem element_capture_of_not_mem_removableElems [h𝒜 : IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜)
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    {X : AntimatroidLattice 𝒜} (hJX : J ≤ X)
    {e : α} (heJ : e ∈ J.val)
    (hJer_core : J.val.erase e ⊆ feasibleCore 𝒜 (X.val.erase e))
    (he_not_rem : e ∉ removableElems 𝒜 X.val) :
    ∃ Q : AntimatroidLattice 𝒜,
      SupIrred Q ∧ Q ≤ X ∧ ¬ J ≤ Q ∧ e ∈ Q.val ∧
        ∃ v : α, v ≠ e ∧ removableElems 𝒜 Q.val = {v} ∧ e ∈ Q.val.erase v := by
  let C : Finset α := feasibleCore 𝒜 (X.val.erase e)
  have hC_mem : C ∈ 𝒜 := feasibleCore_mem (X.val.erase e)
  have hC_sub_er : C ⊆ X.val.erase e := feasibleCore_subset 𝒜 (X.val.erase e)
  have he_not_C : e ∉ C := fun heC => Finset.notMem_erase e X.val (hC_sub_er heC)
  have hCJ_eq : C ∪ J.val = insert e C := by
    ext u
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (huC | huJ)
      · exact Or.inr huC
      · by_cases hue : u = e
        · exact Or.inl hue
        · exact Or.inr (hJer_core (Finset.mem_erase.mpr ⟨hue, huJ⟩))
    · rintro (rfl | huC)
      · exact Or.inr heJ
      · exact Or.inl huC
  let Y : AntimatroidLattice 𝒜 := ⟨C ∪ J.val, h𝒜.union_mem hC_mem J.property⟩
  have hY_val : Y.val = insert e C := hCJ_eq
  have hnot_X_le_Y : ¬ X ≤ Y := by
    intro hXY
    change X.val ⊆ Y.val at hXY
    rw [hY_val] at hXY
    have hins_sub_X : insert e C ⊆ X.val :=
      Finset.insert_subset_iff.mpr
        ⟨hJX heJ, Finset.Subset.trans hC_sub_er (Finset.erase_subset e X.val)⟩
    have hX_eq_ins : X.val = insert e C := Finset.Subset.antisymm hXY hins_sub_X
    have hXer_eq_C : X.val.erase e = C := by
      rw [hX_eq_ins, Finset.erase_insert he_not_C]
    apply he_not_rem
    rw [removableElems, Finset.mem_filter, hXer_eq_C]
    exact ⟨hJX heJ, hC_mem⟩
  let cands : Finset (AntimatroidLattice 𝒜) :=
    (supIrredFinset (AntimatroidLattice 𝒜)).filter (fun Q => Q ≤ X ∧ ¬ Q ≤ Y)
  have hcands_ne : cands.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnot_X_le_Y
    rw [← sup_supIrred_le_eq X]
    apply Finset.sup_le
    intro Q hQ
    rcases Finset.mem_filter.mp hQ with ⟨hQ1, hQ2⟩
    by_contra hQY
    have hQc : Q ∈ cands := Finset.mem_filter.mpr ⟨hQ1, hQ2, hQY⟩
    rw [hemp] at hQc
    simp at hQc
  rcases Finset.exists_min_image cands (fun Q => Q.val.card) hcands_ne with ⟨Q, hQc, hQmin⟩
  rcases Finset.mem_filter.mp hQc with ⟨hQ_mem, hQX, hnot_QY⟩
  have hQ_irr : SupIrred Q := mem_supIrredFinset.mp hQ_mem
  have heQ : e ∈ Q.val := by
    by_contra he_not_Q
    apply hnot_QY
    have hQ_sub_er : Q.val ⊆ X.val.erase e := fun u huQ =>
      Finset.mem_erase.mpr ⟨fun heq => he_not_Q (heq ▸ huQ), hQX huQ⟩
    have hQ_sub_C : Q.val ⊆ C := subset_feasibleCore_of_mem Q.property hQ_sub_er
    change Q.val ⊆ Y.val
    rw [hY_val]
    exact Finset.Subset.trans hQ_sub_C (Finset.subset_insert e C)
  have hnot_JQ : ¬ J ≤ Q := by
    intro hJQ
    rw [hJ_max Q hQ_irr hJQ] at hnot_QY
    exact hnot_QY Finset.subset_union_right
  rcases Finset.card_eq_one.mp ((antimatroid_supIrred_iff Q).mp hQ_irr) with ⟨v, hremQ⟩
  have hv_in_rem : v ∈ removableElems 𝒜 Q.val := by rw [hremQ]; simp
  rcases Finset.mem_filter.mp hv_in_rem with ⟨hvQ, hQer_mem⟩
  let Qpred : AntimatroidLattice 𝒜 := ⟨Q.val.erase v, hQer_mem⟩
  have hQpred_le_Y : Qpred ≤ Y := by
    rw [← sup_supIrred_le_eq Qpred]
    apply Finset.sup_le
    intro W hW
    rcases Finset.mem_filter.mp hW with ⟨hW1, hWQpred⟩
    by_contra hWY
    have hWX : W ≤ X := le_trans hWQpred (le_trans (Finset.erase_subset v Q.val) hQX)
    have hWc : W ∈ cands := Finset.mem_filter.mpr ⟨hW1, hWX, hWY⟩
    have hcard_lt : W.val.card < Q.val.card :=
      lt_of_le_of_lt (Finset.card_le_card hWQpred) (Finset.card_erase_lt_of_mem hvQ)
    exact not_lt_of_ge (hQmin W hWc) hcard_lt
  have hv_ne_e : v ≠ e := by
    rintro rfl
    apply hnot_QY
    change Q.val ⊆ Y.val
    rw [hY_val, ← Finset.insert_erase hvQ]
    have hsub : Q.val.erase v ⊆ insert v C := by
      rw [← hY_val]
      exact hQpred_le_Y
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self v C, hsub⟩
  exact ⟨Q, hQ_irr, hQX, hnot_JQ, heQ,
    ⟨v, hv_ne_e, hremQ, Finset.mem_erase.mpr ⟨hv_ne_e.symm, heQ⟩⟩⟩

/-- **Pairwise Filter-Difference Deletion Bound**:
For any feasible sets `J, Q ∈ 𝒜` and `e ∈ J` with `J \ {e} ⊆ Q`, partitioning `↑Q` according to
whether `e ∈ Z` or `e ∉ Z` yields
`|↑Q| ≤ |{Y ∈ 𝒜 : J \ {e} ⊆ Y ∧ e ∉ Y}| + |↑(J ⊔ Q)|`. -/
theorem card_upperFilter_le_card_erase_avoid_add_sup [IsAntimatroid 𝒜]
    (J Q : AntimatroidLattice 𝒜) {e : α} (heJ : e ∈ J.val)
    (hJer_Q : J.val.erase e ⊆ Q.val) :
    (upperFilter Q).card ≤
      (𝒜.filter (fun Y => J.val.erase e ⊆ Y ∧ e ∉ Y)).card +
        (upperFilter (J ⊔ Q)).card := by
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := upperFilter Q) (p := fun Z : AntimatroidLattice 𝒜 => e ∉ Z.val)
  rw [← hsplit]
  apply Nat.add_le_add
  · let f : AntimatroidLattice 𝒜 → Finset α := fun Z => Z.val
    have hf_inj : Set.InjOn f (((upperFilter Q).filter (fun Z => e ∉ Z.val)) : Set _) :=
      fun A _ B _ heq => AntimatroidLattice.ext heq
    have hf_maps :
        Set.MapsTo f (((upperFilter Q).filter (fun Z => e ∉ Z.val)) : Set _)
          ((𝒜.filter (fun Y => J.val.erase e ⊆ Y ∧ e ∉ Y)) : Set _) := by
      intro Z hZ
      simp only [Finset.mem_coe, Finset.mem_filter, mem_upperFilter, antimatroid_le_iff] at hZ ⊢
      exact ⟨Z.property, ⟨Finset.Subset.trans hJer_Q hZ.1, hZ.2⟩⟩
    exact Finset.card_le_card_of_injOn f hf_maps hf_inj
  · apply Finset.card_le_card
    intro Z hZ
    simp only [Finset.mem_filter, mem_upperFilter, antimatroid_le_iff,
      antimatroid_sup_val, Classical.not_not] at hZ ⊢
    apply Finset.union_subset _ hZ.1
    rw [← Finset.insert_erase heJ]
    exact Finset.insert_subset_iff.mpr ⟨hZ.2, Finset.Subset.trans hJer_Q hZ.1⟩

/-- **Non-Tautological Rank-2 Joint-Filter Overlap `1/2` Theorem**:
Let `J = {a, r}` (`a ≠ r`) be a rank-2 minimum-filter join-irreducible (`∀ Q ∈ J(𝒜), |↑J| ≤ |↑Q|`),
and let `Qa, Qr ∈ J(𝒜)` satisfy `a ∈ Qa.val` and `r ∈ Qr.val` (such as non-subset `a`/`r`-capture
witnesses `¬ Qa ≤ J`, `¬ Qr ≤ J` from `element_capture_of_not_mem_removableElems`). Whenever
`|↑(J ⊔ Qa)| + |↑(J ⊔ Qr)| ≤ |↑J|` (equivalently `|↑(J ⊔ Qa ⊔ Qr)| ≤ |{X ∈ ↑J : ¬ Qa ≤ X ∧ ¬ Qr ≤ X}|`,
which holds automatically when `J ⊔ Qa ⊔ Qr = ⊤` and `¬ Qa ≤ J`, `¬ Qr ≤ J`), one has
`|↑J| ≤ |∂(↑J)|` and `2 * |↑J| ≤ |𝒜|`. -/
theorem two_mul_card_upperFilter_of_rank_two_min_upperFilter_of_sup_sum_le [IsAntimatroid 𝒜]
    (J Qa Qr : AntimatroidLattice 𝒜) {a r : α} (har : a ≠ r) (hJr : J.val = {a, r})
    (hmin : ∀ Q ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter Q).card)
    (hQa_irr : SupIrred Qa) (hQr_irr : SupIrred Qr)
    (haQa : a ∈ Qa.val) (hrQr : r ∈ Qr.val)
    (hsup : (upperFilter (J ⊔ Qa)).card + (upperFilter (J ⊔ Qr)).card ≤ (upperFilter J).card) :
    (upperFilter J).card ≤ (boundaryCovers J).card ∧
      2 * (upperFilter J).card ≤ 𝒜.card := by
  have hrJ : r ∈ J.val := by rw [hJr]; simp
  have haJ : a ∈ J.val := by rw [hJr]; simp
  have hJer_r : J.val.erase r = {a} := by
    ext u
    rw [hJr]
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact (hne rfl).elim
    · rintro rfl
      exact ⟨har, Or.inl rfl⟩
  have hJer_a : J.val.erase a = {r} := by
    rw [hJr]
    exact Finset.erase_insert (by simp [har])
  have hba := card_upperFilter_le_card_erase_avoid_add_sup J Qa hrJ
    (by rw [hJer_r, Finset.singleton_subset_iff]; exact haQa)
  have hbr := card_upperFilter_le_card_erase_avoid_add_sup J Qr haJ
    (by rw [hJer_a, Finset.singleton_subset_iff]; exact hrQr)
  have hmin_a : (upperFilter J).card ≤ (upperFilter Qa).card :=
    hmin Qa (mem_supIrredFinset.mpr hQa_irr)
  have hmin_r : (upperFilter J).card ≤ (upperFilter Qr).card :=
    hmin Qr (mem_supIrredFinset.mpr hQr_irr)
  have hbd_eq := card_boundaryCovers_antimatroid_eq_sum_erase J
  rw [hJr, Finset.sum_pair har] at hbd_eq
  rw [← hJr] at hbd_eq
  have hbd : (upperFilter J).card ≤ (boundaryCovers J).card := by omega
  have hhalf := two_mul_card_upperFilter_le_of_le_boundaryCovers hbd
  rw [card_antimatroidLattice] at hhalf
  exact ⟨hbd, hhalf⟩

/-- By accessibility of `𝒜`, every feasible set `A ∈ 𝒜` of cardinality `n` admits feasible subsets
of every intermediate cardinality `k ≤ n`. -/
lemma exists_accessible_subset_card [h𝒜 : IsAntimatroid 𝒜] :
    ∀ (n : ℕ) (A : Finset α), A ∈ 𝒜 → A.card = n →
      ∀ k ≤ n, ∃ C ∈ 𝒜, C ⊆ A ∧ C.card = k := by
  intro n
  induction n with
  | zero =>
    intro A _ _ k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨∅, h𝒜.empty_mem, Finset.empty_subset A, Finset.card_empty⟩
  | succ n ih =>
    intro A hA hcard k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      rcases h𝒜.accessible hA hne with ⟨e, heA, her_mem⟩
      have her_card : (A.erase e).card = n := by
        have := Finset.card_erase_of_mem heA
        omega
      rcases ih (A.erase e) her_mem her_card k hle with ⟨C, hC_mem, hC_sub, hC_card⟩
      exact ⟨C, hC_mem, Finset.Subset.trans hC_sub (Finset.erase_subset e A), hC_card⟩
    · exact ⟨A, hA, Finset.Subset.refl A, hcard⟩

/-- **Antimatroid Non-Boundary Complement Chain Bound**:
For every feasible set `J` in an antimatroid `𝒜`, `nonBoundaryCompl J` contains at least `|J| - 1`
distinct accessible feasible subsets `C ⊆ J` of cardinalities `0, 1, ..., |J| - 2` (none of which
can cover `C ⊔ J = J`). -/
theorem card_nonBoundaryCompl_antimatroid_ge_sub_one [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) :
    J.val.card - 1 ≤ (nonBoundaryCompl J).card := by
  classical
  have hchain : ∀ k ∈ Finset.range (J.val.card - 1),
      ∃ C ∈ 𝒜, C ⊆ J.val ∧ C.card = k := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact exists_accessible_subset_card J.val.card J.val J.property rfl k (by omega)
  let f : ℕ → AntimatroidLattice 𝒜 := fun k =>
    if hk : k ∈ Finset.range (J.val.card - 1) then
      ⟨Classical.choose (hchain k hk), (Classical.choose_spec (hchain k hk)).1⟩
    else J
  have hf_spec : ∀ k (hk : k ∈ Finset.range (J.val.card - 1)),
      (f k).val ⊆ J.val ∧ (f k).val.card = k := by
    intro k hk
    simp only [f, hk, ↓reduceDIte]
    exact (Classical.choose_spec (hchain k hk)).2
  have hf_maps :
      Set.MapsTo f (Finset.range (J.val.card - 1) : Set ℕ) (nonBoundaryCompl J : Set _) := by
    intro k hk
    rw [Finset.mem_coe] at hk ⊢
    rcases hf_spec k hk with ⟨hsub, hcard⟩
    have hlt_range : k < J.val.card - 1 := Finset.mem_range.mp hk
    rw [mem_nonBoundaryCompl]
    refine ⟨?_, ?_⟩
    · intro hJle
      have : J.val.card ≤ (f k).val.card := Finset.card_le_card hJle
      omega
    · have hsup : f k ⊔ J = J := sup_eq_right.mpr hsub
      rw [hsup]
      intro hcov
      rcases (antimatroid_covBy_iff (f k) J).mp hcov with ⟨e, he_not, hJeq⟩
      have : J.val.card = (f k).val.card + 1 := by
        rw [hJeq, Finset.card_insert_of_notMem he_not]
      omega
  have hf_inj : Set.InjOn f (Finset.range (J.val.card - 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe] at hk₁ hk₂
    have h1 := (hf_spec k₁ hk₁).2
    have h2 := (hf_spec k₂ hk₂).2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
  rwa [Finset.card_range] at hle

/-- **Unconditional Multi-Deficit Exact `1/2` Theorem for Antimatroid Maximal Join-Irreducibles
(`|deficit(J)| ≤ max(2, |J|)`)**:
Combining `mem_dl_and_two_mul_card_upperFilter_eq_of_maximal_singleton` (for `|J| = 1`, where
`|deficit(J)| = 0` and `2 * |↑J| = |𝒜|`), `exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter`
(`+1` surplus excess whenever `|deficit(J)| ≥ 1`), and `card_nonBoundaryCompl_antimatroid_ge_sub_one`
(`+|J| - 1` unused complement slack), *every* maximal join-irreducible `J ∈ max(J(𝒜))` with
`|deficitUpperFilter J| ≤ max 2 |J|` unconditionally satisfies `2 * |↑J| ≤ |𝒜|`—even when deficits
share surpluses and `|∂(↑J)| < |↑J|` (simultaneously certifying `TwinLock-15` at `|deficit| = 2 = |J|`
and `TwinZ3-1513` at `|deficit(J*)| = 3 ≤ 4 = |J*|`). -/
theorem two_mul_card_upperFilter_antimatroid_le_of_maximal_of_card_deficit_le_max
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜) (hJ_irr : SupIrred J)
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    (hdef : (deficitUpperFilter J).card ≤ max 2 J.val.card) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  rcases Nat.lt_trichotomy J.val.card 1 with h0 | h1 | hgt1
  · have hemp : J.val = ∅ := Finset.card_eq_zero.mp (by omega)
    have hJbot : J = ⊥ := AntimatroidLattice.ext hemp
    exact (hJ_irr.1 (hJbot ▸ isMin_bot)).elim
  · exact le_of_eq (mem_dl_and_two_mul_card_upperFilter_eq_of_maximal_singleton J h1 hJ_max).2.2
  · have hmax_eq : max 2 J.val.card = J.val.card := Nat.max_eq_right (by omega)
    rw [hmax_eq] at hdef
    have hslack : J.val.card - 1 ≤ (nonBoundaryCompl J).card :=
      card_nonBoundaryCompl_antimatroid_ge_sub_one J
    have hle_card : 2 * (upperFilter J).card ≤ Fintype.card (AntimatroidLattice 𝒜) := by
      rw [two_mul_card_upperFilter_le_iff_deficit_le_surplusExcess_add_nonBoundaryCompl]
      by_cases hne : (deficitUpperFilter J).Nonempty
      · rcases hne with ⟨X, hX⟩
        rcases exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter
            (isUpperSemimodular_antimatroidLattice (𝒜 := 𝒜)) hJ_irr hJ_max hX with
          ⟨S, hS, _⟩
        have hdeg : 2 ≤ (boundaryLowerCovers J S).card := (Finset.mem_filter.mp hS).2
        have hS_le :
            (boundaryLowerCovers J S).card - 1 ≤
              ∑ s' ∈ surplusUpperFilter J, ((boundaryLowerCovers J s').card - 1) :=
          Finset.single_le_sum (f := fun s' => (boundaryLowerCovers J s').card - 1)
            (fun _ _ => Nat.zero_le _) hS
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        simp
    rwa [card_antimatroidLattice] at hle_card

/-- **Minimum-Filter Multi-Deficit Exact `1/2` Corollary for Antimatroids
(`|deficit(J*)| ≤ max(2, |J*|)`)**:
Every minimum-filter join-irreducible `J* ∈ argmin_{Q ∈ J(𝒜)} |↑Q|` with
`|deficitUpperFilter J*| ≤ max 2 |J*|` unconditionally satisfies `2 * |↑J*| ≤ |𝒜|`. -/
theorem two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_of_card_deficit_le_max
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜) (hJ_irr : SupIrred J)
    (hmin : ∀ Q ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter Q).card)
    (hdef : (deficitUpperFilter J).card ≤ max 2 J.val.card) :
    2 * (upperFilter J).card ≤ 𝒜.card :=
  two_mul_card_upperFilter_antimatroid_le_of_maximal_of_card_deficit_le_max J hJ_irr
    (maximal_supIrred_of_min_upperFilter hmin) hdef

/-- **Exact Characterization of Non-Boundary Complement Sets in an Antimatroid**:
In any antimatroid `𝒜`, a feasible set `Y` lies outside `↑J` and outside the bottom-endpoint image
of `∂(↑J)` (`Y ∈ nonBoundaryCompl J`) if and only if `Y` misses at least two elements of `J`
(`2 ≤ |J \ Y|`). -/
theorem mem_nonBoundaryCompl_antimatroid_iff [IsAntimatroid 𝒜]
    (J Y : AntimatroidLattice 𝒜) :
    Y ∈ nonBoundaryCompl J ↔ 2 ≤ (J.val \ Y.val).card := by
  rw [mem_nonBoundaryCompl, antimatroid_le_iff]
  constructor
  · rintro ⟨hnot_sub, hnot_cov⟩
    rcases Finset.not_subset.mp hnot_sub with ⟨e, heJ, he_not_Y⟩
    by_contra hlt2
    have hle1 : (J.val \ Y.val).card ≤ 1 := by omega
    have hmem_sdiff : e ∈ J.val \ Y.val := Finset.mem_sdiff.mpr ⟨heJ, he_not_Y⟩
    have hpos : 0 < (J.val \ Y.val).card := Finset.card_pos.mpr ⟨e, hmem_sdiff⟩
    have hcard1 : (J.val \ Y.val).card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha_eq⟩
    have hea : e = a := Finset.mem_singleton.mp (ha_eq ▸ hmem_sdiff)
    subst hea
    apply hnot_cov
    apply (antimatroid_covBy_iff Y (Y ⊔ J)).mpr
    refine ⟨e, he_not_Y, ?_⟩
    rw [antimatroid_sup_val]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (huY | huJ)
      · exact Or.inr huY
      · by_cases huY' : u ∈ Y.val
        · exact Or.inr huY'
        · have hus : u ∈ J.val \ Y.val := Finset.mem_sdiff.mpr ⟨huJ, huY'⟩
          rw [ha_eq, Finset.mem_singleton] at hus
          exact Or.inl hus
    · rintro (rfl | huY)
      · exact Or.inr heJ
      · exact Or.inl huY
  · intro hge2
    refine ⟨?_, ?_⟩
    · intro hsub
      have hemp : J.val \ Y.val = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
      rw [hemp, Finset.card_empty] at hge2
      omega
    · intro hcov
      rcases (antimatroid_covBy_iff Y (Y ⊔ J)).mp hcov with ⟨e, _, hsup_eq⟩
      rw [antimatroid_sup_val] at hsup_eq
      have hsub_sing : J.val \ Y.val ⊆ {e} := by
        intro u hu
        rcases Finset.mem_sdiff.mp hu with ⟨huJ, hu_not_Y⟩
        have hu_union : u ∈ Y.val ∪ J.val := Finset.mem_union_right Y.val huJ
        rw [hsup_eq, Finset.mem_insert] at hu_union
        rcases hu_union with rfl | huY
        · exact Finset.mem_singleton_self u
        · exact (hu_not_Y huY).elim
      have hle1 : (J.val \ Y.val).card ≤ ({e} : Finset α).card := Finset.card_le_card hsub_sing
      rw [Finset.card_singleton] at hle1
      omega

/-- **Double-Avoidance Lower Bound on `nonBoundaryCompl`**:
For any two distinct elements `e₁ ≠ e₂` of `J`, every feasible set `Y ∈ 𝒜` avoiding both `e₁` and
`e₂` misses at least `{e₁, e₂} ⊆ J \ Y` and therefore belongs to `nonBoundaryCompl J`. -/
theorem card_avoid_two_le_nonBoundaryCompl [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) {e₁ e₂ : α}
    (he₁ : e₁ ∈ J.val) (he₂ : e₂ ∈ J.val) (hne : e₁ ≠ e₂) :
    (𝒜.filter (fun Y => e₁ ∉ Y ∧ e₂ ∉ Y)).card ≤ (nonBoundaryCompl J).card := by
  let g : Finset α → AntimatroidLattice 𝒜 := fun Y =>
    if hY : Y ∈ 𝒜 then ⟨Y, hY⟩ else J
  have hg_maps :
      Set.MapsTo g ((𝒜.filter (fun Y => e₁ ∉ Y ∧ e₂ ∉ Y)) : Set (Finset α))
        (nonBoundaryCompl J : Set _) := by
    intro Y hY
    rw [Finset.mem_coe, Finset.mem_filter] at hY
    rcases hY with ⟨hY_mem, he₁Y, he₂Y⟩
    rw [Finset.mem_coe]
    simp only [g, hY_mem, ↓reduceDIte]
    rw [mem_nonBoundaryCompl_antimatroid_iff]
    have hpair_sub : ({e₁, e₂} : Finset α) ⊆ J.val \ Y := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu₂
      · exact Finset.mem_sdiff.mpr ⟨he₁, he₁Y⟩
      · rw [Finset.mem_singleton.mp hu₂]
        exact Finset.mem_sdiff.mpr ⟨he₂, he₂Y⟩
    have hcard_pair : ({e₁, e₂} : Finset α).card = 2 := Finset.card_pair hne
    calc
      2 = ({e₁, e₂} : Finset α).card := hcard_pair.symm
      _ ≤ (J.val \ Y).card := Finset.card_le_card hpair_sub
  have hg_inj : Set.InjOn g ((𝒜.filter (fun Y => e₁ ∉ Y ∧ e₂ ∉ Y)) : Set (Finset α)) := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hY₁ hY₂
    have hval := congrArg AntimatroidLattice.val heq
    simpa only [g, hY₁.1, hY₂.1, ↓reduceDIte] using hval
  exact Finset.card_le_card_of_injOn g hg_maps hg_inj

/-- **Unconditional Double-Avoidance Multi-Deficit Exact `1/2` Theorem**:
In any finite antimatroid `𝒜`, let `J ∈ max(J(𝒜))` contain distinct elements `e₁ ≠ e₂`. Whenever
`|deficitUpperFilter J| ≤ 1 + |{Y ∈ 𝒜 : e₁ ∉ Y ∧ e₂ ∉ Y}|`, combining `+1` surplus excess from
`exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter` with `card_avoid_two_le_nonBoundaryCompl`
yields `2 * |↑J| ≤ |𝒜|` unconditionally—certifying multi-deficit minimum-filter examples such as
`LockerBlowup-2897` (`|deficit(J*)| = 7 > |J*| = 5`, where local `directDeficits` capacity fails
at `7 > 1`, yet `7 ≤ 1 + 164` holds for `e₁ = a₁, e₂ = a₅`). -/
theorem two_mul_card_upperFilter_antimatroid_le_of_maximal_of_card_deficit_le_one_add_avoid_two
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜) (hJ_irr : SupIrred J)
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    {e₁ e₂ : α} (he₁ : e₁ ∈ J.val) (he₂ : e₂ ∈ J.val) (hne : e₁ ≠ e₂)
    (hdef : (deficitUpperFilter J).card ≤
      1 + (𝒜.filter (fun Y => e₁ ∉ Y ∧ e₂ ∉ Y)).card) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  have havoid := card_avoid_two_le_nonBoundaryCompl J he₁ he₂ hne
  have hle_card : 2 * (upperFilter J).card ≤ Fintype.card (AntimatroidLattice 𝒜) := by
    rw [two_mul_card_upperFilter_le_iff_deficit_le_surplusExcess_add_nonBoundaryCompl]
    by_cases hne_def : (deficitUpperFilter J).Nonempty
    · rcases hne_def with ⟨X, hX⟩
      rcases exists_mem_surplusUpperFilter_lt_of_mem_deficitUpperFilter
          (isUpperSemimodular_antimatroidLattice (𝒜 := 𝒜)) hJ_irr hJ_max hX with
        ⟨S, hS, _⟩
      have hdeg : 2 ≤ (boundaryLowerCovers J S).card := (Finset.mem_filter.mp hS).2
      have hS_le :
          (boundaryLowerCovers J S).card - 1 ≤
            ∑ s' ∈ surplusUpperFilter J, ((boundaryLowerCovers J s').card - 1) :=
        Finset.single_le_sum (f := fun s' => (boundaryLowerCovers J s').card - 1)
          (fun _ _ => Nat.zero_le _) hS
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_def
      rw [hne_def]
      simp
  rwa [card_antimatroidLattice] at hle_card

/-- **Minimum-Filter Double-Avoidance Multi-Deficit Exact `1/2` Corollary**:
Applies `two_mul_card_upperFilter_antimatroid_le_of_maximal_of_card_deficit_le_one_add_avoid_two`
to any minimum-filter join-irreducible `J* ∈ argmin_{Q ∈ J(𝒜)} |↑Q|`. -/
theorem two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_of_card_deficit_le_one_add_avoid_two
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜) (hJ_irr : SupIrred J)
    (hmin : ∀ Q ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter Q).card)
    {e₁ e₂ : α} (he₁ : e₁ ∈ J.val) (he₂ : e₂ ∈ J.val) (hne : e₁ ≠ e₂)
    (hdef : (deficitUpperFilter J).card ≤
      1 + (𝒜.filter (fun Y => e₁ ∉ Y ∧ e₂ ∉ Y)).card) :
    2 * (upperFilter J).card ≤ 𝒜.card :=
  two_mul_card_upperFilter_antimatroid_le_of_maximal_of_card_deficit_le_one_add_avoid_two J hJ_irr
    (maximal_supIrred_of_min_upperFilter hmin) he₁ he₂ hne hdef

/-- Elementary Poonen (1992) accessible-singleton duality lemma: viewed directly as a union-closed
set family (`IsUnionClosedFamily 𝒜`), any finite antimatroid `𝒜` containing a nonempty set contains
an accessible singleton `{a} ∈ 𝒜` and therefore satisfies `|𝒜| ≤ 2 * |{X ∈ 𝒜 : a ∈ X}|` via
`Y ↦ insert a Y`, whereas the open lattice formulation `2 * |↑J| ≤ |𝒜|` on `AntimatroidLattice 𝒜`
corresponds via `dualOrderIdealFamily` / complementation to convex geometries without singletons. -/
lemma exists_mem_ground_two_mul_le_card_antimatroid [h𝒜 : IsAntimatroid 𝒜]
    (hne : ∃ A ∈ 𝒜, A.Nonempty) :
    IsUnionClosedFamily 𝒜 ∧
      ∃ a ∈ 𝒜.biUnion id, 𝒜.card ≤ 2 * (𝒜.filter (fun X => a ∈ X)).card := by
  refine ⟨fun _ _ hA hB => h𝒜.union_mem hA hB, ?_⟩
  rcases hne with ⟨A, hA_mem, hA_ne⟩
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
  rcases exists_accessible_subset_card A.card A hA_mem rfl 1 hA_pos with ⟨C, hC_mem, _, hC_card⟩
  rcases Finset.card_eq_one.mp hC_card with ⟨a, rfl⟩
  have ha_ground : a ∈ 𝒜.biUnion id :=
    Finset.mem_biUnion.mpr ⟨{a}, hC_mem, Finset.mem_singleton_self a⟩
  let g : Finset α → Finset α := fun Y => insert a Y
  have hg_maps :
      Set.MapsTo g ((𝒜.filter (fun Y => a ∉ Y)) : Set (Finset α))
        ((𝒜.filter (fun X => a ∈ X)) : Set (Finset α)) := by
    intro Y hY
    rw [Finset.mem_coe, Finset.mem_filter] at hY ⊢
    rcases hY with ⟨hY_mem, _⟩
    have hins : insert a Y = {a} ∪ Y := by simp
    refine ⟨?_, Finset.mem_insert_self a Y⟩
    dsimp only [g]
    rw [hins]
    exact h𝒜.union_mem hC_mem hY_mem
  have hg_inj : Set.InjOn g ((𝒜.filter (fun Y => a ∉ Y)) : Set (Finset α)) := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hY₁ hY₂
    have her := congrArg (fun S : Finset α => S.erase a) heq
    simpa only [g, Finset.erase_insert hY₁.2, Finset.erase_insert hY₂.2] using her
  have hle_avoid :
      (𝒜.filter (fun Y => a ∉ Y)).card ≤ (𝒜.filter (fun X => a ∈ X)).card :=
    Finset.card_le_card_of_injOn g hg_maps hg_inj
  have hpart := Finset.card_filter_add_card_filter_not (s := 𝒜) (p := fun X : Finset α => a ∈ X)
  exact ⟨a, ha_ground, by omega⟩

/-- **Exact Single-Missing-Element Characterization of Boundary Bottom Covers**:
In any finite antimatroid `𝒜`, `|∂(↑J)|` equals the exact number of feasible sets `Y ∈ 𝒜` missing
precisely one element of `J` (`|J \ Y| = 1`). -/
theorem card_boundaryCovers_antimatroid_eq_card_sdiff_eq_one [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) :
    (boundaryCovers J).card = (𝒜.filter (fun Y => (J.val \ Y).card = 1)).card := by
  have hcompl := card_boundaryCovers_add_nonBoundaryCompl_eq_complUpperFilter J
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := complUpperFilter J)
      (p := fun Y : AntimatroidLattice 𝒜 => (J.val \ Y.val).card = 1)
  have hnot_eq :
      (complUpperFilter J).filter (fun Y => (J.val \ Y.val).card ≠ 1) = nonBoundaryCompl J := by
    ext Y
    simp only [Finset.mem_filter, mem_complUpperFilter, antimatroid_le_iff,
      mem_nonBoundaryCompl_antimatroid_iff]
    constructor
    · rintro ⟨hnot_sub, hne1⟩
      rcases Finset.not_subset.mp hnot_sub with ⟨e, heJ, he_not_Y⟩
      have hpos : 0 < (J.val \ Y.val).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heJ, he_not_Y⟩⟩
      omega
    · intro hge2
      refine ⟨?_, by omega⟩
      intro hsub
      have hemp : J.val \ Y.val = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
      rw [hemp, Finset.card_empty] at hge2
      omega
  have h1_eq :
      ((complUpperFilter J).filter (fun Y => (J.val \ Y.val).card = 1)).card =
        (𝒜.filter (fun Y => (J.val \ Y).card = 1)).card := by
    let f : AntimatroidLattice 𝒜 → Finset α := fun Y => Y.val
    have hf_inj : Function.Injective f := fun _ _ h => AntimatroidLattice.ext h
    have hf_img :
        ((complUpperFilter J).filter (fun Y => (J.val \ Y.val).card = 1)).image f =
          𝒜.filter (fun Y => (J.val \ Y).card = 1) := by
      ext Y
      simp only [f, Finset.mem_image, Finset.mem_filter, mem_complUpperFilter, antimatroid_le_iff]
      constructor
      · rintro ⟨Z, ⟨_, h1⟩, rfl⟩
        exact ⟨Z.property, h1⟩
      · rintro ⟨hY𝒜, h1⟩
        refine ⟨⟨Y, hY𝒜⟩, ⟨?_, h1⟩, rfl⟩
        intro hsub
        rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty] at h1
        omega
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj]
  rw [hnot_eq, h1_eq] at hsplit
  omega

/-- Double-counting missing elements of `J` across `𝒜`:
`∑_{Y ∈ 𝒜} |J \ Y| = ∑_{e ∈ J} |{Y ∈ 𝒜 : e ∉ Y}|`. -/
lemma sum_card_sdiff_eq_sum_avoid (𝒜 : Finset (Finset α)) (S : Finset α) :
    ∑ Y ∈ 𝒜, (S \ Y).card = ∑ e ∈ S, (𝒜.filter (fun Y => e ∉ Y)).card := by
  have hsdiff :
      ∀ Y ∈ 𝒜, (S \ Y).card = ∑ e ∈ S, if e ∉ Y then (1 : ℕ) else 0 := by
    intro Y _
    have hflt : S \ Y = S.filter (fun e => e ∉ Y) := by
      ext e
      simp [Finset.mem_sdiff]
    rw [hflt, card_filter_eq_sum_ite]
  rw [Finset.sum_congr rfl hsdiff, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [← card_filter_eq_sum_ite]

/-- **Exact Three-Way Missing-Element First-Moment Identity**:
For every feasible set `J` in a finite antimatroid `𝒜`, summing single-element avoidance counts
over `e ∈ J` decomposes across `↑J` (`0` missing), `∂(↑J)` (`1` missing), and `nonBoundaryCompl J`
(`≥ 2` missing) as
`∑_{e ∈ J} |{Y ∈ 𝒜 : e ∉ Y}| = |∂(↑J)| + ∑_{Y ∈ nonBoundaryCompl J} |J \ Y|`. -/
theorem sum_avoid_eq_boundaryCovers_add_sum_nonBoundaryCompl [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) :
    ∑ e ∈ J.val, (𝒜.filter (fun Y => e ∉ Y)).card =
      (boundaryCovers J).card + ∑ Y ∈ nonBoundaryCompl J, (J.val \ Y.val).card := by
  rw [← sum_card_sdiff_eq_sum_avoid]
  have huniv_sum :
      ∑ Y ∈ 𝒜, (J.val \ Y).card = ∑ Y : AntimatroidLattice 𝒜, (J.val \ Y.val).card := by
    let S₀ : Finset α := J.val
    change ∑ Y ∈ 𝒜, (S₀ \ Y).card = ∑ Y : AntimatroidLattice 𝒜, (S₀ \ Y.val).card
    let f : AntimatroidLattice 𝒜 → Finset α := fun Y => Y.val
    have hf_inj : Function.Injective f := fun _ _ h => AntimatroidLattice.ext h
    have hf_img : (Finset.univ : Finset (AntimatroidLattice 𝒜)).image f = 𝒜 := by
      ext Y
      simp only [f, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨Z, hZ⟩ => hZ ▸ Z.property, fun hY => ⟨⟨Y, hY⟩, rfl⟩⟩
    have hsum_img :
        ∑ Y ∈ (Finset.univ : Finset (AntimatroidLattice 𝒜)).image f, (S₀ \ Y).card =
          ∑ Y : AntimatroidLattice 𝒜, (S₀ \ Y.val).card :=
      Finset.sum_image (fun _ _ _ _ h => hf_inj h)
    rwa [hf_img] at hsum_img
  rw [huniv_sum]
  have hsplit1 :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (AntimatroidLattice 𝒜)))
      (p := fun Y : AntimatroidLattice 𝒜 => J ≤ Y)
      (f := fun Y : AntimatroidLattice 𝒜 => (J.val \ Y.val).card)
  rw [← hsplit1]
  have hzero :
      ∑ Y ∈ (Finset.univ : Finset (AntimatroidLattice 𝒜)).filter (fun Y => J ≤ Y),
        (J.val \ Y.val).card = 0 := by
    apply Finset.sum_eq_zero
    intro Y hY
    have hsub : J.val ⊆ Y.val := (Finset.mem_filter.mp hY).2
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
  rw [hzero, zero_add]
  change ∑ Y ∈ complUpperFilter J, (J.val \ Y.val).card = _
  have hsplit2 :=
    Finset.sum_filter_add_sum_filter_not
      (s := complUpperFilter J)
      (p := fun Y : AntimatroidLattice 𝒜 => Y ∈ nonBoundaryCompl J)
      (f := fun Y : AntimatroidLattice 𝒜 => (J.val \ Y.val).card)
  rw [← hsplit2]
  have hnb_eq :
      (complUpperFilter J).filter (fun Y => Y ∈ nonBoundaryCompl J) = nonBoundaryCompl J := by
    ext Y
    simp only [Finset.mem_filter, mem_complUpperFilter, mem_nonBoundaryCompl]
    tauto
  rw [hnb_eq]
  have hbd_sum :
      ∑ Y ∈ (complUpperFilter J).filter (fun Y => Y ∉ nonBoundaryCompl J),
        (J.val \ Y.val).card =
        ((complUpperFilter J).filter (fun Y => Y ∉ nonBoundaryCompl J)).card := by
    have h1 :
        ∀ Y ∈ (complUpperFilter J).filter (fun Y => Y ∉ nonBoundaryCompl J),
          (J.val \ Y.val).card = 1 := by
      intro Y hY
      rcases Finset.mem_filter.mp hY with ⟨hcompl, hnot_nb⟩
      rw [mem_complUpperFilter, antimatroid_le_iff] at hcompl
      rw [mem_nonBoundaryCompl_antimatroid_iff] at hnot_nb
      rcases Finset.not_subset.mp hcompl with ⟨e, heJ, he_not_Y⟩
      have hpos : 0 < (J.val \ Y.val).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heJ, he_not_Y⟩⟩
      omega
    rw [Finset.sum_congr rfl h1]
    simp
  have hcard_part :=
    Finset.card_filter_add_card_filter_not
      (s := complUpperFilter J) (p := fun Y => Y ∈ nonBoundaryCompl J)
  rw [hnb_eq] at hcard_part
  have hcompl_bd := card_boundaryCovers_add_nonBoundaryCompl_eq_complUpperFilter J
  rw [hbd_sum]
  omega

/-- **Two-Sided Single-Element Avoidance Sandwich on `nonBoundaryCompl`**:
For every feasible set `J` in a finite antimatroid `𝒜`,
`(|𝒜| - |↑J|) + |nonBoundaryCompl J| ≤ ∑_{e ∈ J} |{Y ∈ 𝒜 : e ∉ Y}| ≤ (|𝒜| - |↑J|) + (|J| - 1) * |nonBoundaryCompl J|`
(an exact equality when `|J| = 2`). -/
theorem sum_avoid_nonBoundaryCompl_sandwich [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) :
    (𝒜.card - (upperFilter J).card) + (nonBoundaryCompl J).card ≤
        ∑ e ∈ J.val, (𝒜.filter (fun Y => e ∉ Y)).card ∧
      ∑ e ∈ J.val, (𝒜.filter (fun Y => e ∉ Y)).card ≤
        (𝒜.card - (upperFilter J).card) + (J.val.card - 1) * (nonBoundaryCompl J).card := by
  have hid := sum_avoid_eq_boundaryCovers_add_sum_nonBoundaryCompl J
  have hpart := card_boundaryCovers_add_nonBoundaryCompl_add_upperFilter J
  rw [card_antimatroidLattice] at hpart
  have hlow_sum :
      2 * (nonBoundaryCompl J).card ≤ ∑ Y ∈ nonBoundaryCompl J, (J.val \ Y.val).card := by
    have hconst : 2 * (nonBoundaryCompl J).card = ∑ _Y ∈ nonBoundaryCompl J, 2 := by
      simp [Nat.mul_comm]
    rw [hconst]
    apply Finset.sum_le_sum
    intro Y hY
    exact (mem_nonBoundaryCompl_antimatroid_iff J Y).mp hY
  have hhigh_sum :
      ∑ Y ∈ nonBoundaryCompl J, (J.val \ Y.val).card ≤
        J.val.card * (nonBoundaryCompl J).card := by
    have hconst : J.val.card * (nonBoundaryCompl J).card =
        ∑ _Y ∈ nonBoundaryCompl J, J.val.card := by
      simp [Nat.mul_comm]
    rw [hconst]
    apply Finset.sum_le_sum
    intro Y _
    exact Finset.card_le_card Finset.sdiff_subset
  constructor
  · omega
  · by_cases hJ0 : J.val.card = 0
    · have hnb_emp : nonBoundaryCompl J = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Y hY
        have hge2 := (mem_nonBoundaryCompl_antimatroid_iff J Y).mp hY
        have hle0 : (J.val \ Y.val).card ≤ J.val.card :=
          Finset.card_le_card Finset.sdiff_subset
        omega
      rw [hnb_emp] at hid hpart ⊢
      simp only [Finset.card_empty, Finset.sum_empty, add_zero, Nat.mul_zero] at hid hpart ⊢
      omega
    · have hmul_split :
          J.val.card * (nonBoundaryCompl J).card =
            (J.val.card - 1) * (nonBoundaryCompl J).card + (nonBoundaryCompl J).card := by
        have hk : J.val.card = (J.val.card - 1) + 1 := by omega
        nth_rw 1 [hk]
        rw [Nat.add_one_mul]
      omega

/-- **Unconditional First-Moment Single-Element Avoidance Exact `1/2` Theorem**:
In any finite antimatroid `𝒜`, for any feasible set `J` with `2 ≤ |J|`, single-element avoidance
counts `∑_{e ∈ J} |{Y ∈ 𝒜 : e ∉ Y}|` bound `(|J| - 1) * |nonBoundaryCompl J|` from below without
selecting any manual element pair `(e₁, e₂)`; whenever
`(|J| - 1) * |deficit(J)| + (|𝒜| - |↑J|) ≤ (|J| - 1) * ∑_{s ∈ surplus(J)} (|boundaryLowerCovers J s| - 1) + ∑_{e ∈ J} |{Y ∈ 𝒜 : e ∉ Y}|`,
one obtains `2 * |↑J| ≤ |𝒜|` unconditionally (certifying `LockerBlowup-2897`, `TwinLock-15`,
`TwinZ3-1513`, `Z3-109`, and all multi-deficit benchmarks directly from first-moment frequencies). -/
theorem two_mul_card_upperFilter_antimatroid_le_of_first_moment_avoid [IsAntimatroid 𝒜]
    (J : AntimatroidLattice 𝒜) (hJ2 : 2 ≤ J.val.card)
    (hfm :
      (J.val.card - 1) * (deficitUpperFilter J).card + (𝒜.card - (upperFilter J).card) ≤
        (J.val.card - 1) *
            (∑ s ∈ surplusUpperFilter J, ((boundaryLowerCovers J s).card - 1)) +
          ∑ e ∈ J.val, (𝒜.filter (fun Y => e ∉ Y)).card) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  have hup_sand := (sum_avoid_nonBoundaryCompl_sandwich J).2
  have hk_pos : 0 < J.val.card - 1 := by omega
  have hmul_le :
      (J.val.card - 1) * (deficitUpperFilter J).card ≤
        (J.val.card - 1) *
          ((∑ s ∈ surplusUpperFilter J, ((boundaryLowerCovers J s).card - 1)) +
            (nonBoundaryCompl J).card) := by
    rw [Nat.mul_add]
    omega
  have hdef_le :
      (deficitUpperFilter J).card ≤
        (∑ s ∈ surplusUpperFilter J, ((boundaryLowerCovers J s).card - 1)) +
          (nonBoundaryCompl J).card :=
    Nat.le_of_mul_le_mul_left hmul_le hk_pos
  have hle_card : 2 * (upperFilter J).card ≤ Fintype.card (AntimatroidLattice 𝒜) :=
    (two_mul_card_upperFilter_le_iff_deficit_le_surplusExcess_add_nonBoundaryCompl J).mpr hdef_le
  rwa [card_antimatroidLattice] at hle_card

/-- In an antimatroid `𝒜`, for any `X ≥ J ⊔ Q`, the `J`-avoiding lower covers `Y ⋖ X` that remain
above `Q` correspond bijectively to removable elements `e ∈ removableElems 𝒜 X.val ∩ (J.val \ Q.val)`. -/
lemma card_boundaryLowerCovers_filter_le_antimatroid [IsAntimatroid 𝒜]
    (J Q X : AntimatroidLattice 𝒜) (hJQX : J ⊔ Q ≤ X) :
    ((boundaryLowerCovers J X).filter (fun Y => Q ≤ Y)).card =
      (removableElems 𝒜 X.val ∩ (J.val \ Q.val)).card := by
  have hJX : J.val ⊆ X.val := le_trans (le_sup_left (a := J) (b := Q)) hJQX
  have hQX : Q.val ⊆ X.val := le_trans (le_sup_right (a := J) (b := Q)) hJQX
  symm
  let S : Finset α := removableElems 𝒜 X.val ∩ (J.val \ Q.val)
  let f : α → AntimatroidLattice 𝒜 := fun e =>
    if hmem : X.val.erase e ∈ 𝒜 then ⟨X.val.erase e, hmem⟩ else X
  have hf_inj : Set.InjOn f (S : Set α) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    simp only [S, Finset.mem_inter, removableElems, Finset.mem_filter] at he₁ he₂
    have hm₁ : X.val.erase e₁ ∈ 𝒜 := he₁.1.2
    have hm₂ : X.val.erase e₂ ∈ 𝒜 := he₂.1.2
    have hval : X.val.erase e₁ = X.val.erase e₂ := by
      have := congrArg AntimatroidLattice.val heq
      simpa [f, hm₁, hm₂] using this
    by_contra hne
    have hin : e₁ ∈ X.val.erase e₂ := Finset.mem_erase.mpr ⟨hne, he₁.1.1⟩
    rw [← hval] at hin
    simp at hin
  have hf_img :
      S.image f = (boundaryLowerCovers J X).filter (fun Y => Q ≤ Y) := by
    ext Y
    simp only [S, boundaryLowerCovers, Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff,
      removableElems, Finset.mem_filter, Finset.mem_univ, true_and, antimatroid_le_iff]
    constructor
    · rintro ⟨e, ⟨⟨heX, herase⟩, heJ, he_not_Q⟩, rfl⟩
      simp only [f, herase, ↓reduceDIte]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (antimatroid_covBy_iff ⟨X.val.erase e, herase⟩ X).mpr
          ⟨e, Finset.notMem_erase e X.val, (Finset.insert_erase heX).symm⟩
      · intro hJ_sub
        exact Finset.notMem_erase e X.val (hJ_sub heJ)
      · intro u huQ
        exact Finset.mem_erase.mpr ⟨fun heq => he_not_Q (heq ▸ huQ), hQX huQ⟩
    · rintro ⟨⟨hcov, hnot_JY⟩, hQY⟩
      rcases (antimatroid_covBy_iff Y X).mp hcov with ⟨e, he_not_Y, hX_eq⟩
      have heX : e ∈ X.val := by rw [hX_eq]; exact Finset.mem_insert_self e Y.val
      have hYer : X.val.erase e = Y.val := by rw [hX_eq, Finset.erase_insert he_not_Y]
      have heJ : e ∈ J.val := by
        by_contra he_not_J
        apply hnot_JY
        intro u huJ
        have hu_ins : u ∈ insert e Y.val := hX_eq ▸ hJX huJ
        rcases Finset.mem_insert.mp hu_ins with rfl | huY
        · exact (he_not_J huJ).elim
        · exact huY
      have he_not_Q : e ∉ Q.val := fun heQ => he_not_Y (hQY heQ)
      refine ⟨e, ⟨⟨heX, hYer ▸ Y.property⟩, heJ, he_not_Q⟩, ?_⟩
      apply AntimatroidLattice.ext
      have hmem : X.val.erase e ∈ 𝒜 := hYer ▸ Y.property
      simpa only [f, hmem, ↓reduceDIte] using hYer
  rw [← hf_img, Finset.card_image_of_injOn hf_inj]

/-- **Exact Antimatroid Cross-Filter Removable-Element Decomposition**:
For any two feasible sets `J, Q` in a finite antimatroid `𝒜`,
`|↑Q| = |↑(J ⊔ Q)| + ∑_{X ∈ ↑(J ⊔ Q)} |removableElems 𝒜 X.val ∩ (J.val \ Q.val)| + |{Y ∈ nonBoundaryCompl J : Q ≤ Y}|`. -/
theorem card_upperFilter_antimatroid_eq_sup_add_sum_rem_sdiff_add_nonBoundaryCompl
    [IsAntimatroid 𝒜] (J Q : AntimatroidLattice 𝒜) :
    (upperFilter Q).card =
      (upperFilter (J ⊔ Q)).card +
        (∑ X ∈ upperFilter (J ⊔ Q),
          (removableElems 𝒜 X.val ∩ (J.val \ Q.val)).card) +
        ((nonBoundaryCompl J).filter (fun Y => Q ≤ Y)).card := by
  rw [card_upperFilter_eq_sup_add_sum_boundaryLowerCovers_add_nonBoundaryCompl J Q]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro X hX
  exact card_boundaryLowerCovers_filter_le_antimatroid J Q X (mem_upperFilter.mp hX)

/-- **Antimatroid Minimum-Filter Unweighted Witness-Cover Exact `1/2` Theorem**:
Let `J*` minimize `|↑Q|` across `J(𝒜)` in a finite antimatroid `𝒜`. Whenever a nonempty witness set
`𝒞 ⊆ J(𝒜)` satisfies
`|𝒞| * |deficit(J*)| + 2 * ∑_{Q ∈ 𝒞} |↑(J* ⊔ Q)| ≤ |𝒞| * |↑J*| + ∑_{Q ∈ 𝒞} |{X ∈ deficit(J*) : Q ≤ X}|`
(equivalent by `exists_witness_cover_iff_exists_partial_witness` to the single-witness
partial-deficit bound below), one obtains `2 * |↑J*| ≤ |𝒜|` unconditionally (simultaneously
certifying `Z3-109`, `Locker-251`, `TwinZ3-1513`, `MeetSepZ3-1841`, `LockerBlowup-2897`,
`TopLockZ3-729`, and `TopLockZ3-5473`). -/
theorem two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_witness_cover
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜)
    (hmin : ∀ Q ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter Q).card)
    (𝒞 : Finset (AntimatroidLattice 𝒜)) (h𝒞_ne : 𝒞.Nonempty)
    (h𝒞_sub : 𝒞 ⊆ supIrredFinset (AntimatroidLattice 𝒜))
    (hcover :
      𝒞.card * (deficitUpperFilter J).card +
          2 * (∑ Q ∈ 𝒞, (upperFilter (J ⊔ Q)).card) ≤
        𝒞.card * (upperFilter J).card +
          ∑ Q ∈ 𝒞, ((deficitUpperFilter J).filter (fun X => Q ≤ X)).card) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  have hle :=
    two_mul_card_upperFilter_le_of_min_upperFilter_witness_cover hmin 𝒞 h𝒞_ne h𝒞_sub hcover
  rwa [card_antimatroidLattice] at hle

/-- **Antimatroid Single-Witness Partial-Deficit Exact `1/2` Theorem**:
Let `J*` minimize `|↑W|` across `J(𝒜)` in a finite antimatroid `𝒜`. If a single join-irreducible
`Q ∈ J(𝒜)` satisfies `2 * |↑(J* ⊔ Q)| + |{X ∈ deficit(J*) : ¬ Q ≤ X}| ≤ |↑J*|`, then
`2 * |↑J*| ≤ |𝒜|`. -/
theorem two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_partial_witness
    [IsAntimatroid 𝒜] (J Q : AntimatroidLattice 𝒜)
    (hmin : ∀ W ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter W).card)
    (hQ : SupIrred Q)
    (hpart :
      2 * (upperFilter (J ⊔ Q)).card +
          ((deficitUpperFilter J).filter (fun X => ¬ Q ≤ X)).card ≤
        (upperFilter J).card) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  have hle := two_mul_card_upperFilter_le_of_min_upperFilter_partial_witness hmin hQ hpart
  rwa [card_antimatroidLattice] at hle

/-- **Antimatroid Multiplicity-Bounded Multi-Witness Deficit-Cover Exact `1/2` Theorem**:
Let `J*` minimize `|↑W|` across `J(𝒜)` in a finite antimatroid `𝒜`, let `𝒞 ⊆ J(𝒜)`, and let
`1 ≤ μ` bound how many witnesses in `𝒞` can simultaneously lie below any element of
`surplus(J*) ∪ nonBoundaryCompl(J*)`. Whenever
`μ * |deficit(J*)| + 2 * ∑_{Q ∈ 𝒞} |↑(J* ⊔ Q)| ≤ |𝒞| * |↑J*| + ∑_{Q ∈ 𝒞} |{X ∈ deficit(J*) : Q ≤ X}|`,
one obtains `2 * |↑J*| ≤ |𝒜|` unconditionally (certifying `SingleWitnessRefuter-239` at
`|𝒞| = 3, μ = 2: 246 ≤ 249` where every single witness fails at `73 > 65`). -/
theorem two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_multiplicity_witness_cover
    [IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜)
    (hmin : ∀ W ∈ supIrredFinset (AntimatroidLattice 𝒜),
      (upperFilter J).card ≤ (upperFilter W).card)
    (𝒞 : Finset (AntimatroidLattice 𝒜))
    (h𝒞_sub : 𝒞 ⊆ supIrredFinset (AntimatroidLattice 𝒜))
    (μ : ℕ) (hμ_pos : 1 ≤ μ)
    (hμ_surp : ∀ s ∈ surplusUpperFilter J, (𝒞.filter (fun Q => Q ≤ s)).card ≤ μ)
    (hμ_nbc : ∀ y ∈ nonBoundaryCompl J, (𝒞.filter (fun Q => Q ≤ y)).card ≤ μ)
    (hcover :
      μ * (deficitUpperFilter J).card +
          2 * (∑ Q ∈ 𝒞, (upperFilter (J ⊔ Q)).card) ≤
        𝒞.card * (upperFilter J).card +
          ∑ Q ∈ 𝒞, ((deficitUpperFilter J).filter (fun X => Q ≤ X)).card) :
    2 * (upperFilter J).card ≤ 𝒜.card := by
  have hle :=
    two_mul_card_upperFilter_le_of_min_upperFilter_multiplicity_witness_cover
      hmin 𝒞 h𝒞_sub μ hμ_pos hμ_surp hμ_nbc hcover
  rwa [card_antimatroidLattice] at hle

/-- **Singleton-Difference Cross-Filter Half-Cone Bound**:
In any finite antimatroid `𝒜`, whenever `|J \ Q| = 1`, no element `Y ≥ Q` can miss two elements
of `J` (`nonBoundaryCompl(J) ∩ ↑Q = ∅`), and every `X ∈ ↑(J ⊔ Q)` contributes at most one
`Q`-preserving boundary lower cover (`0` when `X ∈ deficit(J)`), yielding
`|↑Q| + |{X ∈ deficit(J) : Q ≤ X}| ≤ 2 * |↑(J ⊔ Q)|`. -/
theorem card_upperFilter_add_deficit_inter_le_two_mul_sup_of_sdiff_singleton
    [IsAntimatroid 𝒜] (J Q : AntimatroidLattice 𝒜)
    (hsdiff : (J.val \ Q.val).card = 1) :
    (upperFilter Q).card + ((deficitUpperFilter J).filter (fun X => Q ≤ X)).card ≤
      2 * (upperFilter (J ⊔ Q)).card := by
  have hnbc_zero : ((nonBoundaryCompl J).filter (fun Y => Q ≤ Y)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Y hY hQY
    have hge2 : 2 ≤ (J.val \ Y.val).card := (mem_nonBoundaryCompl_antimatroid_iff J Y).mp hY
    have hsub : J.val \ Y.val ⊆ J.val \ Q.val :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl hQY
    have hle1 : (J.val \ Y.val).card ≤ 1 := hsdiff ▸ Finset.card_le_card hsub
    omega
  have hdef_sub :
      (deficitUpperFilter J).filter (fun X => Q ≤ X) =
        (upperFilter (J ⊔ Q)).filter (fun X => X ∈ deficitUpperFilter J) := by
    ext X
    simp only [Finset.mem_filter, mem_upperFilter, sup_le_iff]
    constructor
    · rintro ⟨hXdef, hQX⟩
      exact ⟨⟨(mem_deficitUpperFilter_iff.mp hXdef).1, hQX⟩, hXdef⟩
    · rintro ⟨⟨_, hQX⟩, hXdef⟩
      exact ⟨hXdef, hQX⟩
  have hsum_le :
      (∑ X ∈ upperFilter (J ⊔ Q), (removableElems 𝒜 X.val ∩ (J.val \ Q.val)).card) +
          ((upperFilter (J ⊔ Q)).filter (fun X => X ∈ deficitUpperFilter J)).card ≤
        (upperFilter (J ⊔ Q)).card := by
    rw [card_filter_eq_sum_ite]
    have hc : (upperFilter (J ⊔ Q)).card = ∑ _X ∈ upperFilter (J ⊔ Q), (1 : ℕ) := by simp
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro X _
    split_ifs with hXdef
    · have hzero : (removableElems 𝒜 X.val ∩ (J.val \ Q.val)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_inter.mp he with ⟨herem, hesdiff⟩
        have heJ : e ∈ J.val := (Finset.mem_sdiff.mp hesdiff).1
        rcases Finset.mem_filter.mp herem with ⟨heX, hXer⟩
        let Y : AntimatroidLattice 𝒜 := ⟨X.val.erase e, hXer⟩
        have hcov : Y ⋖ X :=
          (antimatroid_covBy_iff Y X).mpr ⟨e, Finset.notMem_erase e X.val, (Finset.insert_erase heX).symm⟩
        have hJY : J ≤ Y := (mem_deficitUpperFilter_iff.mp hXdef).2 Y hcov
        exact Finset.notMem_erase e X.val (hJY heJ)
      omega
    · have hle1 : (removableElems 𝒜 X.val ∩ (J.val \ Q.val)).card ≤ 1 :=
        hsdiff ▸ Finset.card_le_card Finset.inter_subset_right
      omega
  have hdecomp := card_upperFilter_antimatroid_eq_sup_add_sum_rem_sdiff_add_nonBoundaryCompl J Q
  rw [hnbc_zero] at hdecomp
  rw [hdef_sub]
  omega

/-- **Rank-2 Dual Element-Capture & Bilateral Half-Cone Theorem**:
For every rank-2 maximal join-irreducible `J = {a, r} ∈ max(J(𝒜))` (`a ≠ r`,
`removableElems 𝒜 J.val = {r}`) and every deficit `X ∈ deficit(J)`, *both* elements `r` and `a`
admit complementary capturing join-irreducibles `Q_r, Q_a ≤ X` with `J \ Q_r = {a}` and
`J \ Q_a = {r}`, each satisfying `|↑Q| + |{Z ∈ deficit(J) : Q ≤ Z}| ≤ 2 * |↑(J ⊔ Q)|`. -/
theorem rank_two_dual_capture_of_mem_deficit
    [h𝒜 : IsAntimatroid 𝒜] (J : AntimatroidLattice 𝒜) {a r : α}
    (hne : a ≠ r) (hJ_eq : J.val = {a, r})
    (hremJ : removableElems 𝒜 J.val = {r})
    (hJ_max : ∀ Q : AntimatroidLattice 𝒜, SupIrred Q → J ≤ Q → Q = J)
    {X : AntimatroidLattice 𝒜} (hXdef : X ∈ deficitUpperFilter J) :
    (∃ Qr : AntimatroidLattice 𝒜,
      SupIrred Qr ∧ Qr ≤ X ∧ J.val \ Qr.val = {a} ∧
        (upperFilter Qr).card + ((deficitUpperFilter J).filter (fun Z => Qr ≤ Z)).card ≤
          2 * (upperFilter (J ⊔ Qr)).card) ∧
    (∃ Qa : AntimatroidLattice 𝒜,
      SupIrred Qa ∧ Qa ≤ X ∧ J.val \ Qa.val = {r} ∧
        (upperFilter Qa).card + ((deficitUpperFilter J).filter (fun Z => Qa ≤ Z)).card ≤
          2 * (upperFilter (J ⊔ Qa)).card) := by
  have hJX : J ≤ X := (mem_deficitUpperFilter_iff.mp hXdef).1
  have haJ : a ∈ J.val := by rw [hJ_eq]; simp
  have hrJ : r ∈ J.val := by rw [hJ_eq]; simp
  have hnot_rem : ∀ e ∈ J.val, e ∉ removableElems 𝒜 X.val := by
    intro e heJ herem
    rcases Finset.mem_filter.mp herem with ⟨heX, hXer⟩
    let Y : AntimatroidLattice 𝒜 := ⟨X.val.erase e, hXer⟩
    have hcov : Y ⋖ X :=
      (antimatroid_covBy_iff Y X).mpr ⟨e, Finset.notMem_erase e X.val, (Finset.insert_erase heX).symm⟩
    have hJY : J ≤ Y := (mem_deficitUpperFilter_iff.mp hXdef).2 Y hcov
    exact Finset.notMem_erase e X.val (hJY heJ)
  have hJer_r : J.val.erase r = {a} := by
    rw [hJ_eq, Finset.pair_comm]
    exact Finset.erase_insert (Finset.notMem_singleton.mpr hne.symm)
  have hJer_a : J.val.erase a = {r} := by
    rw [hJ_eq]
    exact Finset.erase_insert (Finset.notMem_singleton.mpr hne)
  have ha_mem : ({a} : Finset α) ∈ 𝒜 := by
    have hr_in : r ∈ removableElems 𝒜 J.val := by rw [hremJ]; simp
    have her_mem : J.val.erase r ∈ 𝒜 := (Finset.mem_filter.mp hr_in).2
    rwa [hJer_r] at her_mem
  have hr_core_a : r ∈ feasibleCore 𝒜 (X.val.erase a) := by
    by_contra hr_not_ca
    have hdecomp := eq_union_biUnion_feasibleCore_erase_of_maximal J hJ_max hJX
    let Ca := feasibleCore 𝒜 (X.val.erase a)
    let Cr := feasibleCore 𝒜 (X.val.erase r)
    have hr_not_cr : r ∉ Cr := fun h =>
      Finset.notMem_erase r X.val (feasibleCore_subset 𝒜 (X.val.erase r) h)
    have hXer_eq : X.val.erase r = ({a} ∪ Ca) ∪ Cr := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro ⟨hur, huX⟩
        rw [hdecomp, hJ_eq] at huX
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion] at huX
        rcases huX with (rfl | rfl) | ⟨e, rfl | rfl, hue⟩
        · exact Or.inl (Or.inl rfl)
        · exact (hur rfl).elim
        · exact Or.inl (Or.inr hue)
        · exact Or.inr hue
      · rintro ((rfl | huCa) | huCr)
        · exact ⟨hne, hJX haJ⟩
        · exact ⟨fun h => hr_not_ca (h ▸ huCa),
            Finset.erase_subset a X.val (feasibleCore_subset 𝒜 (X.val.erase a) huCa)⟩
        · exact Finset.mem_erase.mp (feasibleCore_subset 𝒜 (X.val.erase r) huCr)
    have hXer_mem : X.val.erase r ∈ 𝒜 := by
      rw [hXer_eq]
      exact h𝒜.union_mem (h𝒜.union_mem ha_mem (feasibleCore_mem (X.val.erase a)))
        (feasibleCore_mem (X.val.erase r))
    exact hnot_rem r hrJ (Finset.mem_filter.mpr ⟨hJX hrJ, hXer_mem⟩)
  constructor
  · have hsub_r : J.val.erase r ⊆ feasibleCore 𝒜 (X.val.erase r) := by
      rw [hJer_r]
      exact subset_feasibleCore_of_mem ha_mem
        (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, hJX haJ⟩))
    rcases element_capture_of_not_mem_removableElems J hJ_max hJX hrJ hsub_r (hnot_rem r hrJ) with
      ⟨Qr, hQr_irr, hQrX, hnot_JQr, hrQr, _⟩
    have ha_not_Qr : a ∉ Qr.val := by
      intro haQr
      apply hnot_JQr
      change J.val ⊆ Qr.val
      rw [hJ_eq]
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact haQr
      · exact (Finset.mem_singleton.mp hu') ▸ hrQr
    have hsdiff_r : J.val \ Qr.val = {a} := by
      rw [hJ_eq]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hunot⟩
        · rfl
        · exact (hunot hrQr).elim
      · rintro rfl
        exact ⟨Or.inl rfl, ha_not_Qr⟩
    refine ⟨Qr, hQr_irr, hQrX, hsdiff_r, ?_⟩
    exact card_upperFilter_add_deficit_inter_le_two_mul_sup_of_sdiff_singleton J Qr
      (by rw [hsdiff_r, Finset.card_singleton])
  · have hsub_a : J.val.erase a ⊆ feasibleCore 𝒜 (X.val.erase a) := by
      rw [hJer_a, Finset.singleton_subset_iff]
      exact hr_core_a
    rcases element_capture_of_not_mem_removableElems J hJ_max hJX haJ hsub_a (hnot_rem a haJ) with
      ⟨Qa, hQa_irr, hQaX, hnot_JQa, haQa, _⟩
    have hr_not_Qa : r ∉ Qa.val := by
      intro hrQa
      apply hnot_JQa
      change J.val ⊆ Qa.val
      rw [hJ_eq]
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact haQa
      · exact (Finset.mem_singleton.mp hu') ▸ hrQa
    have hsdiff_a : J.val \ Qa.val = {r} := by
      rw [hJ_eq]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hunot⟩
        · exact (hunot haQa).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hr_not_Qa⟩
    refine ⟨Qa, hQa_irr, hQaX, hsdiff_a, ?_⟩
    exact card_upperFilter_add_deficit_inter_le_two_mul_sup_of_sdiff_singleton J Qa
      (by rw [hsdiff_a, Finset.card_singleton])

end ElementAvoidanceInduction

end TruthMines.UnionClosed
