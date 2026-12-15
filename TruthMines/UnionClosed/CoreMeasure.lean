import TruthMines.UnionClosed.Antimatroid
import Mathlib.Data.Finset.Powerset

/-!
# Edelman–Jamison Core Interval Partition and Dyadic Cone-Measure Identities

This module formalizes the exact boolean-interval partition of the power set `2^E` induced by the
feasible-core operator `feasibleCore 𝒜` of a finite antimatroid `𝒜` (Edelman & Jamison,
*Geom. Dedicata* 19 (1985), Theorem 3.7; Korte, Lovász & Schrader, *Greedoids* (1991), Chapter III)
and derives its exact upper-cone dyadic sum identities and dense/high-rank `1/2` corollaries:

1. **Exact Core Fiber Characterization (`feasibleCore_eq_iff_subset_sdiff_feasibleExts`)**:
   For `E = antimatroidGround 𝒜`, `feasibleExts 𝒜 X = {e ∈ E \ X : insert e X ∈ 𝒜}`, any feasible
   set `X ∈ 𝒜`, and any `S ⊆ E`,
   `feasibleCore 𝒜 S = X ↔ X ⊆ S ∧ S ⊆ E \ feasibleExts 𝒜 X`.
2. **Upper-Cone Dyadic Core-Measure Identity (`sum_filter_two_pow_compl_feasibleExts_eq`)**:
   For every feasible set `W ∈ 𝒜`,
   `∑ X ∈ 𝒜 with W ⊆ X, 2 ^ (|E| - |X| - |feasibleExts 𝒜 X|) = 2 ^ (|E| - |W|)`.
   In particular:
   - Total partition identity (`W = ∅`): `∑ X ∈ 𝒜, 2 ^ (|E| - |X| - |feasibleExts 𝒜 X|) = 2 ^ |E|`.
   - Exact atom half-measure (`W = {a} ∈ 𝒜`): `2 * ∑ X ∈ ↑{a}, w(X) = ∑ X ∈ 𝒜, w(X) = 2 ^ |E|`.
   - Quarter-measure upper bound for non-atoms (`2 ≤ |W|`): `4 * ∑ X ∈ ↑W, w(X) ≤ 2 ^ |E|`.
3. **Locked-Extension Defect Lower Bound & Ground-Rank `1/2` Criterion
   (`card_upperFilter_add_locked_le_two_pow_sdiff`,
   `two_mul_card_upperFilter_le_of_two_pow_ground_sdiff_le`)**:
   Since `w(X) ≥ 1` everywhere on `𝒜` and `w(X) ≥ 2` whenever `|X| + |feasibleExts 𝒜 X| < |E|`,
   `(|↑W|) + |{X ∈ ↑W : |X| + |feasibleExts 𝒜 X| < |E|}| ≤ 2 ^ (|E| - |W|)`, yielding `2 * |↑Q| ≤ |𝒜|`
   whenever `2 ^ (|E| + 1 - |Q|) ≤ |𝒜| + 2 * |{X ∈ ↑Q : |X| + |feasibleExts 𝒜 X| < |E|}|`
   (depending on `|E| - |Q|` rather than `|J(𝒜)|` as in Czédli–Schmidt 2008).
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped Classical

section EdelmanJamisonCoreMeasure

variable {α : Type*}

/-- The ground set `E = ⋃ 𝒜` of a set family `𝒜`. -/
noncomputable def antimatroidGround (𝒜 : Finset (Finset α)) : Finset α :=
  𝒜.biUnion id

/-- The set of feasible one-element extensions `{e ∈ E \ X : insert e X ∈ 𝒜}` of `X` in `𝒜`. -/
noncomputable def feasibleExts (𝒜 : Finset (Finset α)) (X : Finset α) : Finset α :=
  (antimatroidGround 𝒜 \ X).filter (fun e => insert e X ∈ 𝒜)

/-- Every member `X ∈ 𝒜` is a subset of `antimatroidGround 𝒜`. -/
theorem subset_antimatroidGround_of_mem {𝒜 : Finset (Finset α)} {X : Finset α} (hX : X ∈ 𝒜) :
    X ⊆ antimatroidGround 𝒜 := by
  intro e he
  exact Finset.mem_biUnion.mpr ⟨X, hX, he⟩

/-- `X` and `feasibleExts 𝒜 X` are disjoint. -/
theorem disjoint_feasibleExts (𝒜 : Finset (Finset α)) (X : Finset α) :
    Disjoint X (feasibleExts 𝒜 X) := by
  rw [Finset.disjoint_left]
  intro e heX heExt
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp heExt).1).2 heX

/-- For every `X ∈ 𝒜`, `X ⊆ antimatroidGround 𝒜 \ feasibleExts 𝒜 X`. -/
theorem subset_ground_sdiff_feasibleExts {𝒜 : Finset (Finset α)} {X : Finset α} (hX : X ∈ 𝒜) :
    X ⊆ antimatroidGround 𝒜 \ feasibleExts 𝒜 X := by
  intro e heX
  exact Finset.mem_sdiff.mpr
    ⟨subset_antimatroidGround_of_mem hX heX,
      Finset.disjoint_left.mp (disjoint_feasibleExts 𝒜 X) heX⟩

/-- For every `X ∈ 𝒜`, `|X| + |feasibleExts 𝒜 X| ≤ |antimatroidGround 𝒜|`. -/
theorem card_add_card_feasibleExts_le_ground {𝒜 : Finset (Finset α)} {X : Finset α} (hX : X ∈ 𝒜) :
    X.card + (feasibleExts 𝒜 X).card ≤ (antimatroidGround 𝒜).card := by
  have hsub : X ∪ feasibleExts 𝒜 X ⊆ antimatroidGround 𝒜 := by
    refine Finset.union_subset (subset_antimatroidGround_of_mem hX) ?_
    intro e he
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
  have hcard_u := Finset.card_union_of_disjoint (disjoint_feasibleExts 𝒜 X)
  have hle := Finset.card_le_card hsub
  omega

/-- Cardinality of a boolean interval `{S ⊆ B : A ⊆ S}` in `Finset α`. -/
theorem card_powerset_filter_subset {A B : Finset α} (hAB : A ⊆ B) :
    (B.powerset.filter (fun S => A ⊆ S)).card = 2 ^ (B.card - A.card) := by
  let f : Finset α → Finset α := fun T => A ∪ T
  have hf_inj : Set.InjOn f (((B \ A).powerset : Finset (Finset α)) : Set (Finset α)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    dsimp only [f] at hEq
    have h₁ : T₁ ⊆ B \ A := Finset.mem_powerset.mp hT₁
    have h₂ : T₂ ⊆ B \ A := Finset.mem_powerset.mp hT₂
    ext x
    constructor
    · intro hx₁
      have hxnotA : x ∉ A := (Finset.mem_sdiff.mp (h₁ hx₁)).2
      have hxu : x ∈ A ∪ T₂ := by
        rw [← hEq]
        exact Finset.mem_union_right A hx₁
      rcases Finset.mem_union.mp hxu with hxA | hx₂
      · exact False.elim (hxnotA hxA)
      · exact hx₂
    · intro hx₂
      have hxnotA : x ∉ A := (Finset.mem_sdiff.mp (h₂ hx₂)).2
      have hxu : x ∈ A ∪ T₁ := by
        rw [hEq]
        exact Finset.mem_union_right A hx₂
      rcases Finset.mem_union.mp hxu with hxA | hx₁
      · exact False.elim (hxnotA hxA)
      · exact hx₁
  have hf_img :
      ((B \ A).powerset).image f = B.powerset.filter (fun S => A ⊆ S) := by
    ext S
    simp only [f, Finset.mem_image, Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Finset.union_subset hAB (le_trans hT Finset.sdiff_subset), Finset.subset_union_left⟩
    · rintro ⟨hSB, hAS⟩
      refine ⟨S \ A, Finset.sdiff_subset_sdiff hSB (Finset.Subset.refl A), ?_⟩
      exact Finset.union_sdiff_of_subset hAS
  rw [← hf_img, Finset.card_image_of_injOn hf_inj, Finset.card_powerset]
  have hsdiff := Finset.card_sdiff_add_card_eq_card hAB
  have hdiff_eq : (B \ A).card = B.card - A.card := by omega
  rw [hdiff_eq]

/-- **Edelman–Jamison Exact Core Fiber Characterization**:
For any finite antimatroid `𝒜`, feasible set `X ∈ 𝒜`, and `S ⊆ antimatroidGround 𝒜`,
`feasibleCore 𝒜 S = X` if and only if `X ⊆ S` and `S ⊆ antimatroidGround 𝒜 \ feasibleExts 𝒜 X`. -/
theorem feasibleCore_eq_iff_subset_sdiff_feasibleExts
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] {X S : Finset α}
    (hX : X ∈ 𝒜) (hS : S ⊆ antimatroidGround 𝒜) :
    feasibleCore 𝒜 S = X ↔
      X ⊆ S ∧ S ⊆ antimatroidGround 𝒜 \ feasibleExts 𝒜 X := by
  constructor
  · rintro rfl
    refine ⟨feasibleCore_subset 𝒜 S, ?_⟩
    intro e heS
    refine Finset.mem_sdiff.mpr ⟨hS heS, ?_⟩
    intro heExt
    rcases Finset.mem_filter.mp heExt with ⟨he_sd, hins_mem⟩
    have henot : e ∉ feasibleCore 𝒜 S := (Finset.mem_sdiff.mp he_sd).2
    have hins_sub : insert e (feasibleCore 𝒜 S) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨heS, feasibleCore_subset 𝒜 S⟩
    have hsub_core := subset_feasibleCore_of_mem hins_mem hins_sub
    exact henot (hsub_core (Finset.mem_insert_self e (feasibleCore 𝒜 S)))
  · rintro ⟨hXS, hS_sub⟩
    have hY_mem : feasibleCore 𝒜 S ∈ 𝒜 := feasibleCore_mem S
    have hY_sub : feasibleCore 𝒜 S ⊆ S := feasibleCore_subset 𝒜 S
    have hXY : X ⊆ feasibleCore 𝒜 S := subset_feasibleCore_of_mem hX hXS
    by_contra hne
    have hnot : ¬ feasibleCore 𝒜 S ⊆ X := fun hYX => hne (le_antisymm hYX hXY)
    rcases exists_insert_mem_of_not_subset hX hY_mem hnot with ⟨e, he_sd, hins_mem⟩
    rcases Finset.mem_sdiff.mp he_sd with ⟨heY, henotX⟩
    have heS : e ∈ S := hY_sub heY
    have heExt : e ∈ feasibleExts 𝒜 X :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hS heS, henotX⟩, hins_mem⟩
    exact (Finset.mem_sdiff.mp (hS_sub heS)).2 heExt

/-- Exact cardinality of each core fiber `{S ⊆ E : feasibleCore 𝒜 S = X}` (`X ∈ 𝒜`). -/
theorem card_filter_powerset_feasibleCore_eq
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] {X : Finset α} (hX : X ∈ 𝒜) :
    ((antimatroidGround 𝒜).powerset.filter (fun S => feasibleCore 𝒜 S = X)).card =
      2 ^ ((antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card) := by
  have hfilt_eq :
      (antimatroidGround 𝒜).powerset.filter (fun S => feasibleCore 𝒜 S = X) =
        (antimatroidGround 𝒜 \ feasibleExts 𝒜 X).powerset.filter (fun S => X ⊆ S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hSE, hcore⟩
      rcases (feasibleCore_eq_iff_subset_sdiff_feasibleExts hX hSE).mp hcore with ⟨hXS, hSsub⟩
      exact ⟨hSsub, hXS⟩
    · rintro ⟨hSsub, hXS⟩
      have hSE : S ⊆ antimatroidGround 𝒜 := le_trans hSsub Finset.sdiff_subset
      exact ⟨hSE, (feasibleCore_eq_iff_subset_sdiff_feasibleExts hX hSE).mpr ⟨hXS, hSsub⟩⟩
  rw [hfilt_eq, card_powerset_filter_subset (subset_ground_sdiff_feasibleExts hX)]
  have hexts_sub : feasibleExts 𝒜 X ⊆ antimatroidGround 𝒜 :=
    le_trans (Finset.filter_subset _ _) Finset.sdiff_subset
  have hsd := Finset.card_sdiff_add_card_eq_card hexts_sub
  have hexp_eq :
      (antimatroidGround 𝒜 \ feasibleExts 𝒜 X).card - X.card =
        (antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card := by
    omega
  rw [hexp_eq]

/-- **Edelman–Jamison Upper-Cone Dyadic Core-Measure Identity**:
For every feasible set `W ∈ 𝒜` of a finite antimatroid `𝒜` with ground set `E = antimatroidGround 𝒜`,
`∑ X ∈ 𝒜 with W ⊆ X, 2 ^ (|E| - |X| - |feasibleExts 𝒜 X|) = 2 ^ (|E| - |W|)`. -/
theorem sum_filter_two_pow_compl_feasibleExts_eq
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] {W : Finset α} (hW : W ∈ 𝒜) :
    ∑ X ∈ 𝒜.filter (fun X => W ⊆ X),
        2 ^ ((antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card) =
      2 ^ ((antimatroidGround 𝒜).card - W.card) := by
  let fiber : Finset α → Finset (Finset α) :=
    fun X => (antimatroidGround 𝒜).powerset.filter (fun S => feasibleCore 𝒜 S = X)
  have hpart :
      (𝒜.filter (fun X => W ⊆ X)).biUnion fiber =
        (antimatroidGround 𝒜).powerset.filter (fun S => W ⊆ S) := by
    ext S
    simp only [fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨X, ⟨_, hWX⟩, hSE, hcore⟩
      rw [← hcore] at hWX
      exact ⟨hSE, le_trans hWX (feasibleCore_subset 𝒜 S)⟩
    · rintro ⟨hSE, hWS⟩
      exact ⟨feasibleCore 𝒜 S,
        ⟨feasibleCore_mem S, subset_feasibleCore_of_mem hW hWS⟩, hSE, rfl⟩
  have hdisj :
      ((𝒜.filter (fun X => W ⊆ X)) : Set (Finset α)).PairwiseDisjoint fiber := by
    intro X _ Y _ hXY
    change Disjoint (fiber X) (fiber Y)
    rw [Finset.disjoint_left]
    intro S hSX hSY
    have h1 : feasibleCore 𝒜 S = X := (Finset.mem_filter.mp hSX).2
    have h2 : feasibleCore 𝒜 S = Y := (Finset.mem_filter.mp hSY).2
    exact hXY (h1.symm.trans h2)
  have hcard_rhs := card_powerset_filter_subset (subset_antimatroidGround_of_mem hW)
  rw [← hcard_rhs, ← hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl ?_
  intro X hX
  exact (card_filter_powerset_feasibleCore_eq (Finset.mem_filter.mp hX).1).symm

/-- Global Edelman–Jamison dyadic partition identity (`W = ∅`):
`∑ X ∈ 𝒜, 2 ^ (|E| - |X| - |feasibleExts 𝒜 X|) = 2 ^ |E|`. -/
theorem sum_two_pow_compl_feasibleExts_eq
    (𝒜 : Finset (Finset α)) [h𝒜 : IsAntimatroid 𝒜] :
    ∑ X ∈ 𝒜, 2 ^ ((antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card) =
      2 ^ (antimatroidGround 𝒜).card := by
  have h0 := sum_filter_two_pow_compl_feasibleExts_eq h𝒜.empty_mem
  have hfilt : 𝒜.filter (fun X => (∅ : Finset α) ⊆ X) = 𝒜 :=
    Finset.filter_true_of_mem (fun X _ => Finset.empty_subset X)
  simpa [hfilt] using h0

/-- Under the Edelman–Jamison core measure, every singleton atom `{a} ∈ 𝒜` has exact measure `1/2`
of `2 ^ |E|`. -/
theorem two_mul_sum_atom_two_pow_compl_feasibleExts_eq
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] {a : α} (ha : ({a} : Finset α) ∈ 𝒜) :
    2 * ∑ X ∈ 𝒜.filter (fun X => ({a} : Finset α) ⊆ X),
          2 ^ ((antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card) =
      2 ^ (antimatroidGround 𝒜).card := by
  rw [sum_filter_two_pow_compl_feasibleExts_eq ha]
  have hge1 : 1 ≤ (antimatroidGround 𝒜).card := by
    have hsub := subset_antimatroidGround_of_mem ha
    have hc := Finset.card_le_card hsub
    simpa using hc
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : (antimatroidGround 𝒜).card ≠ 0) with ⟨k, hk⟩
  simp [hk, pow_succ, Nat.mul_comm]

/-- Under the Edelman–Jamison core measure, every feasible set `W ∈ 𝒜` of cardinality `2 ≤ |W|`
has total upper-cone core weight at most `1/4` of `2 ^ |E|`. -/
theorem four_mul_sum_nonAtom_two_pow_compl_feasibleExts_le
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] {W : Finset α}
    (hW : W ∈ 𝒜) (hcard2 : 2 ≤ W.card) :
    4 * ∑ X ∈ 𝒜.filter (fun X => W ⊆ X),
          2 ^ ((antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card) ≤
      2 ^ (antimatroidGround 𝒜).card := by
  rw [sum_filter_two_pow_compl_feasibleExts_eq hW]
  have hW_le : W.card ≤ (antimatroidGround 𝒜).card :=
    Finset.card_le_card (subset_antimatroidGround_of_mem hW)
  have hexp_le : 2 + ((antimatroidGround 𝒜).card - W.card) ≤ (antimatroidGround 𝒜).card := by
    omega
  have h4 : 4 * 2 ^ ((antimatroidGround 𝒜).card - W.card) =
      2 ^ (2 + ((antimatroidGround 𝒜).card - W.card)) := by
    rw [pow_add]
    rfl
  rw [h4]
  exact Nat.pow_le_pow_right (by decide) hexp_le

/-- **Locked-Extension Defect Upper-Cone Bound**:
For every `W ∈ 𝒜`, the unweighted filter size plus the count of upper-cone sets carrying at least
one locked non-member (`|X| + |feasibleExts 𝒜 X| < |E|`) is bounded by `2 ^ (|E| - |W|)`. -/
theorem card_filter_add_locked_le_two_pow_sdiff
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] {W : Finset α} (hW : W ∈ 𝒜) :
    (𝒜.filter (fun X => W ⊆ X)).card +
        ((𝒜.filter (fun X => W ⊆ X)).filter
          (fun X => X.card + (feasibleExts 𝒜 X).card < (antimatroidGround 𝒜).card)).card ≤
      2 ^ ((antimatroidGround 𝒜).card - W.card) := by
  rw [← sum_filter_two_pow_compl_feasibleExts_eq hW]
  let U := 𝒜.filter (fun X => W ⊆ X)
  have hcard_U : U.card = ∑ _X ∈ U, (1 : ℕ) := by simp
  have hcard_L :
      (U.filter (fun X => X.card + (feasibleExts 𝒜 X).card < (antimatroidGround 𝒜).card)).card =
        ∑ X ∈ U,
          if X.card + (feasibleExts 𝒜 X).card < (antimatroidGround 𝒜).card then 1 else 0 :=
    card_filter_eq_sum_ite U _
  change U.card +
      (U.filter (fun X => X.card + (feasibleExts 𝒜 X).card < (antimatroidGround 𝒜).card)).card ≤
    ∑ X ∈ U, 2 ^ ((antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card)
  rw [hcard_U, hcard_L, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro X hXU
  split_ifs with hlt
  · have hpos : 1 ≤ (antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card := by omega
    calc
      1 + 1 = 2 ^ 1 := by decide
      _ ≤ 2 ^ ((antimatroidGround 𝒜).card - X.card - (feasibleExts 𝒜 X).card) :=
        Nat.pow_le_pow_right (by decide) hpos
  · exact Nat.one_le_two_pow

/-- **Ground-Rank & Locked-Extension Exact `1/2` Criterion**:
For any `Q : AntimatroidLattice 𝒜`, whenever
`2 ^ (|E| + 1 - |Q|) ≤ |𝒜| + 2 * |{X ∈ ↑Q : |X| + |feasibleExts 𝒜 X| < |E|}|`,
`Q` immediately satisfies `2 * (upperFilter Q).card ≤ 𝒜.card`. -/
theorem two_mul_card_upperFilter_le_of_two_pow_ground_sdiff_le
    {𝒜 : Finset (Finset α)} [IsAntimatroid 𝒜] (Q : AntimatroidLattice 𝒜)
    (hdense :
      2 ^ ((antimatroidGround 𝒜).card + 1 - Q.val.card) ≤
        𝒜.card +
          2 * (((𝒜.filter (fun X => Q.val ⊆ X)).filter
            (fun X => X.card + (feasibleExts 𝒜 X).card < (antimatroidGround 𝒜).card)).card)) :
    2 * (upperFilter Q).card ≤ 𝒜.card := by
  have hup_eq : (upperFilter Q).card = (𝒜.filter (fun X => Q.val ⊆ X)).card := by
    let g : AntimatroidLattice 𝒜 → Finset α := AntimatroidLattice.val
    have hg_inj : Set.InjOn g ((upperFilter Q) : Set _) :=
      fun _ _ _ _ h => AntimatroidLattice.ext h
    have hg_img : (upperFilter Q).image g = 𝒜.filter (fun X => Q.val ⊆ X) := by
      ext X
      simp only [g, Finset.mem_image, mem_upperFilter, antimatroid_le_iff, Finset.mem_filter]
      exact ⟨fun ⟨Z, hZ, hZX⟩ => hZX ▸ ⟨Z.property, hZ⟩,
        fun ⟨hX, hQX⟩ => ⟨⟨X, hX⟩, hQX, rfl⟩⟩
    rw [← hg_img, Finset.card_image_of_injOn hg_inj]
  have hQ_le : Q.val.card ≤ (antimatroidGround 𝒜).card :=
    Finset.card_le_card (subset_antimatroidGround_of_mem Q.property)
  have hpow :
      2 * 2 ^ ((antimatroidGround 𝒜).card - Q.val.card) =
        2 ^ ((antimatroidGround 𝒜).card + 1 - Q.val.card) := by
    have hexp :
        (antimatroidGround 𝒜).card + 1 - Q.val.card =
          ((antimatroidGround 𝒜).card - Q.val.card) + 1 := by omega
    rw [hexp, pow_succ, Nat.mul_comm]
  have hbd := card_filter_add_locked_le_two_pow_sdiff Q.property
  omega

end EdelmanJamisonCoreMeasure

end TruthMines.UnionClosed
