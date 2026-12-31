/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Ulam Matrices, Ulam's Stationary Splitting Theorem, and Ulam's Theorem on Ideals and Measures

This module formalizes Ulam's matrix construction (Ulam 1930) and its flagship applications to
stationary sets, ideals, and measures on successor cardinals:

- `ulamMatrix`: an **Ulam matrix** on `Set.Iio (Order.succ κ).ord` with rows indexed by
  `Set.Iio κ.ord` and columns indexed by `Set.Iio (Order.succ κ).ord` (Kunen, *Set Theory*,
  Chapter II, Theorem 6.11 and the discussion after Corollary 6.12), together with row/column
  pairwise disjointness (`ulamMatrix_disjoint_row`, `ulamMatrix_disjoint_col`), exact complement
  (`ulamMatrix_compl_iUnion`), cardinality bound (`ulamMatrix_compl_card_le`), and
  nonstationarity (`ulamMatrix_compl_not_isStationary`).
- `ulam_stationary_split`: **Ulam's Stationary Splitting Theorem** (Ulam 1930; Kunen, Chapter II,
  discussion after Corollary 6.12; cf. Jech, Chapter 8): every stationary subset of
  `Set.Iio (Order.succ κ).ord` (`ℵ₀ ≤ κ`) admits a family of `κ⁺` pairwise disjoint stationary
  subsets.
- `ContainsSingletons`, `IsCardinalComplete`, `IsCardinalSaturated`: completeness and saturation
  predicates directly on Mathlib's `Order.Ideal (Set α)` (with `Order.Ideal.IsProper` for
  properness; `IsCardinalComplete` is the ideal-side dual of Mathlib's `CardinalInterFilter`).
- `ulam_ideal_exists_disjoint_positive` and `ulam_ideal_not_saturated`: **Ulam's Theorem on
  Ideals** (Ulam 1930; Kunen, Chapter II, Theorem 6.11): on any type `α` of cardinality
  `Order.succ κ` (`ℵ₀ ≤ κ`), every proper `(Order.succ κ)`-complete ideal `I : Order.Ideal (Set α)`
  containing all singletons admits a family of `Order.succ κ` pairwise disjoint positive sets, and
  hence is not `(Order.succ κ)`-saturated.
- `ulam_no_two_valued_measure`, `ulam_no_real_measure`, and `ulam_no_measure_aleph_one`:
  **Ulam's Measure Corollaries** (Ulam 1930; Kunen, Chapter II, §6; Jech, Chapter 10): no
  non-trivial atomless `{0, 1}`-valued (binary additive on disjoint sets with `< κ⁺` closure of
  null sets) or finite real-valued `κ⁺`-additive measure exists on all subsets of `κ⁺`, and in
  particular no non-zero finite atomless `MeasureTheory.Measure` exists on `@MeasurableSpace.top α`
  when `#α = ℵ₁`.
-/

@[expose] public section

set_option autoImplicit false

universe u

open Cardinal Order Ordinal Set

namespace TruthMines.Core.SetTheory.PartitionCalculus

/-! ### Ulam Matrix Construction -/

/-- Chosen injection from each initial segment `Set.Iio η` (for `η < (Order.succ κ).ord`) into
`Set.Iio κ.ord`, used to build the Ulam matrix. -/
noncomputable def ulamRowEmb (κ : Cardinal.{u})
    (η : Set.Iio (Order.succ κ).ord) : Set.Iio η ↪ Set.Iio κ.ord := by
  have hη_card : η.1.card ≤ κ := Order.lt_succ_iff.1 (Cardinal.lt_ord.1 η.2)
  have hle : #(η.1.ToType) ≤ #(κ.ord.ToType) := by
    rw [Cardinal.mk_toType, Cardinal.mk_ord_toType]
    exact hη_card
  let emb₀ : η.1.ToType ↪ κ.ord.ToType := Classical.choice ((Cardinal.le_def _ _).1 hle)
  let isoη : Set.Iio η ≃o Set.Iio η.1 :=
    { toFun := fun ξ => ⟨ξ.1.1, ξ.2⟩
      invFun := fun x => ⟨⟨x.1, Set.mem_Iio.2 (LT.lt.trans x.2 η.2)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  exact (isoη.toEquiv.trans Ordinal.ToType.mk.toEquiv).toEmbedding.trans
    (emb₀.trans Ordinal.ToType.mk.symm.toEquiv.toEmbedding)

/-- **Ulam Matrix** on `Set.Iio (Order.succ κ).ord` (Ulam 1930; Kunen, Chapter II, Theorem 6.11 and the discussion after Corollary 6.12):
a `κ × κ⁺` matrix of subsets of `Set.Iio (Order.succ κ).ord` whose rows are pairwise disjoint
and whose column unions have bounded (cardinality `≤ κ`, hence nonstationary) complements. -/
noncomputable def ulamMatrix (κ : Cardinal.{u}) :
    Set.Iio κ.ord → Set.Iio (Order.succ κ).ord → Set (Set.Iio (Order.succ κ).ord) :=
  fun α ξ => {η | ∃ h : ξ < η, ulamRowEmb κ η ⟨ξ, h⟩ = α}

/-- Elements of the same row of an Ulam matrix are pairwise disjoint across columns. -/
theorem ulamMatrix_disjoint_row (κ : Cardinal.{u}) (α : Set.Iio κ.ord) :
    Pairwise (Function.onFun Disjoint (ulamMatrix κ α)) := by
  intro ξ₁ ξ₂ hne
  change Disjoint (ulamMatrix κ α ξ₁) (ulamMatrix κ α ξ₂)
  rw [Set.disjoint_left]
  rintro η ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
  have hsub := (ulamRowEmb κ η).injective (heq₁.trans heq₂.symm)
  exact hne (congrArg Subtype.val hsub)

/-- Elements of the same column of an Ulam matrix are pairwise disjoint across rows. -/
theorem ulamMatrix_disjoint_col (κ : Cardinal.{u}) (ξ : Set.Iio (Order.succ κ).ord) :
    Pairwise (Function.onFun Disjoint (fun α => ulamMatrix κ α ξ)) := by
  intro α₁ α₂ hne
  change Disjoint (ulamMatrix κ α₁ ξ) (ulamMatrix κ α₂ ξ)
  rw [Set.disjoint_left]
  rintro η ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
  exact hne (heq₁.symm.trans heq₂)

/-- The complement of each column union `⋃ α, ulamMatrix κ α ξ` is exactly the bounded initial
segment `Set.Iic ξ`. -/
theorem ulamMatrix_compl_iUnion (κ : Cardinal.{u}) (ξ : Set.Iio (Order.succ κ).ord) :
    (⋃ α : Set.Iio κ.ord, ulamMatrix κ α ξ)ᶜ = Set.Iic ξ := by
  ext η
  simp only [Set.mem_compl_iff, Set.mem_iUnion, ulamMatrix, Set.mem_ofPred_eq, Set.mem_Iic]
  constructor
  · intro h
    by_contra hnot
    have hlt : ξ < η := lt_of_not_ge hnot
    exact h ⟨ulamRowEmb κ η ⟨ξ, hlt⟩, hlt, rfl⟩
  · rintro hle ⟨_, hlt, _⟩
    exact hlt.not_ge hle

/-- In each column `ξ`, the complement `(⋃ α, ulamMatrix κ α ξ)ᶜ` has cardinality at most
`Cardinal.lift κ`. -/
theorem ulamMatrix_compl_card_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (ξ : Set.Iio (Order.succ κ).ord) :
    #(((⋃ α : Set.Iio κ.ord, ulamMatrix κ α ξ)ᶜ : Set (Set.Iio (Order.succ κ).ord))) ≤
      Cardinal.lift.{u + 1} κ := by
  rw [ulamMatrix_compl_iUnion]
  have hIic : Set.Iic ξ = insert ξ (Set.Iio ξ) := by
    ext η
    simp [le_iff_eq_or_lt]
  rw [hIic]
  have hIio_le : #(Set.Iio ξ) ≤ Cardinal.lift.{u + 1} κ := by
    have h1 : #(Set.Iio ξ) ≤ #(Set.Iio κ.ord) :=
      Cardinal.mk_le_of_injective (ulamRowEmb κ ξ).injective
    have h2 : #(Set.Iio κ.ord) = Cardinal.lift.{u + 1} κ := by simp
    exact h1.trans_eq h2
  have hlift_inf : ℵ₀ ≤ Cardinal.lift.{u + 1} κ := by
    simpa using Cardinal.lift_le.{u + 1}.2 hκ
  calc #(insert ξ (Set.Iio ξ) : Set (Set.Iio (Order.succ κ).ord))
      ≤ #(Set.Iio ξ) + 1 := Cardinal.mk_insert_le
    _ ≤ Cardinal.lift.{u + 1} κ + 1 := add_le_add hIio_le le_rfl
    _ = Cardinal.lift.{u + 1} κ :=
        Cardinal.add_eq_left hlift_inf (Cardinal.one_lt_aleph0.le.trans hlift_inf)

private lemma isClub_Ioi_Iio_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (ξ : Set.Iio (Order.succ κ).ord) :
    IsClub (Set.Ioi ξ) := by
  have hlim : IsSuccLimit (Order.succ κ).ord :=
    Cardinal.isSuccLimit_ord (hκ.trans (Order.le_succ κ))
  refine ⟨?_, ?_⟩
  · intro t ht ht₀ _ x hx
    obtain ⟨y, hy⟩ := ht₀
    exact (ht hy).trans_le (hx.1 hy)
  · intro x
    let m : Set.Iio (Order.succ κ).ord := max ξ x
    have hm_succ : m.1 + 1 < (Order.succ κ).ord := hlim.add_one_lt m.2
    let y : Set.Iio (Order.succ κ).ord := ⟨m.1 + 1, hm_succ⟩
    have hmy : m < y :=
      Subtype.mk_lt_mk.2 (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ m.1)
    exact ⟨y, (le_max_left ξ x).trans_lt hmy, (le_max_right ξ x).trans hmy.le⟩

/-- In each column `ξ`, the complement `(⋃ α, ulamMatrix κ α ξ)ᶜ` is nonstationary in
`Set.Iio (Order.succ κ).ord`. -/
theorem ulamMatrix_compl_not_isStationary {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (ξ : Set.Iio (Order.succ κ).ord) :
    ¬ IsStationary (⋃ α : Set.Iio κ.ord, ulamMatrix κ α ξ)ᶜ := by
  rw [ulamMatrix_compl_iUnion, not_isStationary_iff]
  refine ⟨Set.Ioi ξ, isClub_Ioi_Iio_ord hκ ξ, ?_⟩
  rw [Set.disjoint_left]
  intro η hle hgt
  exact (Set.mem_Ioi.1 hgt).not_ge (Set.mem_Iic.1 hle)

/-! ### Ulam's Stationary Splitting Theorem -/

/-- **Ulam's Stationary Splitting Theorem** (Ulam 1930; Kunen, *Set Theory*, Chapter II,
discussion after Corollary 6.12; cf. Jech, Chapter 8): for any infinite cardinal `κ`, every stationary subset `S` of
`Set.Iio (Order.succ κ).ord` admits a family of `κ⁺` pairwise disjoint stationary subsets. -/
theorem ulam_stationary_split {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {S : Set (Set.Iio (Order.succ κ).ord)} (hS : IsStationary S) :
    ∃ T : Set.Iio (Order.succ κ).ord → Set (Set.Iio (Order.succ κ).ord),
      (∀ ξ, T ξ ⊆ S) ∧ (∀ ξ, IsStationary (T ξ)) ∧ Pairwise (Function.onFun Disjoint T) := by
  let L := Set.Iio (Order.succ κ).ord
  let K := Set.Iio κ.ord
  have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  have hcof_L : Order.cof L = Cardinal.lift.{u + 1} (Order.succ κ) := by
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hreg.cof_ord]
  have hcof_L_ne : Order.cof L ≠ ℵ₀ := by
    rw [hcof_L]
    have hlt : (ℵ₀ : Cardinal.{u + 1}) < Cardinal.lift.{u + 1} (Order.succ κ) := by
      rw [← Cardinal.lift_aleph0.{u + 1, u}]
      exact Cardinal.lift_lt.2 (hκ.trans_lt (Order.lt_succ κ))
    exact hlt.ne'
  have hK_card : #K = Cardinal.lift.{u + 1} κ := by simp [K]
  have hL_card : #L = Cardinal.lift.{u + 1} (Order.succ κ) := by simp [L]
  have hK_lt_cof : #K < Order.cof L := by
    rw [hK_card, hcof_L, Cardinal.lift_lt]
    exact Order.lt_succ κ
  have hrow : ∀ ξ : L, ∃ α : K, IsStationary (S ∩ ulamMatrix κ α ξ) := by
    intro ξ
    have hunion : S = (S ∩ ⋃ α : K, ulamMatrix κ α ξ) ∪ (S ∩ (⋃ α : K, ulamMatrix κ α ξ)ᶜ) :=
      (Set.inter_union_compl S (⋃ α : K, ulamMatrix κ α ξ)).symm
    have hS_union : IsStationary (S ∩ ⋃ α : K, ulamMatrix κ α ξ) := by
      rw [hunion, isStationary_union_iff hcof_L_ne] at hS
      rcases hS with h1 | h2
      · exact h1
      · exact absurd (h2.mono Set.inter_subset_right) (ulamMatrix_compl_not_isStationary hκ ξ)
    have hS_iUnion : IsStationary (⋃ α : K, (S ∩ ulamMatrix κ α ξ)) := by
      rwa [← Set.inter_iUnion]
    have hK_lt_lift : Cardinal.lift.{u + 1} #K < Cardinal.lift.{u + 1} (Order.cof L) := by
      simpa using hK_lt_cof
    exact (isStationary_iUnion_iff hcof_L_ne hK_lt_lift).1 hS_iUnion
  choose row hrow_stat using hrow
  have hL_inf : (ℵ₀ : Cardinal.{u + 1}) ≤ #L := by
    rw [hL_card, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact Cardinal.lift_le.2 (hκ.trans (Order.le_succ κ))
  have hK_lt_L_cof : #K < (#L).ord.cof := by
    rw [hL_card, hreg.lift.cof_ord, hK_card, Cardinal.lift_lt]
    exact Order.lt_succ κ
  obtain ⟨α₀, hW_card⟩ := Cardinal.infinite_pigeonhole row hL_inf hK_lt_L_cof
  obtain ⟨e⟩ := Cardinal.eq.1 hW_card.symm
  refine ⟨fun ζ => S ∩ ulamMatrix κ α₀ (e ζ).1, ?_, ?_, ?_⟩
  · intro ζ
    exact Set.inter_subset_left
  · intro ζ
    have hmem : row (e ζ).1 = α₀ := (e ζ).2
    have h := hrow_stat (e ζ).1
    rwa [hmem] at h
  · intro ζ₁ ζ₂ hne
    have hne' : (e ζ₁).1 ≠ (e ζ₂).1 := fun h => hne (e.injective (Subtype.ext h))
    exact (ulamMatrix_disjoint_row κ α₀ hne').mono Set.inter_subset_right Set.inter_subset_right

/-! ### Set Ideals (`Order.Ideal (Set α)`) and Ulam's Theorem on Ideals (Kunen, Ch. II, Thm. 6.11) -/

/-- A set ideal `I : Order.Ideal (Set α)` contains all singletons (i.e., is nonprincipal when
proper and complete). -/
def ContainsSingletons {α : Type u} (I : Order.Ideal (Set α)) : Prop :=
  ∀ x : α, {x} ∈ I

/-- A set ideal `I : Order.Ideal (Set α)` is **`lam`-complete** if every union of strictly fewer
than `lam` members of `I` belongs to `I` (Jech, Chapter 7; Kunen, Chapter II, §6). This is the
ideal-side dual of Mathlib's `CardinalInterFilter` (`Mathlib.Order.Filter.CardinalInter`). -/
def IsCardinalComplete {α : Type u} (I : Order.Ideal (Set α)) (lam : Cardinal.{u}) : Prop :=
  ∀ ℱ : Set (Set α), (∀ A ∈ ℱ, A ∈ I) → #ℱ < lam → ⋃₀ ℱ ∈ I

/-- A set ideal `I : Order.Ideal (Set α)` is **`μ`-saturated** if every family of `I`-positive sets
whose pairwise intersections belong to `I` has cardinality strictly less than `μ` (Kunen,
Chapter II, §6; Jech, Chapter 10). -/
def IsCardinalSaturated {α : Type u} (I : Order.Ideal (Set α)) (μ : Cardinal.{u}) : Prop :=
  ∀ 𝒜 : Set (Set α), (∀ A ∈ 𝒜, A ∉ I) →
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → A ∩ B ∈ I) → #𝒜 < μ

theorem mem_ideal_of_card_lt {α : Type u} {I : Order.Ideal (Set α)} {lam : Cardinal.{u}}
    (hsing : ContainsSingletons I) (hcomp : IsCardinalComplete I lam)
    {E : Set α} (hE : #E < lam) : E ∈ I := by
  let ℱ : Set (Set α) := (fun x : α => ({x} : Set α)) '' E
  have hℱ_sub : ∀ A ∈ ℱ, A ∈ I := by
    rintro _ ⟨x, _, rfl⟩
    exact hsing x
  have hℱ_card : #ℱ < lam := (Cardinal.mk_image_le).trans_lt hE
  have hU : ⋃₀ ℱ = E := by
    ext x
    simp [ℱ]
  rw [← hU]
  exact hcomp ℱ hℱ_sub hℱ_card

theorem iUnion_mem_ideal {α ι : Type u} {I : Order.Ideal (Set α)} {lam : Cardinal.{u}}
    (hcomp : IsCardinalComplete I lam) {f : ι → Set α} (hf : ∀ i, f i ∈ I) (hι : #ι < lam) :
    (⋃ i, f i) ∈ I := by
  rw [← Set.sUnion_range]
  exact hcomp (Set.range f) (by rintro _ ⟨i, rfl⟩; exact hf i) (Cardinal.mk_range_le.trans_lt hι)

/-- **Ulam's Theorem on Ideals (Disjoint Positive Family Form)** (Ulam 1930; Kunen, Chapter II,
Theorem 6.11): on any type `α` of cardinality `Order.succ κ` (`ℵ₀ ≤ κ`), every proper
`(Order.succ κ)`-complete ideal `I : Order.Ideal (Set α)` containing all singletons admits an
`α`-indexed (hence `κ⁺`-sized) family of pairwise disjoint `I`-positive subsets. -/
theorem ulam_ideal_exists_disjoint_positive {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hα : #α = Order.succ κ) (I : Order.Ideal (Set α))
    (hproper : I.IsProper) (hsing : ContainsSingletons I)
    (hcomp : IsCardinalComplete I (Order.succ κ)) :
    ∃ T : α → Set α, (∀ i, T i ∉ I) ∧ Pairwise (Function.onFun Disjoint T) := by
  have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  have hα_toType : #α = #((Order.succ κ).ord.ToType) := by
    rw [hα, Cardinal.mk_ord_toType]
  obtain ⟨eα⟩ := Cardinal.eq.1 hα_toType
  let eL : α ≃ Set.Iio (Order.succ κ).ord := eα.trans Ordinal.ToType.mk.symm.toEquiv
  let eK : κ.ord.ToType ≃ Set.Iio κ.ord := Ordinal.ToType.mk.symm.toEquiv
  let M : κ.ord.ToType → α → Set α := fun β x => eL ⁻¹' ulamMatrix κ (eK β) (eL x)
  have hM_disj_row : ∀ β : κ.ord.ToType, Pairwise (Function.onFun Disjoint (M β)) := by
    intro β x₁ x₂ hne
    have hne' : eL x₁ ≠ eL x₂ := fun h => hne (eL.injective h)
    exact (ulamMatrix_disjoint_row κ (eK β) hne').preimage eL
  have hM_compl_mem : ∀ x : α, (⋃ β : κ.ord.ToType, M β x)ᶜ ∈ I := by
    intro x
    let S₁ : Set α := (⋃ β : κ.ord.ToType, M β x)ᶜ
    let S₂ : Set (Set.Iio (Order.succ κ).ord) := (⋃ γ : Set.Iio κ.ord, ulamMatrix κ γ (eL x))ᶜ
    have hpre : S₁ = eL ⁻¹' S₂ := by
      ext y
      simp only [S₁, S₂, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, M]
      constructor
      · intro h ⟨γ, hγ⟩
        exact h ⟨eK.symm γ, by simpa using hγ⟩
      · intro h ⟨β, hβ⟩
        exact h ⟨eK β, hβ⟩
    have hcard : #S₁ < Order.succ κ := by
      rw [Order.lt_succ_iff]
      have h1 : Cardinal.lift.{u + 1} #S₁ = #S₂ := by
        rw [hpre]
        let eqvPre : (eL ⁻¹' S₂ : Set α) ≃ S₂ :=
          { toFun := fun y => ⟨eL y.1, y.2⟩
            invFun := fun z => ⟨eL.symm z.1, by simp⟩
            left_inv := fun y => by ext; simp
            right_inv := fun z => by ext; simp }
        rw [← Cardinal.mk_uLift]
        exact Cardinal.mk_congr (Equiv.ulift.trans eqvPre)
      rw [← Cardinal.lift_le.{u + 1}, h1]
      exact ulamMatrix_compl_card_le hκ (eL x)
    exact mem_ideal_of_card_lt hsing hcomp hcard
  have hrow : ∀ x : α, ∃ β : κ.ord.ToType, M β x ∉ I := by
    intro x
    by_contra h
    push Not at h
    have hU_mem : (⋃ β : κ.ord.ToType, M β x) ∈ I :=
      iUnion_mem_ideal hcomp h (by rw [Cardinal.mk_ord_toType]; exact Order.lt_succ κ)
    have huniv : (⊤ : Set α) ∈ I := by
      change Set.univ ∈ I
      rw [← Set.union_compl_self (⋃ β : κ.ord.ToType, M β x)]
      exact Order.Ideal.sup_mem hU_mem (hM_compl_mem x)
    exact (Order.Ideal.isProper_iff_top_notMem.1 hproper) huniv
  choose row hrow_pos using hrow
  have hα_inf : ℵ₀ ≤ #α := by
    rw [hα]
    exact hκ.trans (Order.le_succ κ)
  have hK_lt_cof : #(κ.ord.ToType) < (#α).ord.cof := by
    rw [hα, hreg.cof_ord, Cardinal.mk_ord_toType]
    exact Order.lt_succ κ
  obtain ⟨β₀, hW_card⟩ := Cardinal.infinite_pigeonhole row hα_inf hK_lt_cof
  obtain ⟨eW⟩ := Cardinal.eq.1 hW_card.symm
  refine ⟨fun i => M β₀ (eW i).1, ?_, ?_⟩
  · intro i
    have hmem : row (eW i).1 = β₀ := (eW i).2
    have h := hrow_pos (eW i).1
    rwa [hmem] at h
  · intro i₁ i₂ hne
    exact hM_disj_row β₀ (fun h => hne (eW.injective (Subtype.ext h)))

/-- **Ulam's Theorem on Ideals** (Ulam 1930; Kunen, *Set Theory*, Chapter II, Theorem 6.11): on any
type `α` of cardinality `Order.succ κ` (`ℵ₀ ≤ κ`), no proper `(Order.succ κ)`-complete ideal
`I : Order.Ideal (Set α)` containing all singletons is `(Order.succ κ)`-saturated. -/
theorem ulam_ideal_not_saturated {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hα : #α = Order.succ κ) (I : Order.Ideal (Set α))
    (hproper : I.IsProper) (hsing : ContainsSingletons I)
    (hcomp : IsCardinalComplete I (Order.succ κ)) :
    ¬ IsCardinalSaturated I (Order.succ κ) := by
  intro hsat
  obtain ⟨T, hT_pos, hT_disj⟩ :=
    ulam_ideal_exists_disjoint_positive hκ hα I hproper hsing hcomp
  have hT_inj : Function.Injective T := by
    intro i₁ i₂ h12
    by_contra hne
    have hdisj := hT_disj hne
    have hempty : T i₁ = ∅ := by
      rw [← Set.inter_self (T i₁), h12]
      have : T i₁ ∩ T i₂ = ∅ := Set.disjoint_iff_inter_eq_empty.1 hdisj
      rwa [h12] at this
    exact hT_pos i₁ (hempty ▸ Order.Ideal.bot_mem I)
  have hlt := hsat (Set.range T)
    (by rintro _ ⟨i, rfl⟩; exact hT_pos i)
    (by
      rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
      have hne' : i₁ ≠ i₂ := fun h => hne (congrArg T h)
      rw [Set.disjoint_iff_inter_eq_empty.1 (hT_disj hne')]
      exact Order.Ideal.bot_mem I)
  rw [Cardinal.mk_range_eq T hT_inj, hα] at hlt
  exact lt_irrefl _ hlt

/-! ### Ulam's Measure Corollaries -/

/-- **Ulam's Corollary for Two-Valued Measures** (Ulam 1930; Kunen, Chapter II, §6; Jech,
Chapter 10): on any type `α` of cardinality `Order.succ κ` (`ℵ₀ ≤ κ`), there is no non-trivial
`{0, 1}`-valued set function on all subsets of `α` that vanishes on singletons, is binary additive
on disjoint sets (`hadd_bin`), and closes null sets under unions of cardinality `< κ⁺`
(`hadd_null`). -/
theorem ulam_no_two_valued_measure {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hα : #α = Order.succ κ) (μ : Set α → ℕ)
    (htwo : ∀ s, μ s = 0 ∨ μ s = 1)
    (huniv : μ Set.univ = 1)
    (hatomless : ∀ x : α, μ {x} = 0)
    (hadd_bin : ∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t)
    (hadd_null : ∀ ℱ : Set (Set α), #ℱ < Order.succ κ → (∀ A ∈ ℱ, μ A = 0) → μ (⋃₀ ℱ) = 0) :
    False := by
  have hempty : μ ∅ = 0 := by
    have h := hadd_bin ∅ ∅ (Set.disjoint_empty ∅)
    simp at h
    exact h
  have hmono : ∀ {s t : Set α}, s ⊆ t → μ s ≤ μ t := by
    intro s t hst
    have h := hadd_bin s (t \ s) disjoint_sdiff_self_right
    rw [Set.union_sdiff_cancel hst] at h
    omega
  let I : Order.Ideal (Set α) :=
    { carrier := {s | μ s = 0}
      lower' := fun _ _ hst ht => Nat.eq_zero_of_le_zero ((hmono hst).trans ht.le)
      nonempty' := ⟨∅, hempty⟩
      directed' := fun s hs t ht => by
        have hts : μ (t \ s) = 0 := Nat.eq_zero_of_le_zero ((hmono Set.sdiff_subset).trans ht.le)
        have h := hadd_bin s (t \ s) disjoint_sdiff_self_right
        rw [Set.union_sdiff_self] at h
        change μ s = 0 at hs
        refine ⟨s ∪ t, ?_, Set.subset_union_left, Set.subset_union_right⟩
        change μ (s ∪ t) = 0
        omega }
  have hproper : I.IsProper :=
    Order.Ideal.isProper_iff_top_notMem.2 (by change μ Set.univ ≠ 0; omega)
  have hsing : ContainsSingletons I := hatomless
  have hcomp : IsCardinalComplete I (Order.succ κ) := fun ℱ hℱ hcard => hadd_null ℱ hcard hℱ
  obtain ⟨T, hT_pos, hT_disj⟩ :=
    ulam_ideal_exists_disjoint_positive hκ hα I hproper hsing hcomp
  have hne : ∃ i₁ i₂ : α, i₁ ≠ i₂ := by
    have h2 : (2 : Cardinal.{u}) ≤ #α := by
      rw [hα]
      exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans (hκ.trans (Order.le_succ κ))
    by_contra h
    push Not at h
    have hle1 : #α ≤ 1 := Cardinal.le_one_iff_subsingleton.2 ⟨h⟩
    exact (by norm_num : (1 : Cardinal.{u}) < 2).not_ge (h2.trans hle1)
  obtain ⟨i₁, i₂, hne12⟩ := hne
  have h1 : μ (T i₁) = 1 := (htwo (T i₁)).resolve_left (hT_pos i₁)
  have h2 : μ (T i₂) = 1 := (htwo (T i₂)).resolve_left (hT_pos i₂)
  have hsum : μ (T i₁ ∪ T i₂) = 2 := by
    rw [hadd_bin _ _ (hT_disj hne12), h1, h2]
  rcases htwo (T i₁ ∪ T i₂) with h0 | h1' <;> omega

/-- **Ulam's Theorem for Real-Valued Measures** (Ulam 1930; Jech, Chapter 10): on any type `α` of
cardinality `Order.succ κ` (`ℵ₀ ≤ κ`), there is no non-trivial finite `κ⁺`-additive real-valued
measure defined on all subsets of `α` that vanishes on singletons. -/
theorem ulam_no_real_measure {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hα : #α = Order.succ κ) (μ : Set α → ℝ)
    (hnonneg : ∀ s, 0 ≤ μ s)
    (hempty : μ ∅ = 0)
    (hpos : 0 < μ Set.univ)
    (hatomless : ∀ x : α, μ {x} = 0)
    (hadd : ∀ (ι : Type u), #ι ≤ κ → ∀ (f : ι → Set α), Pairwise (Function.onFun Disjoint f) →
      HasSum (fun i => μ (f i)) (μ (⋃ i, f i))) :
    False := by
  have hadd_bin : ∀ s t : Set α, Disjoint s t → μ (s ∪ t) = μ s + μ t := by
    intro s t hdisj
    let f : ULift.{u} Bool → Set α := fun b => if b.down then s else t
    have hcard_bool : #(ULift.{u} Bool) ≤ κ := by
      rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_bool, Cardinal.lift_natCast]
      exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hκ
    have hf_disj : Pairwise (Function.onFun Disjoint f) := by
      intro b₁ b₂ hne
      cases b₁ with | up x₁ =>
      cases b₂ with | up x₂ =>
      cases x₁ <;> cases x₂
      · exact (hne rfl).elim
      · exact hdisj.symm
      · exact hdisj
      · exact (hne rfl).elim
    have hsum := hadd (ULift.{u} Bool) hcard_bool f hf_disj
    have hfin : HasSum (fun b : ULift.{u} Bool => μ (f b)) (∑ b : ULift.{u} Bool, μ (f b)) :=
      hasSum_fintype _
    have heq := hsum.unique hfin
    have hunion : (⋃ b : ULift.{u} Bool, f b) = s ∪ t := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, f]
      constructor
      · rintro ⟨⟨b⟩, hb⟩
        cases b <;> simp_all
      · rintro (hs | ht)
        · exact ⟨ULift.up true, by simpa using hs⟩
        · exact ⟨ULift.up false, by simpa using ht⟩
    rw [hunion] at heq
    have hsum_val : (∑ b : ULift.{u} Bool, μ (f b)) = μ s + μ t := by
      rw [Fintype.sum_equiv Equiv.ulift (fun b => μ (f b)) (fun b => μ (if b then s else t))
        (fun b => by cases b; rfl)]
      simp
    exact heq.trans hsum_val
  have hmono : ∀ {s t : Set α}, s ⊆ t → μ s ≤ μ t := by
    intro s t hst
    have h := hadd_bin s (t \ s) disjoint_sdiff_self_right
    rw [Set.union_sdiff_cancel hst] at h
    linarith [hnonneg (t \ s)]
  let I : Order.Ideal (Set α) :=
    { carrier := {s | μ s = 0}
      lower' := fun _ _ hst ht => le_antisymm ((hmono hst).trans ht.le) (hnonneg _)
      nonempty' := ⟨∅, hempty⟩
      directed' := fun s hs t ht => by
        have hts : μ (t \ s) = 0 :=
          le_antisymm ((hmono Set.sdiff_subset).trans ht.le) (hnonneg _)
        have h := hadd_bin s (t \ s) disjoint_sdiff_self_right
        rw [Set.union_sdiff_self] at h
        change μ s = 0 at hs
        refine ⟨s ∪ t, ?_, Set.subset_union_left, Set.subset_union_right⟩
        change μ (s ∪ t) = 0
        linarith }
  have hproper : I.IsProper :=
    Order.Ideal.isProper_iff_top_notMem.2 (by change μ Set.univ ≠ 0; exact hpos.ne')
  have hcomp : IsCardinalComplete I (Order.succ κ) := by
    intro ℱ hℱ hcard
    have hℱ_le : #ℱ ≤ κ := Order.lt_succ_iff.1 hcard
    let J := (#ℱ).ord.ToType
    have hJ_card : #J = #ℱ := Cardinal.mk_ord_toType (#ℱ)
    obtain ⟨eJ⟩ := Cardinal.eq.1 hJ_card
    let E : J → Set α := fun j => (eJ j).1
    let F : J → Set α := fun j => E j \ ⋃ k : Set.Iio j, E k.1
    have hF_disj : Pairwise (Function.onFun Disjoint F) := by
      intro j₁ j₂ hne
      change Disjoint (F j₁) (F j₂)
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx₂.2 (Set.mem_iUnion.2 ⟨⟨j₁, hlt⟩, hx₁.1⟩)
      · exact hx₁.2 (Set.mem_iUnion.2 ⟨⟨j₂, hgt⟩, hx₂.1⟩)
    have hF_union : (⋃ j : J, F j) = ⋃₀ ℱ := by
      ext x
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hx⟩
        exact Set.mem_sUnion.2 ⟨E j, (eJ j).2, hx.1⟩
      · intro hx
        obtain ⟨A, hAℱ, hxA⟩ := Set.mem_sUnion.1 hx
        have hex : ({j : J | x ∈ E j}).Nonempty :=
          ⟨eJ.symm ⟨A, hAℱ⟩, by simpa [E] using hxA⟩
        let j₀ := WellFounded.min wellFounded_lt {j : J | x ∈ E j} hex
        have hj₀ : x ∈ E j₀ := WellFounded.min_mem wellFounded_lt {j : J | x ∈ E j} hex
        refine Set.mem_iUnion.2 ⟨j₀, hj₀, ?_⟩
        intro hprev
        obtain ⟨⟨k, hkj⟩, hxk⟩ := Set.mem_iUnion.1 hprev
        exact WellFounded.not_lt_min wellFounded_lt {j : J | x ∈ E j} hxk hkj
    have hF_zero : ∀ j : J, μ (F j) = 0 := by
      intro j
      have hEj : μ (E j) = 0 := hℱ (E j) (eJ j).2
      exact le_antisymm ((hmono Set.sdiff_subset).trans hEj.le) (hnonneg _)
    have hsum := hadd J (hJ_card.le.trans hℱ_le) F hF_disj
    have hzero : HasSum (fun j : J => μ (F j)) 0 := by
      simp [hF_zero]
    change μ (⋃₀ ℱ) = 0
    rw [← hF_union]
    exact hsum.unique hzero
  obtain ⟨T, hT_pos, hT_disj⟩ :=
    ulam_ideal_exists_disjoint_positive hκ hα I hproper hatomless hcomp
  have hT_gt : ∀ i : α, 0 < μ (T i) := fun i =>
    lt_of_le_of_ne (hnonneg (T i)) (Ne.symm (hT_pos i))
  have hnat : ∀ i : α, ∃ n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ≤ μ (T i) := by
    intro i
    obtain ⟨n, hn⟩ := exists_nat_gt (μ (T i))⁻¹
    refine ⟨n, ?_⟩
    have hpos_i : 0 < μ (T i) := hT_gt i
    have hlt : (μ (T i))⁻¹ < (n + 1 : ℝ) := hn.trans (by linarith)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    calc (1 : ℝ) = μ (T i) * (μ (T i))⁻¹ := (mul_inv_cancel₀ hpos_i.ne').symm
      _ ≤ μ (T i) * (n + 1 : ℝ) := mul_le_mul_of_nonneg_left hlt.le hpos_i.le
  choose idx hidx using hnat
  have hα_ge : ℵ₁ ≤ #α := by
    rw [hα, ← Cardinal.succ_aleph0]
    exact Order.succ_le_succ hκ
  have hnat_lt : #(ULift.{u} ℕ) < (ℵ₁ : Cardinal.{u}).ord.cof := by
    rw [Cardinal.isRegular_aleph_one.cof_ord, Cardinal.mk_uLift, Cardinal.mk_denumerable,
      Cardinal.lift_aleph0]
    exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨⟨n⟩, hfib⟩ :=
    Cardinal.infinite_pigeonhole_card (fun i : α => ULift.up.{u} (idx i)) ℵ₁
      hα_ge Cardinal.aleph0_lt_aleph_one.le hnat_lt
  let S : Set α := {i : α | idx i = n}
  have hS_inf : S.Infinite := by
    have heq : #S = #((fun i : α => ULift.up.{u} (idx i)) ⁻¹' {ULift.up n}) := by
      refine Cardinal.mk_congr
        { toFun := fun x => ⟨x.1, congrArg ULift.up x.2⟩
          invFun := fun x => ⟨x.1, congrArg ULift.down x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hS_ge : ℵ₀ ≤ #S := Cardinal.aleph0_lt_aleph_one.le.trans (hfib.trans_eq heq.symm)
    exact Set.infinite_coe_iff.1 (Cardinal.infinite_iff.2 hS_ge)
  obtain ⟨M, hM⟩ := exists_nat_gt ((n + 1 : ℝ) * μ Set.univ)
  obtain ⟨F, hFS, hFcard⟩ := hS_inf.exists_subset_card_eq M
  have hF_card_le : #(ULift.{u} F) ≤ κ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_coe, hFcard, Cardinal.lift_natCast]
    exact (Cardinal.natCast_lt_aleph0 (n := M)).le.trans hκ
  have hF_disj : Pairwise (Function.onFun Disjoint (fun i : ULift.{u} F => T i.down.1)) := by
    intro i₁ i₂ hne
    exact hT_disj fun h => hne (ULift.ext (Subtype.ext h))
  have hsum := hadd (ULift.{u} F) hF_card_le (fun i : ULift.{u} F => T i.down.1) hF_disj
  have hfin : HasSum (fun i : ULift.{u} F => μ (T i.down.1))
      (∑ i : ULift.{u} F, μ (T i.down.1)) := hasSum_fintype _
  have heq := hsum.unique hfin
  have hsum_val : (∑ i : ULift.{u} F, μ (T i.down.1)) = ∑ i ∈ F, μ (T i) := by
    rw [Fintype.sum_equiv Equiv.ulift (fun i => μ (T i.down.1)) (fun i : F => μ (T i.1))
      (fun i => by cases i; rfl)]
    exact Finset.sum_coe_sort F (fun i => μ (T i))
  have hlower : (M : ℝ) * ((1 : ℝ) / (n + 1 : ℝ)) ≤ ∑ i ∈ F, μ (T i) := by
    calc (M : ℝ) * ((1 : ℝ) / (n + 1 : ℝ))
        = ∑ _i ∈ F, ((1 : ℝ) / (n + 1 : ℝ)) := by
            rw [Finset.sum_const, hFcard, _root_.nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, μ (T i) := Finset.sum_le_sum fun i hi => by
          have hmem : idx i = n := hFS hi
          rw [← hmem]
          exact hidx i
  have hupper : μ (⋃ i : ULift.{u} F, T i.down.1) ≤ μ Set.univ := hmono (Set.subset_univ _)
  have hchain : (M : ℝ) / (n + 1 : ℝ) ≤ μ Set.univ := by
    calc (M : ℝ) / (n + 1 : ℝ)
        = (M : ℝ) * ((1 : ℝ) / (n + 1 : ℝ)) := by ring
      _ ≤ ∑ i ∈ F, μ (T i) := hlower
      _ = μ (⋃ i : ULift.{u} F, T i.down.1) := (heq.trans hsum_val).symm
      _ ≤ μ Set.univ := hupper
  have hlt : μ Set.univ < (M : ℝ) / (n + 1 : ℝ) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    linarith
  linarith

/-- **Ulam's Measure Theorem on `ℵ₁` for Mathlib Measures**: on any type `α` of cardinality `ℵ₁`
equipped with the discrete (power-set) measurable space `MeasurableSpace.top`, there is no
non-zero finite measure that vanishes on all singletons. -/
theorem ulam_no_measure_aleph_one {α : Type u} (hα : #α = ℵ₁)
    (μ : @MeasureTheory.Measure α ⊤)
    (hfin : μ Set.univ ≠ ⊤)
    (hpos : μ Set.univ ≠ 0)
    (hatomless : ∀ x : α, μ {x} = 0) :
    False := by
  let _ : MeasurableSpace α := ⊤
  have hmeas : ∀ s : Set α, MeasurableSet s := fun _ => trivial
  have hne_top : ∀ s : Set α, μ s ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono (Set.subset_univ s))
  have hα' : #α = Order.succ ℵ₀ := by rwa [Cardinal.succ_aleph0]
  refine ulam_no_real_measure (le_rfl : ℵ₀ ≤ (ℵ₀ : Cardinal.{u})) hα' (fun s => (μ s).toReal)
    (fun s => ENNReal.toReal_nonneg)
    (by simp)
    (ENNReal.toReal_pos hpos hfin)
    (fun x => by simp [hatomless x])
    ?_
  intro ι hι f hf_disj
  have : Countable ι := Cardinal.mk_le_aleph0_iff.1 hι
  have htsum : μ (⋃ i, f i) = ∑' i, μ (f i) :=
    MeasureTheory.measure_iUnion hf_disj (fun i => hmeas (f i))
  have hsummable : Summable (fun i => (μ (f i)).toReal) := by
    refine ENNReal.summable_toReal ?_
    rw [← htsum]
    exact hne_top _
  have heq : (μ (⋃ i, f i)).toReal = ∑' i, (μ (f i)).toReal := by
    rw [htsum, ENNReal.tsum_toReal_eq (fun i => hne_top (f i))]
  rw [heq]
  exact hsummable.hasSum

end TruthMines.Core.SetTheory.PartitionCalculus
