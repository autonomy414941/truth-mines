import TruthMines.Core.ChvatalHanson
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper and Lower Bounds for Rank-3 Sunflower-Free Families

Let `f(3, r)` denote the maximum cardinality of a `3`-uniform family of finite sets containing no
`r`-sunflower (that is, no `r` distinct triples whose pairwise intersections all equal a common
core `C`, where `C` may have size `0`, `1`, or `2`).

This module formalizes:
1. The exact three-obstruction characterization of `3`-uniform `(D + 1)`-sunflower-free families
   (`D = r - 1 ≥ 1`) in terms of global matching number `≤ D`, link matching numbers `≤ D`, and
   pair degrees `≤ D`.
2. Lower-bound constructions:
   - `five_petal_witness_exists`: an explicit `86`-triple `5`-sunflower-free family on `Fin 22`
     (`f(3, 5) ≥ 86`).
   - `even_degree_sunflower_free_lower_bound`: for every even `D = 2 * k ≥ 2` (`r = 2 * k + 1`),
     the signed-tournament triple design plus `D - ⌊(2D + 2)/3⌋` disjoint double-clique apex stars,
     giving `(D * (D + 1) * (2 * D + 1)) / 3 + (D - (2 * D + 2) / 3) * (D * (D + 1))` triples.
   - `seven_petal_witness_exists`: specialization at `D = 6` (`r = 7`) giving `266` triples on
     `Fin 44` (`f(3, 7) ≥ 266`).
3. Upper bounds for all `D = r - 1 ≥ 4` on arbitrary ground types `[DecidableEq α]`:
   - Closed-neighborhood bound `|N(T)| ≤ B(D) = ⌊(3h + 3g - 1) / 2⌋` via Chvátal–Hanson.
   - Intersecting `3`-uniform bound `|P| ≤ h(D)` and `1`-star structure whenever `|P| > 4D`.
   - Anchor-cover double-counting and simultaneous `1`- or `2`-center deletion exchanges.
   - `sunflower_free_triples_upper_bound`, yielding `f(3, 5) ≤ 132`, `f(3, 6) ≤ 232`, and
     `f(3, 7) ≤ 417`.
-/

set_option autoImplicit false

namespace TruthMines.SunflowerBounds

open scoped BigOperators
open TruthMines.Core.ChvatalHanson

/-! ## Section 1: Core Definitions and Three-Obstruction Characterization -/

/-- A family `F` of finite sets is `3`-uniform if every member has cardinality `3`. -/
def IsThreeUniform {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∀ T ∈ F, T.card = 3

/-- A family `S` of finite sets is a sunflower (or `Δ`-system) if there exists a core `C`
such that every two distinct members of `S` intersect in `C`. -/
def IsSunflower {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ C : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C

/-- A family `F` is `r`-sunflower-free if it contains no `r`-element subfamily forming a
sunflower. -/
def IsSunflowerFree {α : Type*} [DecidableEq α] (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ S ⊆ F, S.card = r → ¬ IsSunflower S

/-- A family `M` of finite sets is a matching if its members are pairwise disjoint. -/
def IsSetMatching {α : Type*} (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id

/-- The link `2`-graph of a vertex `x` in `F`: `{T \ {x} : T ∈ F, x ∈ T}`. -/
def linkGraph {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (F.filter (fun T => x ∈ T)).image (fun T => T.erase x)

/-- Number of members of `F` containing both `x` and `y`. -/
def pairDegree {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x y : α) : ℕ :=
  (F.filter (fun T => x ∈ T ∧ y ∈ T)).card

/-- Number of members of `F` containing `x`. -/
def vertexDegree {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (fun T => x ∈ T)).card

lemma isSetMatching_subset {α : Type*} {M₁ M₂ : Finset (Finset α)}
    (hsub : M₁ ⊆ M₂) (hM : IsSetMatching M₂) : IsSetMatching M₁ :=
  hM.subset (Finset.coe_subset.mpr hsub)

lemma linkGraph_card_eq_vertexDegree {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (x : α) :
    (linkGraph F x).card = vertexDegree F x := by
  dsimp [linkGraph, vertexDegree]
  refine Finset.card_image_of_injOn ?_
  intro T₁ h₁ T₂ h₂ hEq
  dsimp at hEq
  have hx₁ : x ∈ T₁ := (Finset.mem_filter.mp h₁).2
  have hx₂ : x ∈ T₂ := (Finset.mem_filter.mp h₂).2
  rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, hEq]

lemma linkGraph_mem_card {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (h3 : IsThreeUniform F) (x : α) {e : Finset α} (he : e ∈ linkGraph F x) :
    e.card = 2 := by
  rcases Finset.mem_image.mp he with ⟨T, hTf, rfl⟩
  rcases Finset.mem_filter.mp hTf with ⟨hTF, hxT⟩
  rw [Finset.card_erase_of_mem hxT, h3 T hTF]

lemma not_mem_of_mem_linkGraph {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x : α} {e : Finset α} (he : e ∈ linkGraph F x) : x ∉ e := by
  rcases Finset.mem_image.mp he with ⟨T, _, rfl⟩
  exact Finset.notMem_erase x T

/-- Exact three-obstruction characterization of `3`-uniform `(D + 1)`-sunflower-free families
for `D ≥ 1` (excluding cores of size `0`, `1`, and `2` respectively). -/
theorem isSunflowerFree_iff_three_obstructions {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 1 ≤ D) {F : Finset (Finset α)} (h3 : IsThreeUniform F) :
    IsSunflowerFree (D + 1) F ↔
      (∀ M ⊆ F, IsSetMatching M → M.card ≤ D) ∧
      (∀ x : α, ∀ M ⊆ linkGraph F x, IsSetMatching M → M.card ≤ D) ∧
      (∀ x y : α, x ≠ y → pairDegree F x y ≤ D) := by
  constructor
  · intro hSF
    refine ⟨?_, ?_, ?_⟩
    · intro M hMF hMatch
      by_contra hgt
      have hle : D + 1 ≤ M.card := by omega
      obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq hle
      have hSun : IsSunflower S := by
        refine ⟨∅, ?_⟩
        intro A hA B hB hne
        have hDisj : Disjoint A B := hMatch (hSM hA) (hSM hB) hne
        exact Finset.disjoint_iff_inter_eq_empty.mp hDisj
      exact hSF S (hSM.trans hMF) hScard hSun
    · intro x M hML hMatch
      by_contra hgt
      have hle : D + 1 ≤ M.card := by omega
      obtain ⟨M', hM'M, hM'card⟩ := Finset.exists_subset_card_eq hle
      let S : Finset (Finset α) := M'.image (insert x)
      have hInj : Set.InjOn (insert x) (M' : Set (Finset α)) := by
        intro e₁ he₁ e₂ he₂ hEq
        have hx₁ : x ∉ e₁ := not_mem_of_mem_linkGraph (hML (hM'M he₁))
        have hx₂ : x ∉ e₂ := not_mem_of_mem_linkGraph (hML (hM'M he₂))
        rw [← Finset.erase_insert hx₁, ← Finset.erase_insert hx₂, hEq]
      have hSF_sub : S ⊆ F := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨e, heM', rfl⟩
        rcases Finset.mem_image.mp (hML (hM'M heM')) with ⟨T₀, hT₀f, rfl⟩
        rcases Finset.mem_filter.mp hT₀f with ⟨hT₀F, hxT₀⟩
        rwa [Finset.insert_erase hxT₀]
      have hScard : S.card = D + 1 := by
        rw [Finset.card_image_of_injOn hInj, hM'card]
      have hSun : IsSunflower S := by
        refine ⟨{x}, ?_⟩
        intro A hA B hB hne
        rcases Finset.mem_image.mp hA with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨e₂, he₂, rfl⟩
        have hne_e : e₁ ≠ e₂ := fun h => hne (by rw [h])
        have hDisj : Disjoint e₁ e₂ := hMatch (hM'M he₁) (hM'M he₂) hne_e
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hw₁ | hw₁, hw₂ | hw₂⟩
          · exact hw₁
          · exact hw₁
          · exact hw₂
          · exfalso; exact Finset.disjoint_left.mp hDisj hw₁ hw₂
        · intro hw; exact ⟨Or.inl hw, Or.inl hw⟩
      exact hSF S hSF_sub hScard hSun
    · intro x y hxy
      by_contra hgt
      have hle : D + 1 ≤ pairDegree F x y := by omega
      obtain ⟨S, hSFilt, hScard⟩ := Finset.exists_subset_card_eq hle
      have hSF_sub : S ⊆ F := hSFilt.trans (Finset.filter_subset _ F)
      have hSun : IsSunflower S := by
        refine ⟨{x, y}, ?_⟩
        intro A hA B hB hne
        have hxA : x ∈ A ∧ y ∈ A := (Finset.mem_filter.mp (hSFilt hA)).2
        have hxB : x ∈ B ∧ y ∈ B := (Finset.mem_filter.mp (hSFilt hB)).2
        have hSub : ({x, y} : Finset α) ⊆ A ∩ B := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hxA.1, hxB.1⟩
          · exact Finset.mem_inter.mpr ⟨hxA.2, hxB.2⟩
        have hCardXY : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
        have hInterLe : (A ∩ B).card ≤ 2 := by
          have hleA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
          rw [h3 A (hSF_sub hA)] at hleA
          by_contra hgt2
          have hEq3 : (A ∩ B).card = 3 := by omega
          have hEqA : A ∩ B = A :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3 A (hSF_sub hA), hEq3])
          have hAB_sub : A ⊆ B := by
            rw [← hEqA]; exact Finset.inter_subset_right
          have hAB_eq : A = B :=
            Finset.eq_of_subset_of_card_le hAB_sub (by rw [h3 A (hSF_sub hA), h3 B (hSF_sub hB)])
          exact hne hAB_eq
        exact (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
      exact hSF S hSF_sub hScard hSun
  · rintro ⟨hM0, hM1, hM2⟩ S hSF hScard ⟨C, hCore⟩
    have hTwo : 1 < S.card := by omega
    obtain ⟨A₀, hA₀, B₀, hB₀, hne₀⟩ := Finset.one_lt_card.mp hTwo
    have hCeq : A₀ ∩ B₀ = C := hCore A₀ hA₀ B₀ hB₀ hne₀
    have hCsubA : C ⊆ A₀ := by rw [← hCeq]; exact Finset.inter_subset_left
    have hCsubB : C ⊆ B₀ := by rw [← hCeq]; exact Finset.inter_subset_right
    have hCardA₀ : A₀.card = 3 := h3 A₀ (hSF hA₀)
    have hCardB₀ : B₀.card = 3 := h3 B₀ (hSF hB₀)
    have hCle2 : C.card ≤ 2 := by
      have hle3 : C.card ≤ 3 := (Finset.card_le_card hCsubA).trans (by rw [hCardA₀])
      by_contra hgt2
      have hC3 : C.card = 3 := by omega
      have hCA : C = A₀ := Finset.eq_of_subset_of_card_le hCsubA (by omega)
      have hCB : C = B₀ := Finset.eq_of_subset_of_card_le hCsubB (by omega)
      exact hne₀ (hCA.symm.trans hCB)
    have hC_in_all : ∀ T ∈ S, C ⊆ T := by
      intro T hT
      by_cases hTA : T = A₀
      · subst hTA; exact hCsubA
      · have hEqT : T ∩ A₀ = C := hCore T hT A₀ hA₀ hTA
        rw [← hEqT]; exact Finset.inter_subset_left
    rcases (by omega : C.card = 0 ∨ C.card = 1 ∨ C.card = 2) with hC0 | hC1 | hC2
    · have hCempty : C = ∅ := Finset.card_eq_zero.mp hC0
      have hMatchS : IsSetMatching S := by
        intro A hA B hB hne
        change Disjoint A B
        rw [Finset.disjoint_iff_inter_eq_empty, hCore A hA B hB hne, hCempty]
      have := hM0 S hSF hMatchS
      omega
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hC1
      have hxAll : ∀ T ∈ S, x ∈ T := fun T hT => (hC_in_all T hT) (Finset.mem_singleton_self x)
      let M : Finset (Finset α) := S.image (fun T => T.erase x)
      have hInj : Set.InjOn (fun T : Finset α => T.erase x) (S : Set (Finset α)) := by
        intro T₁ h₁ T₂ h₂ hEq
        dsimp at hEq
        rw [← Finset.insert_erase (hxAll T₁ h₁), ← Finset.insert_erase (hxAll T₂ h₂), hEq]
      have hMsub : M ⊆ linkGraph F x := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨T, hTS, rfl⟩
        exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hSF hTS, hxAll T hTS⟩, rfl⟩
      have hMatchM : IsSetMatching M := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint e₁ e₂
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨T₁, hT₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨T₂, hT₂, rfl⟩
        have hTne : T₁ ≠ T₂ := fun h => hne (by rw [h])
        rcases Finset.mem_erase.mp hz₁ with ⟨hzx, hzT₁⟩
        rcases Finset.mem_erase.mp hz₂ with ⟨_, hzT₂⟩
        have hzInter : z ∈ T₁ ∩ T₂ := Finset.mem_inter.mpr ⟨hzT₁, hzT₂⟩
        rw [hCore T₁ hT₁ T₂ hT₂ hTne, Finset.mem_singleton] at hzInter
        exact hzx hzInter
      have hMcard : M.card = D + 1 := by
        rw [Finset.card_image_of_injOn hInj, hScard]
      have := hM1 x M hMsub hMatchM
      omega
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hC2
      have hSubFilt : S ⊆ F.filter (fun T => x ∈ T ∧ y ∈ T) := by
        intro T hT
        have hSubT := hC_in_all T hT
        exact Finset.mem_filter.mpr ⟨hSF hT,
          hSubT (Finset.mem_insert_self x {y}),
          hSubT (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
      have hlePair : S.card ≤ pairDegree F x y := Finset.card_le_card hSubFilt
      have := hM2 x y hxy
      omega

/-! ### Pigeonhole Matching Lemmas -/

/-- If a matching `M` consists of `k`-element subsets of a finite support `U`, then
`M.card * k ≤ U.card`. -/
lemma matching_mul_card_le_support {α : Type*} [DecidableEq α]
    {k : ℕ} {M : Finset (Finset α)} {U : Finset α}
    (hM : IsSetMatching M) (hunif : ∀ e ∈ M, e.card = k) (hsupp : ∀ e ∈ M, e ⊆ U) :
    M.card * k ≤ U.card := by
  have hSub : M.biUnion id ⊆ U := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, heM, hxe⟩
    exact hsupp e heM hxe
  calc
    M.card * k = ∑ e ∈ M, k := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ e ∈ M, e.card := Finset.sum_congr rfl (fun e he => (hunif e he).symm)
    _ = (M.biUnion id).card := (Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hM he₁ he₂ hne)).symm
    _ ≤ U.card := Finset.card_le_card hSub

/-- Any matching whose members all contain a common element `x₀` has cardinality at most `1`. -/
lemma matching_card_le_one_of_common_elem {α : Type*}
    {M : Finset (Finset α)} (x₀ : α)
    (hM : IsSetMatching M) (hmem : ∀ e ∈ M, x₀ ∈ e) :
    M.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  by_contra hne
  exact Finset.disjoint_left.mp (hM he₁ he₂ hne) (hmem e₁ he₁) (hmem e₂ he₂)

/-- If `M ⊆ F₁ ∪ F₂`, then `M = (M ∩ F₁) ∪ (M ∩ F₂)`, bounding `M.card` by the sum of matching
bounds on `F₁` and `F₂`. -/
lemma matching_card_union_le {α : Type*} [DecidableEq α]
    {F₁ F₂ M : Finset (Finset α)} {b₁ b₂ : ℕ}
    (hsub : M ⊆ F₁ ∪ F₂) (hM : IsSetMatching M)
    (h₁ : ∀ M₁ ⊆ F₁, IsSetMatching M₁ → M₁.card ≤ b₁)
    (h₂ : ∀ M₂ ⊆ F₂, IsSetMatching M₂ → M₂.card ≤ b₂) :
    M.card ≤ b₁ + b₂ := by
  have hEq : M = (M ∩ F₁) ∪ (M ∩ F₂) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro he
      rcases Finset.mem_union.mp (hsub he) with h1 | h2
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h2⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  calc
    M.card = ((M ∩ F₁) ∪ (M ∩ F₂)).card := congrArg Finset.card hEq
    _ ≤ (M ∩ F₁).card + (M ∩ F₂).card := Finset.card_union_le _ _
    _ ≤ b₁ + b₂ := Nat.add_le_add
      (h₁ (M ∩ F₁) Finset.inter_subset_right (isSetMatching_subset Finset.inter_subset_left hM))
      (h₂ (M ∩ F₂) Finset.inter_subset_right (isSetMatching_subset Finset.inter_subset_left hM))

/-- Transporting a `3`-uniform `r`-sunflower-free family along an equivalence `α ≃ β` preserves
cardinality, `3`-uniformity, and `r`-sunflower-freeness. -/
lemma transport_sunflower_free {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : α ≃ β) {r : ℕ} {F : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree r F) :
    ∃ F' : Finset (Finset β),
      IsThreeUniform F' ∧ IsSunflowerFree r F' ∧ F'.card = F.card := by
  let mapSet : Finset α → Finset β := fun s => s.image σ
  let invSet : Finset β → Finset α := fun s => s.image σ.symm
  have hLeftInv : ∀ s : Finset α, invSet (mapSet s) = s := by
    intro s
    ext a
    simp only [mapSet, invSet, Finset.mem_image]
    constructor
    · rintro ⟨b, ⟨a', ha', rfl⟩, hEq⟩
      have haEq : a' = a := by simpa using hEq
      rwa [← haEq]
    · intro ha
      exact ⟨σ a, ⟨a, ha, rfl⟩, σ.symm_apply_apply a⟩
  have hMapInj : Function.Injective mapSet := by
    intro s₁ s₂ hEq
    rw [← hLeftInv s₁, ← hLeftInv s₂, hEq]
  have hInvInj : Function.Injective invSet := by
    intro s₁ s₂ hEq
    ext b
    constructor
    · intro hb
      have : σ.symm b ∈ invSet s₁ := Finset.mem_image_of_mem _ hb
      rw [hEq] at this
      rcases Finset.mem_image.mp this with ⟨b', hb', hEq'⟩
      have : b' = b := σ.symm.injective hEq'
      rwa [← this]
    · intro hb
      have : σ.symm b ∈ invSet s₂ := Finset.mem_image_of_mem _ hb
      rw [← hEq] at this
      rcases Finset.mem_image.mp this with ⟨b', hb', hEq'⟩
      have : b' = b := σ.symm.injective hEq'
      rwa [← this]
  let F' : Finset (Finset β) := F.image mapSet
  refine ⟨F', ?_, ?_, Finset.card_image_of_injective F hMapInj⟩
  · intro T' hT'
    rcases Finset.mem_image.mp hT' with ⟨T, hTF, rfl⟩
    dsimp [mapSet]
    rw [Finset.card_image_of_injective T σ.injective]
    exact h3 T hTF
  · intro S' hS'F' hS'card ⟨C', hCore'⟩
    let S : Finset (Finset α) := S'.image invSet
    have hSF_sub : S ⊆ F := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨T', hT'S', rfl⟩
      rcases Finset.mem_image.mp (hS'F' hT'S') with ⟨T₀, hT₀F, rfl⟩
      rwa [hLeftInv T₀]
    have hScard : S.card = r := by
      rw [Finset.card_image_of_injective S' hInvInj, hS'card]
    have hSun : IsSunflower S := by
      refine ⟨invSet C', ?_⟩
      intro A hA B hB hne
      rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
      rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
      have hne' : A' ≠ B' := fun h => hne (by rw [h])
      have hEq' := hCore' A' hA' B' hB' hne'
      ext a
      simp only [invSet, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨b₁, hb₁, heq₁⟩, ⟨b₂, hb₂, heq₂⟩⟩
        have h1 : b₁ = σ a := by rw [← heq₁, σ.apply_symm_apply]
        have h2 : b₂ = σ a := by rw [← heq₂, σ.apply_symm_apply]
        subst h1; subst h2
        have hInC : σ a ∈ C' := by rw [← hEq']; exact Finset.mem_inter.mpr ⟨hb₁, hb₂⟩
        exact ⟨σ a, hInC, σ.symm_apply_apply a⟩
      · rintro ⟨b, hbC, heq⟩
        have hb : b = σ a := by rw [← heq, σ.apply_symm_apply]
        subst hb
        rw [← hEq'] at hbC
        rcases Finset.mem_inter.mp hbC with ⟨hbA, hbB⟩
        exact ⟨⟨σ a, hbA, σ.symm_apply_apply a⟩, ⟨σ a, hbB, σ.symm_apply_apply a⟩⟩
    exact hSF S hSF_sub hScard hSun

/-! ## Section 2: Lower-Bound Constructions -/

/-! ### 2.1 The 86-Triple Five-Petal Witness (`f(3, 5) ≥ 86`) -/

private def finRange22 (lo len : ℕ) (h : lo + len ≤ 22) : Finset (Fin 22) :=
  (Finset.range len).attach.image
    (fun x => ⟨lo + x.1, by have := Finset.mem_range.mp x.2; omega⟩)

private lemma card_finRange22 (lo len : ℕ) (h : lo + len ≤ 22) :
    (finRange22 lo len h).card = len := by
  dsimp [finRange22]
  rw [Finset.card_image_of_injOn, Finset.card_attach, Finset.card_range]
  intro x₁ _ x₂ _ hEq
  have := congrArg Fin.val hEq
  dsimp at this
  exact Subtype.ext (by omega)

private lemma mem_finRange22_iff (lo len : ℕ) (h : lo + len ≤ 22) (v : Fin 22) :
    v ∈ finRange22 lo len h ↔ lo ≤ v.val ∧ v.val < lo + len := by
  dsimp [finRange22]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    dsimp; omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨v.val - lo, by omega, Fin.ext (by dsimp; omega)⟩

private def fivePetalB1List : List (ℕ × ℕ × ℕ) :=
  [(0,1,2), (0,1,7), (0,1,9), (0,2,3), (0,2,9), (0,3,10), (0,3,6), (0,3,9),
   (0,4,6), (0,4,7), (0,4,8), (0,4,10), (0,1,10), (0,2,10), (0,6,7), (0,6,8),
   (0,7,8), (0,8,9), (1,2,5), (1,2,9), (1,2,10), (1,3,4), (1,3,5), (1,3,9),
   (1,3,10), (1,4,7), (1,4,8), (1,4,10), (1,5,7), (1,5,9), (1,7,8), (2,3,5),
   (2,3,6), (2,3,10), (2,4,5), (2,4,6), (2,4,8), (2,4,10), (2,5,8), (2,6,8),
   (2,6,9), (2,8,9), (3,4,5), (3,4,7), (3,4,10), (3,5,7), (3,6,7), (3,6,9),
   (3,7,9), (4,5,6), (4,5,8), (4,6,7), (5,6,8), (5,6,9), (5,6,10), (5,7,9),
   (5,7,10), (5,8,10), (5,9,10), (6,7,10), (6,8,10), (6,9,10), (7,8,9),
   (7,8,10), (7,9,10), (8,9,10)]

private def fivePetalB2List : List (ℕ × ℕ × ℕ) :=
  [(11,12,13), (11,12,14), (11,12,15), (11,12,16), (11,13,14), (11,13,15), (11,13,16),
   (11,14,15), (11,14,16), (11,15,16),
   (11,17,18), (11,17,19), (11,17,20), (11,17,21), (11,18,19), (11,18,20), (11,18,21),
   (11,19,20), (11,19,21), (11,20,21)]

private def memNatTriple (x : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  (x == t.1) || (x == t.2.1) || (x == t.2.2)

private def validB1Tuple (t : ℕ × ℕ × ℕ) : Bool :=
  (t.1 < t.2.1) && (t.2.1 < t.2.2) && (t.2.2 < 11)

private def validB2Tuple (t : ℕ × ℕ × ℕ) : Bool :=
  (t.1 == 11) && (11 < t.2.1) && (t.2.1 < t.2.2) && (t.2.2 < 22)

private def mkNatTriple22 (t : ℕ × ℕ × ℕ) (h : t.1 < 22 ∧ t.2.1 < 22 ∧ t.2.2 < 22) :
    Finset (Fin 22) :=
  {⟨t.1, h.1⟩, ⟨t.2.1, h.2.1⟩, ⟨t.2.2, h.2.2⟩}

private lemma b1_list_check :
    fivePetalB1List.all validB1Tuple = true ∧
    fivePetalB1List.Nodup ∧
    fivePetalB1List.length = 66 := by decide

private lemma b2_list_check :
    fivePetalB2List.all validB2Tuple = true ∧
    fivePetalB2List.Nodup ∧
    fivePetalB2List.length = 20 := by decide

private lemma b1_pair_deg_check :
    (List.range 11).all (fun x =>
      (List.range 11).all (fun y =>
        (x == y) || (fivePetalB1List.countP (fun t => memNatTriple x t && memNatTriple y t) ≤ 4)))
      = true := by decide

private lemma b2_pair_deg_check :
    (List.range 22).all (fun x =>
      (List.range 22).all (fun y =>
        (x == y) || (fivePetalB2List.countP (fun t => memNatTriple x t && memNatTriple y t) ≤ 4)))
      = true := by decide

private lemma b1_partner_check :
    (List.range 10).all (fun i =>
      fivePetalB1List.all (fun t =>
        !(memNatTriple i t && memNatTriple ((i + 5) % 10) t))) = true := by decide

private lemma b1_apex10_check :
    fivePetalB1List.all (fun t =>
      !(memNatTriple 10 t) ||
      ((t.2.2 == 10) && ((t.2.1 < 5) || ((5 ≤ t.1) && (t.2.1 < 10))))) = true := by decide

private lemma b2_apex11_check :
    fivePetalB2List.all (fun t =>
      (t.1 == 11) &&
      (((12 ≤ t.2.1) && (t.2.2 < 17)) || ((17 ≤ t.2.1) && (t.2.2 < 22)))) = true := by decide

private lemma b1_bounds {t : ℕ × ℕ × ℕ} (ht : t ∈ fivePetalB1List) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 11 := by
  have hall := List.all_eq_true.mp b1_list_check.1 t ht
  simp only [validB1Tuple, Bool.and_eq_true, decide_eq_true_eq] at hall
  exact ⟨hall.1.1, hall.1.2, hall.2⟩

private lemma b2_bounds {t : ℕ × ℕ × ℕ} (ht : t ∈ fivePetalB2List) :
    t.1 = 11 ∧ 11 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 := by
  have hall := List.all_eq_true.mp b2_list_check.1 t ht
  simp only [validB2Tuple, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  exact ⟨hall.1.1.1, hall.1.1.2, hall.1.2, hall.2⟩

private lemma mkNatTriple22_inj {t₁ t₂ : ℕ × ℕ × ℕ}
    (hs₁ : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2)
    (hs₂ : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (hb₁ : t₁.1 < 22 ∧ t₁.2.1 < 22 ∧ t₁.2.2 < 22)
    (hb₂ : t₂.1 < 22 ∧ t₂.2.1 < 22 ∧ t₂.2.2 < 22)
    (hEq : mkNatTriple22 t₁ hb₁ = mkNatTriple22 t₂ hb₂) : t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  dsimp at hs₁ hs₂ hb₁ hb₂
  have hmem : ∀ (n : ℕ) (hn : n < 22),
      (n = a₁ ∨ n = b₁ ∨ n = c₁) ↔ (n = a₂ ∨ n = b₂ ∨ n = c₂) := by
    intro n hn
    have h := Finset.ext_iff.mp hEq ⟨n, hn⟩
    simp only [mkNatTriple22, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h
    tauto
  have ha₁ : a₁ = a₂ ∨ a₁ = b₂ ∨ a₁ = c₂ := (hmem a₁ hb₁.1).mp (Or.inl rfl)
  have ha₂ : a₂ = a₁ ∨ a₂ = b₁ ∨ a₂ = c₁ := (hmem a₂ hb₂.1).mpr (Or.inl rfl)
  have hc₁ : c₁ = a₂ ∨ c₁ = b₂ ∨ c₁ = c₂ := (hmem c₁ hb₁.2.2).mp (Or.inr (Or.inr rfl))
  have hc₂ : c₂ = a₁ ∨ c₂ = b₁ ∨ c₂ = c₁ := (hmem c₂ hb₂.2.2).mpr (Or.inr (Or.inr rfl))
  have hb₁' : b₁ = a₂ ∨ b₁ = b₂ ∨ b₁ = c₂ := (hmem b₁ hb₁.2.1).mp (Or.inr (Or.inl rfl))
  have hA : a₁ = a₂ := by
    rcases ha₁ with rfl | rfl | rfl
    · rfl
    · rcases ha₂ with rfl | rfl | rfl <;> omega
    · rcases ha₂ with rfl | rfl | rfl <;> omega
  have hC : c₁ = c₂ := by
    rcases hc₁ with rfl | rfl | rfl
    · rcases hc₂ with rfl | rfl | rfl <;> omega
    · rcases hc₂ with rfl | rfl | rfl <;> omega
    · rfl
  have hB : b₁ = b₂ := by
    subst hA; subst hC
    rcases hb₁' with rfl | rfl | rfl <;> omega
  rw [hA, hB, hC]

private lemma card_mkNatTriple22 {t : ℕ × ℕ × ℕ}
    (hs : t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (hb : t.1 < 22 ∧ t.2.1 < 22 ∧ t.2.2 < 22) :
    (mkNatTriple22 t hb).card = 3 := by
  rcases t with ⟨a, b, c⟩
  dsimp at hs hb
  dsimp [mkNatTriple22]
  have hab : (⟨a, hb.1⟩ : Fin 22) ≠ ⟨b, hb.2.1⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hac : (⟨a, hb.1⟩ : Fin 22) ≠ ⟨c, hb.2.2⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hbc : (⟨b, hb.2.1⟩ : Fin 22) ≠ ⟨c, hb.2.2⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
  simp [hab, hac]

private lemma mem_mkNatTriple22_iff (v : Fin 22) {t : ℕ × ℕ × ℕ}
    (hb : t.1 < 22 ∧ t.2.1 < 22 ∧ t.2.2 < 22) :
    v ∈ mkNatTriple22 t hb ↔ memNatTriple v.val t = true := by
  rcases t with ⟨a, b, c⟩
  simp only [mkNatTriple22, memNatTriple, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, Bool.or_eq_true, beq_iff_eq]
  tauto

private def fivePetalB1Finset : Finset {t // t ∈ fivePetalB1List} :=
  ⟨Multiset.ofList fivePetalB1List.attach, List.nodup_attach.mpr b1_list_check.2.1⟩

private def fivePetalB2Finset : Finset {t // t ∈ fivePetalB2List} :=
  ⟨Multiset.ofList fivePetalB2List.attach, List.nodup_attach.mpr b2_list_check.2.1⟩

private def fivePetalBlock1 : Finset (Finset (Fin 22)) :=
  fivePetalB1Finset.image (fun x =>
    have hb := b1_bounds x.2
    mkNatTriple22 x.1 ⟨by omega, by omega, by omega⟩)

private def fivePetalBlock2 : Finset (Finset (Fin 22)) :=
  fivePetalB2Finset.image (fun x =>
    have hb := b2_bounds x.2
    mkNatTriple22 x.1 ⟨by omega, by omega, by omega⟩)

/-- Explicit `86`-triple `5`-sunflower-free family on `Fin 22`. -/
def fivePetalWitness : Finset (Finset (Fin 22)) :=
  fivePetalBlock1 ∪ fivePetalBlock2

private lemma fivePetalBlock1_props :
    (∀ T ∈ fivePetalBlock1, T.card = 3 ∧ ∀ v ∈ T, v.val < 11) ∧
    fivePetalBlock1.card = 66 := by
  constructor
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨x, _, rfl⟩
    have hb := b1_bounds x.2
    refine ⟨card_mkNatTriple22 ⟨hb.1, hb.2.1⟩ _, ?_⟩
    intro v hv
    rw [mem_mkNatTriple22_iff] at hv
    simp only [memNatTriple, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (h | h) | h <;> omega
  · dsimp [fivePetalBlock1]
    rw [Finset.card_image_of_injOn]
    · change fivePetalB1List.attach.length = 66
      rw [List.length_attach, b1_list_check.2.2]
    · intro x₁ _ x₂ _ hEq
      have hb₁ := b1_bounds x₁.2
      have hb₂ := b1_bounds x₂.2
      exact Subtype.ext (mkNatTriple22_inj ⟨hb₁.1, hb₁.2.1⟩ ⟨hb₂.1, hb₂.2.1⟩ _ _ hEq)

private lemma fivePetalBlock2_props :
    (∀ T ∈ fivePetalBlock2, T.card = 3 ∧ (11 : Fin 22) ∈ T ∧ ∀ v ∈ T, 11 ≤ v.val) ∧
    fivePetalBlock2.card = 20 := by
  constructor
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨x, _, rfl⟩
    have hb := b2_bounds x.2
    refine ⟨card_mkNatTriple22 ⟨by omega, hb.2.2.1⟩ _, ?_, ?_⟩
    · rw [mem_mkNatTriple22_iff]
      simp [memNatTriple, hb.1]
    · intro v hv
      rw [mem_mkNatTriple22_iff] at hv
      simp only [memNatTriple, Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with (h | h) | h <;> omega
  · dsimp [fivePetalBlock2]
    rw [Finset.card_image_of_injOn]
    · change fivePetalB2List.attach.length = 20
      rw [List.length_attach, b2_list_check.2.2]
    · intro x₁ _ x₂ _ hEq
      have hb₁ := b2_bounds x₁.2
      have hb₂ := b2_bounds x₂.2
      exact Subtype.ext (mkNatTriple22_inj ⟨by omega, hb₁.2.2.1⟩ ⟨by omega, hb₂.2.2.1⟩ _ _ hEq)

private lemma list_filter_length_eq_countP {β : Type*} (M : List β) (q : β → Bool) :
    (M.filter q).length = M.countP q := by
  induction M with
  | nil => rfl
  | cons a tl ih =>
      cases hq : q a <;> simp [List.filter, hq, ih]

private lemma list_filter_decide_length_eq_countP {β : Type*} (M : List β) (q : β → Bool) :
    (M.filter (fun b => decide (q b = true))).length = M.countP q := by
  have hfun : (fun b => decide (q b = true)) = q := by
    funext b; cases q b <;> rfl
  rw [hfun]
  exact list_filter_length_eq_countP M q

private lemma list_countP_comp {α β : Type*} (M : List β) (f : β → α) (p : α → Bool) :
    M.countP (fun b => p (f b)) = (M.map f).countP p := by
  induction M with
  | nil => rfl
  | cons a tl ih =>
      cases hp : p (f a) <;> simp [hp, ih]

private lemma filter_attach_card_eq_countP {α : Type*} (L : List α) (hnd : L.Nodup)
    (p : α → Bool) :
    ((⟨Multiset.ofList L.attach, List.nodup_attach.mpr hnd⟩ :
        Finset {x // x ∈ L}).filter (fun x => p x.1 = true)).card = L.countP p := by
  let F : Finset {x // x ∈ L} := ⟨Multiset.ofList L.attach, List.nodup_attach.mpr hnd⟩
  change (F.filter (fun x => p x.1 = true)).card = L.countP p
  dsimp [F, Finset.card, Finset.filter]
  rw [list_filter_decide_length_eq_countP L.attach (fun b => p b.1),
    list_countP_comp L.attach Subtype.val p, List.attach_map_subtype_val]

private lemma pairDegree_union_eq_left {α : Type*} [DecidableEq α]
    {F₁ F₂ : Finset (Finset α)} {x y : α} (h : ∀ T ∈ F₂, x ∉ T) :
    pairDegree (F₁ ∪ F₂) x y = pairDegree F₁ x y := by
  dsimp [pairDegree]
  apply congrArg Finset.card
  ext T
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, hxT, hyT⟩
    · exact ⟨h1, hxT, hyT⟩
    · exfalso; exact h T h2 hxT
  · rintro ⟨h1, hxT, hyT⟩; exact ⟨Or.inl h1, hxT, hyT⟩

private lemma pairDegree_union_eq_right {α : Type*} [DecidableEq α]
    {F₁ F₂ : Finset (Finset α)} {x y : α} (h : ∀ T ∈ F₁, x ∉ T) :
    pairDegree (F₁ ∪ F₂) x y = pairDegree F₂ x y := by
  dsimp [pairDegree]
  apply congrArg Finset.card
  ext T
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h2, hxT, hyT⟩
    · exfalso; exact h T h1 hxT
    · exact ⟨h2, hxT, hyT⟩
  · rintro ⟨h2, hxT, hyT⟩; exact ⟨Or.inr h2, hxT, hyT⟩

/-- There exists an explicit `86`-triple `3`-uniform `5`-sunflower-free family on `Fin 22`
(`f(3, 5) ≥ 86`). -/
theorem five_petal_witness_exists :
    ∃ F : Finset (Finset (Fin 22)),
      IsThreeUniform F ∧ IsSunflowerFree 5 F ∧ F.card = 86 := by
  refine ⟨fivePetalWitness, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · exact (fivePetalBlock1_props.1 T h1).1
    · exact (fivePetalBlock2_props.1 T h2).1
  · have h3W : IsThreeUniform fivePetalWitness := by
      intro T hT
      rcases Finset.mem_union.mp hT with h1 | h2
      · exact (fivePetalBlock1_props.1 T h1).1
      · exact (fivePetalBlock2_props.1 T h2).1
    rw [isSunflowerFree_iff_three_obstructions (D := 4) (by omega) h3W]
    refine ⟨?_, ?_, ?_⟩
    · intro M hMW hMatch
      refine matching_card_union_le (b₁ := 3) (b₂ := 1) hMW hMatch ?_ ?_
      · intro M₁ hM₁ hMatch₁
        let U₁ : Finset (Fin 22) := finRange22 0 11 (by omega)
        have hmul := matching_mul_card_le_support (k := 3) (U := U₁) hMatch₁
          (fun e he => (fivePetalBlock1_props.1 e (hM₁ he)).1)
          (fun e he v hv => (mem_finRange22_iff 0 11 _ v).mpr
            ⟨Nat.zero_le _, (fivePetalBlock1_props.1 e (hM₁ he)).2 v hv⟩)
        rw [card_finRange22] at hmul; omega
      · intro M₂ hM₂ hMatch₂
        exact matching_card_le_one_of_common_elem (11 : Fin 22) hMatch₂
          (fun e he => (fivePetalBlock2_props.1 e (hM₂ he)).2.1)
    · intro x M hML hMatch
      by_cases hx11 : x.val < 11
      · have hLinkEq : linkGraph fivePetalWitness x = linkGraph fivePetalBlock1 x := by
          ext e
          simp only [linkGraph, fivePetalWitness, Finset.mem_image, Finset.mem_filter,
            Finset.mem_union]
          constructor
          · rintro ⟨T, ⟨h1 | h2, hxT⟩, rfl⟩
            · exact ⟨T, ⟨h1, hxT⟩, rfl⟩
            · exfalso; have := (fivePetalBlock2_props.1 T h2).2.2 x hxT; omega
          · rintro ⟨T, ⟨h1, hxT⟩, rfl⟩
            exact ⟨T, ⟨Or.inl h1, hxT⟩, rfl⟩
        rw [hLinkEq] at hML
        have h3B1 : IsThreeUniform fivePetalBlock1 :=
          fun T hT => (fivePetalBlock1_props.1 T hT).1
        by_cases hx10 : x.val < 10
        · let p : Fin 22 := ⟨(x.val + 5) % 10, by omega⟩
          have hxp : x ≠ p := by
            intro hEq
            have := congrArg Fin.val hEq
            dsimp [p] at this; omega
          let U₁₁ : Finset (Fin 22) := finRange22 0 11 (by omega)
          let U₉ : Finset (Fin 22) := (U₁₁.erase x).erase p
          have hU₉card : U₉.card = 9 := by
            have hxIn : x ∈ U₁₁ := (mem_finRange22_iff 0 11 _ x).mpr ⟨Nat.zero_le _, hx11⟩
            have hpIn : p ∈ U₁₁.erase x :=
              Finset.mem_erase.mpr ⟨hxp.symm,
                (mem_finRange22_iff 0 11 _ p).mpr ⟨Nat.zero_le _, by dsimp [p]; omega⟩⟩
            rw [Finset.card_erase_of_mem hpIn, Finset.card_erase_of_mem hxIn, card_finRange22]
          have hmul := matching_mul_card_le_support (k := 2) (U := U₉) hMatch
            (fun e he => linkGraph_mem_card h3B1 x (hML he))
            (fun e he v hv => by
              rcases Finset.mem_image.mp (hML he) with ⟨T, hTf, rfl⟩
              rcases Finset.mem_filter.mp hTf with ⟨hTB1, hxT⟩
              rcases Finset.mem_erase.mp hv with ⟨hvx, hvT⟩
              have hv11 : v.val < 11 := (fivePetalBlock1_props.1 T hTB1).2 v hvT
              have hvp : v ≠ p := by
                intro hEq
                subst hEq
                rcases Finset.mem_image.mp hTB1 with ⟨t, _, rfl⟩
                have hmx : memNatTriple x.val t.1 = true := (mem_mkNatTriple22_iff x _).mp hxT
                have hmp : memNatTriple ((x.val + 5) % 10) t.1 = true :=
                  (mem_mkNatTriple22_iff p _).mp hvT
                have hchk := List.all_eq_true.mp
                  (List.all_eq_true.mp b1_partner_check x.val (List.mem_range.mpr hx10))
                  t.1 t.2
                simp [hmx, hmp] at hchk
              exact Finset.mem_erase.mpr ⟨hvp,
                Finset.mem_erase.mpr ⟨hvx,
                  (mem_finRange22_iff 0 11 _ v).mpr ⟨Nat.zero_le _, hv11⟩⟩⟩)
          rw [hU₉card] at hmul; omega
        · have hxEq10 : x = (10 : Fin 22) := Fin.ext (by omega)
          subst hxEq10
          let E₁ : Finset (Finset (Fin 22)) :=
            (linkGraph fivePetalBlock1 10).filter (fun e => ∀ v ∈ e, v.val < 5)
          let E₂ : Finset (Finset (Fin 22)) :=
            (linkGraph fivePetalBlock1 10).filter (fun e => ∀ v ∈ e, 5 ≤ v.val ∧ v.val < 10)
          have hSubU : M ⊆ E₁ ∪ E₂ := by
            intro e he
            have heL := hML he
            rcases Finset.mem_image.mp heL with ⟨T, hTf, rfl⟩
            rcases Finset.mem_filter.mp hTf with ⟨hTB1, h10T⟩
            rcases Finset.mem_image.mp hTB1 with ⟨t, _, rfl⟩
            have h10m : memNatTriple 10 t.1 = true := (mem_mkNatTriple22_iff 10 _).mp h10T
            have hchk := List.all_eq_true.mp b1_apex10_check t.1 t.2
            have hb := b1_bounds t.2
            simp only [h10m, Bool.not_true, Bool.false_or, Bool.and_eq_true,
              Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
            rcases hchk with ⟨ht3, hlt5 | ⟨hge5, hlt10⟩⟩
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heL, ?_⟩)
              intro v hv
              rcases Finset.mem_erase.mp hv with ⟨hv10, hvT⟩
              have hvm := (mem_mkNatTriple22_iff v _).mp hvT
              simp only [memNatTriple, Bool.or_eq_true, beq_iff_eq] at hvm
              rcases hvm with (h | h) | h
              · omega
              · omega
              · exfalso; exact hv10 (Fin.ext (by omega))
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heL, ?_⟩)
              intro v hv
              rcases Finset.mem_erase.mp hv with ⟨hv10, hvT⟩
              have hvm := (mem_mkNatTriple22_iff v _).mp hvT
              simp only [memNatTriple, Bool.or_eq_true, beq_iff_eq] at hvm
              rcases hvm with (h | h) | h
              · omega
              · omega
              · exfalso; exact hv10 (Fin.ext (by omega))
          refine matching_card_union_le (b₁ := 2) (b₂ := 2) hSubU hMatch ?_ ?_
          · intro M₁ hM₁ hMatch₁
            let A₅ : Finset (Fin 22) := finRange22 0 5 (by omega)
            have hmul := matching_mul_card_le_support (k := 2) (U := A₅) hMatch₁
              (fun e he => linkGraph_mem_card h3B1 10 (Finset.mem_filter.mp (hM₁ he)).1)
              (fun e he v hv => (mem_finRange22_iff 0 5 _ v).mpr
                ⟨Nat.zero_le _, (Finset.mem_filter.mp (hM₁ he)).2 v hv⟩)
            rw [card_finRange22] at hmul; omega
          · intro M₂ hM₂ hMatch₂
            let B₅ : Finset (Fin 22) := finRange22 5 5 (by omega)
            have hmul := matching_mul_card_le_support (k := 2) (U := B₅) hMatch₂
              (fun e he => linkGraph_mem_card h3B1 10 (Finset.mem_filter.mp (hM₂ he)).1)
              (fun e he v hv => (mem_finRange22_iff 5 5 _ v).mpr
                ((Finset.mem_filter.mp (hM₂ he)).2 v hv))
            rw [card_finRange22] at hmul; omega
      · have hLinkEq : linkGraph fivePetalWitness x = linkGraph fivePetalBlock2 x := by
          ext e
          simp only [linkGraph, fivePetalWitness, Finset.mem_image, Finset.mem_filter,
            Finset.mem_union]
          constructor
          · rintro ⟨T, ⟨h1 | h2, hxT⟩, rfl⟩
            · exfalso; have := (fivePetalBlock1_props.1 T h1).2 x hxT; omega
            · exact ⟨T, ⟨h2, hxT⟩, rfl⟩
          · rintro ⟨T, ⟨h2, hxT⟩, rfl⟩
            exact ⟨T, ⟨Or.inr h2, hxT⟩, rfl⟩
        rw [hLinkEq] at hML
        have h3B2 : IsThreeUniform fivePetalBlock2 :=
          fun T hT => (fivePetalBlock2_props.1 T hT).1
        by_cases hxEq11 : x = (11 : Fin 22)
        · subst hxEq11
          let E₁ : Finset (Finset (Fin 22)) :=
            (linkGraph fivePetalBlock2 11).filter (fun e => ∀ v ∈ e, 12 ≤ v.val ∧ v.val < 17)
          let E₂ : Finset (Finset (Fin 22)) :=
            (linkGraph fivePetalBlock2 11).filter (fun e => ∀ v ∈ e, 17 ≤ v.val ∧ v.val < 22)
          have hSubU : M ⊆ E₁ ∪ E₂ := by
            intro e he
            have heL := hML he
            rcases Finset.mem_image.mp heL with ⟨T, hTf, rfl⟩
            rcases Finset.mem_filter.mp hTf with ⟨hTB2, _⟩
            rcases Finset.mem_image.mp hTB2 with ⟨t, _, rfl⟩
            have hchk := List.all_eq_true.mp b2_apex11_check t.1 t.2
            have hb := b2_bounds t.2
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
            rcases hchk with ⟨ht1, ⟨hge12, hlt17⟩ | ⟨hge17, hlt22⟩⟩
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heL, ?_⟩)
              intro v hv
              rcases Finset.mem_erase.mp hv with ⟨hv11, hvT⟩
              have hvm := (mem_mkNatTriple22_iff v _).mp hvT
              simp only [memNatTriple, Bool.or_eq_true, beq_iff_eq] at hvm
              rcases hvm with (h | h) | h
              · exfalso; exact hv11 (Fin.ext (by omega))
              · omega
              · omega
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heL, ?_⟩)
              intro v hv
              rcases Finset.mem_erase.mp hv with ⟨hv11, hvT⟩
              have hvm := (mem_mkNatTriple22_iff v _).mp hvT
              simp only [memNatTriple, Bool.or_eq_true, beq_iff_eq] at hvm
              rcases hvm with (h | h) | h
              · exfalso; exact hv11 (Fin.ext (by omega))
              · omega
              · omega
          refine matching_card_union_le (b₁ := 2) (b₂ := 2) hSubU hMatch ?_ ?_
          · intro M₁ hM₁ hMatch₁
            let A₅ : Finset (Fin 22) := finRange22 12 5 (by omega)
            have hmul := matching_mul_card_le_support (k := 2) (U := A₅) hMatch₁
              (fun e he => linkGraph_mem_card h3B2 11 (Finset.mem_filter.mp (hM₁ he)).1)
              (fun e he v hv => (mem_finRange22_iff 12 5 _ v).mpr
                ((Finset.mem_filter.mp (hM₁ he)).2 v hv))
            rw [card_finRange22] at hmul; omega
          · intro M₂ hM₂ hMatch₂
            let B₅ : Finset (Fin 22) := finRange22 17 5 (by omega)
            have hmul := matching_mul_card_le_support (k := 2) (U := B₅) hMatch₂
              (fun e he => linkGraph_mem_card h3B2 11 (Finset.mem_filter.mp (hM₂ he)).1)
              (fun e he v hv => (mem_finRange22_iff 17 5 _ v).mpr
                ((Finset.mem_filter.mp (hM₂ he)).2 v hv))
            rw [card_finRange22] at hmul; omega
        · have h1 : M.card ≤ 1 :=
            matching_card_le_one_of_common_elem (11 : Fin 22) hMatch (fun e he => by
              rcases Finset.mem_image.mp (hML he) with ⟨T, hTf, rfl⟩
              exact Finset.mem_erase.mpr ⟨fun h => hxEq11 h.symm,
                (fivePetalBlock2_props.1 T (Finset.mem_filter.mp hTf).1).2.1⟩)
          omega
    · intro x y hxy
      have hne_val : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      by_cases hx11 : x.val < 11 <;> by_cases hy11 : y.val < 11
      · have hEq : pairDegree fivePetalWitness x y = pairDegree fivePetalBlock1 x y :=
          pairDegree_union_eq_left (fun T h2 hxT => by
            have := (fivePetalBlock2_props.1 T h2).2.2 x hxT; omega)
        rw [hEq]
        have hLe : pairDegree fivePetalBlock1 x y ≤
            fivePetalB1List.countP (fun t => memNatTriple x.val t && memNatTriple y.val t) := by
          rw [← filter_attach_card_eq_countP fivePetalB1List b1_list_check.2.1]
          dsimp [pairDegree, fivePetalBlock1, fivePetalB1Finset]
          rw [Finset.filter_image]
          refine Finset.card_image_le.trans (Finset.card_le_card ?_)
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htB, hxt, hyt⟩
          exact Finset.mem_filter.mpr ⟨htB, by simp [(mem_mkNatTriple22_iff x _).mp hxt, (mem_mkNatTriple22_iff y _).mp hyt]⟩
        have hchk := List.all_eq_true.mp
          (List.all_eq_true.mp b1_pair_deg_check x.val (List.mem_range.mpr hx11))
          y.val (List.mem_range.mpr hy11)
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with hEqV | hcnt
        · exfalso; exact hne_val hEqV
        · exact hLe.trans hcnt
      · have hZero : pairDegree fivePetalWitness x y = 0 := by
          dsimp [pairDegree, fivePetalWitness]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hT12, hxT, hyT⟩
          rcases Finset.mem_union.mp hT12 with h1 | h2
          · have := (fivePetalBlock1_props.1 T h1).2 y hyT; omega
          · have := (fivePetalBlock2_props.1 T h2).2.2 x hxT; omega
        rw [hZero]; omega
      · have hZero : pairDegree fivePetalWitness x y = 0 := by
          dsimp [pairDegree, fivePetalWitness]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hT12, hxT, hyT⟩
          rcases Finset.mem_union.mp hT12 with h1 | h2
          · have := (fivePetalBlock1_props.1 T h1).2 x hxT; omega
          · have := (fivePetalBlock2_props.1 T h2).2.2 y hyT; omega
        rw [hZero]; omega
      · have hEq : pairDegree fivePetalWitness x y = pairDegree fivePetalBlock2 x y :=
          pairDegree_union_eq_right (fun T h1 hxT => by
            have := (fivePetalBlock1_props.1 T h1).2 x hxT; omega)
        rw [hEq]
        have hLe : pairDegree fivePetalBlock2 x y ≤
            fivePetalB2List.countP (fun t => memNatTriple x.val t && memNatTriple y.val t) := by
          rw [← filter_attach_card_eq_countP fivePetalB2List b2_list_check.2.1]
          dsimp [pairDegree, fivePetalBlock2, fivePetalB2Finset]
          rw [Finset.filter_image]
          refine Finset.card_image_le.trans (Finset.card_le_card ?_)
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htB, hxt, hyt⟩
          exact Finset.mem_filter.mpr ⟨htB, by simp [(mem_mkNatTriple22_iff x _).mp hxt, (mem_mkNatTriple22_iff y _).mp hyt]⟩
        have hchk := List.all_eq_true.mp
          (List.all_eq_true.mp b2_pair_deg_check x.val (List.mem_range.mpr x.isLt))
          y.val (List.mem_range.mpr y.isLt)
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with hEqV | hcnt
        · exfalso; exact hne_val hEqV
        · exact hLe.trans hcnt
  · have hDisj : Disjoint fivePetalBlock1 fivePetalBlock2 := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      have hv11 := (fivePetalBlock2_props.1 T h2).2.1
      have := (fivePetalBlock1_props.1 T h1).2 11 hv11
      omega
    dsimp [fivePetalWitness]
    rw [Finset.card_union_of_disjoint hDisj, fivePetalBlock1_props.2, fivePetalBlock2_props.2]


/-! ### 2.2 General Even-`D` Signed-Tournament Design + Apex Stars (`D = 2k ≥ 2`) -/

private lemma inj_image_family_props {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (f : γ → δ) (hf : Function.Injective f) (F : Finset (Finset γ)) :
    let mapS : Finset γ → Finset δ := fun T => T.image f
    Function.Injective mapS ∧
    (F.image mapS).card = F.card ∧
    (IsThreeUniform F → IsThreeUniform (F.image mapS)) ∧
    (∀ {b : ℕ}, (∀ M ⊆ F, IsSetMatching M → M.card ≤ b) →
      ∀ M' ⊆ F.image mapS, IsSetMatching M' → M'.card ≤ b) ∧
    (∀ x : γ, linkGraph (F.image mapS) (f x) = (linkGraph F x).image mapS) ∧
    (∀ x₁ x₂ : γ, pairDegree (F.image mapS) (f x₁) (f x₂) = pairDegree F x₁ x₂) := by
  intro mapS
  have hMapInj : Function.Injective mapS := by
    intro s₁ s₂ hEq
    ext a
    constructor
    · intro ha
      have : f a ∈ mapS s₁ := Finset.mem_image_of_mem f ha
      rw [hEq] at this
      rcases Finset.mem_image.mp this with ⟨a', ha', hfa⟩
      rwa [← hf hfa]
    · intro ha
      have : f a ∈ mapS s₂ := Finset.mem_image_of_mem f ha
      rw [← hEq] at this
      rcases Finset.mem_image.mp this with ⟨a', ha', hfa⟩
      rwa [← hf hfa]
  have hMemMap : ∀ (s : Finset γ) (a : γ), f a ∈ mapS s ↔ a ∈ s := by
    intro s a
    simp only [mapS, Finset.mem_image]
    constructor
    · rintro ⟨a', ha', hfa⟩; rwa [← hf hfa]
    · intro ha; exact ⟨a, ha, rfl⟩
  refine ⟨hMapInj, Finset.card_image_of_injective F hMapInj, ?_, ?_, ?_, ?_⟩
  · intro h3 T' hT'
    rcases Finset.mem_image.mp hT' with ⟨T, hTF, rfl⟩
    rw [Finset.card_image_of_injective T hf, h3 T hTF]
  · intro b hMb M' hM'sub hM'match
    let M : Finset (Finset γ) := F.filter (fun T => mapS T ∈ M')
    have hCardEq : M'.card = M.card := by
      symm
      refine Finset.card_bij (fun T _ => mapS T) ?_ ?_ ?_
      · intro T hT; exact (Finset.mem_filter.mp hT).2
      · intro T₁ _ T₂ _ hEq; exact hMapInj hEq
      · intro T' hT'
        rcases Finset.mem_image.mp (hM'sub hT') with ⟨T, hTF, rfl⟩
        exact ⟨T, Finset.mem_filter.mpr ⟨hTF, hT'⟩, rfl⟩
    rw [hCardEq]
    refine hMb M (Finset.filter_subset _ F) ?_
    intro T₁ hT₁ T₂ hT₂ hne
    change Disjoint T₁ T₂
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have hm₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)).2
    have hm₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).2
    have hDisj' : Disjoint (mapS T₁) (mapS T₂) :=
      hM'match hm₁ hm₂ (fun h => hne (hMapInj h))
    exact Finset.disjoint_left.mp hDisj'
      (Finset.mem_image_of_mem f ha₁) (Finset.mem_image_of_mem f ha₂)
  · intro x
    ext e'
    simp only [linkGraph, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨T', ⟨⟨T, hTF, rfl⟩, hfx⟩, rfl⟩
      have hxT : x ∈ T := (hMemMap T x).mp hfx
      refine ⟨T.erase x, ⟨T, ⟨hTF, hxT⟩, rfl⟩, ?_⟩
      ext y
      simp only [mapS, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨a, ⟨hax, haT⟩, rfl⟩
        exact ⟨fun h => hax (hf h), a, haT, rfl⟩
      · rintro ⟨hy, a, haT, rfl⟩
        exact ⟨a, ⟨fun h => hy (by rw [h]), haT⟩, rfl⟩
    · rintro ⟨e, ⟨T, ⟨hTF, hxT⟩, rfl⟩, rfl⟩
      refine ⟨mapS T, ⟨⟨T, hTF, rfl⟩, (hMemMap T x).mpr hxT⟩, ?_⟩
      ext y
      simp only [mapS, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hy, a, haT, rfl⟩
        exact ⟨a, ⟨fun h => hy (by rw [h]), haT⟩, rfl⟩
      · rintro ⟨a, ⟨hax, haT⟩, rfl⟩
        exact ⟨fun h => hax (hf h), a, haT, rfl⟩
  · intro x₁ x₂
    dsimp [pairDegree]
    rw [Finset.filter_image]
    have hFiltEq :
        F.filter (fun T => f x₁ ∈ mapS T ∧ f x₂ ∈ mapS T) =
        F.filter (fun T => x₁ ∈ T ∧ x₂ ∈ T) := by
      ext T
      simp [hMemMap]
    rw [hFiltEq, Finset.card_image_of_injective _ hMapInj]

private def sumFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F₁ : Finset (Finset α)) (F₂ : Finset (Finset β)) : Finset (Finset (α ⊕ β)) :=
  F₁.image (fun T => T.image Sum.inl) ∪ F₂.image (fun T => T.image Sum.inr)

private lemma sumFamily_props {α β : Type*} [DecidableEq α] [DecidableEq β]
    {D m₁ m₂ : ℕ} {F₁ : Finset (Finset α)} {F₂ : Finset (Finset β)}
    (h3₁ : IsThreeUniform F₁) (h3₂ : IsThreeUniform F₂)
    (hM₁ : ∀ M ⊆ F₁, IsSetMatching M → M.card ≤ m₁)
    (hM₂ : ∀ M ⊆ F₂, IsSetMatching M → M.card ≤ m₂)
    (hL₁ : ∀ x : α, ∀ M ⊆ linkGraph F₁ x, IsSetMatching M → M.card ≤ D)
    (hL₂ : ∀ y : β, ∀ M ⊆ linkGraph F₂ y, IsSetMatching M → M.card ≤ D)
    (hP₁ : ∀ x₁ x₂ : α, x₁ ≠ x₂ → pairDegree F₁ x₁ x₂ ≤ D)
    (hP₂ : ∀ y₁ y₂ : β, y₁ ≠ y₂ → pairDegree F₂ y₁ y₂ ≤ D) :
    IsThreeUniform (sumFamily F₁ F₂) ∧
    (sumFamily F₁ F₂).card = F₁.card + F₂.card ∧
    (∀ M ⊆ sumFamily F₁ F₂, IsSetMatching M → M.card ≤ m₁ + m₂) ∧
    (∀ w : α ⊕ β, ∀ M ⊆ linkGraph (sumFamily F₁ F₂) w, IsSetMatching M → M.card ≤ D) ∧
    (∀ w₁ w₂ : α ⊕ β, w₁ ≠ w₂ → pairDegree (sumFamily F₁ F₂) w₁ w₂ ≤ D) := by
  have p₁ := inj_image_family_props (Sum.inl : α → α ⊕ β) Sum.inl_injective F₁
  have p₂ := inj_image_family_props (Sum.inr : β → α ⊕ β) Sum.inr_injective F₂
  let L₁ := F₁.image (fun T => T.image (Sum.inl : α → α ⊕ β))
  let L₂ := F₂.image (fun T => T.image (Sum.inr : β → α ⊕ β))
  have hNoInrInL₁ : ∀ T' ∈ L₁, ∀ y : β, (Sum.inr y : α ⊕ β) ∉ T' := by
    intro T' hT' y hy
    rcases Finset.mem_image.mp hT' with ⟨T, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨x, _, hEq⟩
    cases hEq
  have hNoInlInL₂ : ∀ T' ∈ L₂, ∀ x : α, (Sum.inl x : α ⊕ β) ∉ T' := by
    intro T' hT' x hx
    rcases Finset.mem_image.mp hT' with ⟨T, _, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨y, _, hEq⟩
    cases hEq
  have hDisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro T' h1 h2
    rcases Finset.mem_image.mp h1 with ⟨T, hTF₁, rfl⟩
    have hne : T.Nonempty := Finset.card_pos.mp (by rw [h3₁ T hTF₁]; omega)
    obtain ⟨x, hx⟩ := hne
    exact hNoInlInL₂ (T.image Sum.inl) h2 x (Finset.mem_image_of_mem _ hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T' hT'
    rcases Finset.mem_union.mp hT' with h1 | h2
    · exact p₁.2.2.1 h3₁ T' h1
    · exact p₂.2.2.1 h3₂ T' h2
  · dsimp [sumFamily]
    rw [Finset.card_union_of_disjoint hDisj, p₁.2.1, p₂.2.1]
  · intro M hMsub hMatch
    exact matching_card_union_le hMsub hMatch (p₁.2.2.2.1 hM₁) (p₂.2.2.2.1 hM₂)
  · intro w M hML hMatch
    cases w with
    | inl x =>
        have hEqL : linkGraph (L₁ ∪ L₂) (Sum.inl x) = linkGraph L₁ (Sum.inl x) := by
          ext e'
          simp only [linkGraph, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨T', ⟨h1 | h2, hx⟩, rfl⟩
            · exact ⟨T', ⟨h1, hx⟩, rfl⟩
            · exfalso; exact hNoInlInL₂ T' h2 x hx
          · rintro ⟨T', ⟨h1, hx⟩, rfl⟩
            exact ⟨T', ⟨Or.inl h1, hx⟩, rfl⟩
        change M ⊆ linkGraph (L₁ ∪ L₂) (Sum.inl x) at hML
        rw [hEqL, p₁.2.2.2.2.1 x] at hML
        exact (inj_image_family_props (Sum.inl : α → α ⊕ β) Sum.inl_injective
          (linkGraph F₁ x)).2.2.2.1 (hL₁ x) M hML hMatch
    | inr y =>
        have hEqL : linkGraph (L₁ ∪ L₂) (Sum.inr y) = linkGraph L₂ (Sum.inr y) := by
          ext e'
          simp only [linkGraph, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨T', ⟨h1 | h2, hy⟩, rfl⟩
            · exfalso; exact hNoInrInL₁ T' h1 y hy
            · exact ⟨T', ⟨h2, hy⟩, rfl⟩
          · rintro ⟨T', ⟨h2, hy⟩, rfl⟩
            exact ⟨T', ⟨Or.inr h2, hy⟩, rfl⟩
        change M ⊆ linkGraph (L₁ ∪ L₂) (Sum.inr y) at hML
        rw [hEqL, p₂.2.2.2.2.1 y] at hML
        exact (inj_image_family_props (Sum.inr : β → α ⊕ β) Sum.inr_injective
          (linkGraph F₂ y)).2.2.2.1 (hL₂ y) M hML hMatch
  · intro w₁ w₂ hwne
    cases w₁ with
    | inl x₁ =>
        cases w₂ with
        | inl x₂ =>
            have hxne : x₁ ≠ x₂ := fun h => hwne (by rw [h])
            change pairDegree (L₁ ∪ L₂) (Sum.inl x₁) (Sum.inl x₂) ≤ D
            rw [pairDegree_union_eq_left (fun T' h2 => hNoInlInL₂ T' h2 x₁),
              p₁.2.2.2.2.2 x₁ x₂]
            exact hP₁ x₁ x₂ hxne
        | inr y₂ =>
            have hZero : pairDegree (sumFamily F₁ F₂) (Sum.inl x₁) (Sum.inr y₂) = 0 := by
              dsimp [pairDegree, sumFamily]
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro T' hT'
              rcases Finset.mem_filter.mp hT' with ⟨hU, hx, hy⟩
              rcases Finset.mem_union.mp hU with h1 | h2
              · exact hNoInrInL₁ T' h1 y₂ hy
              · exact hNoInlInL₂ T' h2 x₁ hx
            rw [hZero]; exact Nat.zero_le D
    | inr y₁ =>
        cases w₂ with
        | inl x₂ =>
            have hZero : pairDegree (sumFamily F₁ F₂) (Sum.inr y₁) (Sum.inl x₂) = 0 := by
              dsimp [pairDegree, sumFamily]
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro T' hT'
              rcases Finset.mem_filter.mp hT' with ⟨hU, hy, hx⟩
              rcases Finset.mem_union.mp hU with h1 | h2
              · exact hNoInrInL₁ T' h1 y₁ hy
              · exact hNoInlInL₂ T' h2 x₂ hx
            rw [hZero]; exact Nat.zero_le D
        | inr y₂ =>
            have hyne : y₁ ≠ y₂ := fun h => hwne (by rw [h])
            change pairDegree (L₁ ∪ L₂) (Sum.inr y₁) (Sum.inr y₂) ≤ D
            rw [pairDegree_union_eq_right (fun T' h1 => hNoInrInL₁ T' h1 y₁),
              p₂.2.2.2.2.2 y₁ y₂]
            exact hP₂ y₁ y₂ hyne

private abbrev ApexV (k : ℕ) := Option (Bool × Fin (2 * k + 1))

private def apexClique (k : ℕ) (b : Bool) : Finset (Finset (ApexV k)) :=
  ((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard 2).image
    (fun e => insert (none : ApexV k) (e.image (fun u => some (b, u))))

private def apexComponent (k : ℕ) : Finset (Finset (ApexV k)) :=
  apexClique k false ∪ apexClique k true

private lemma apexComponent_props {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (ApexV k) = 4 * k + 3 ∧
    IsThreeUniform (apexComponent k) ∧
    (apexComponent k).card = (2 * k) * (2 * k + 1) ∧
    (∀ M ⊆ apexComponent k, IsSetMatching M → M.card ≤ 1) ∧
    (∀ x : ApexV k, ∀ M ⊆ linkGraph (apexComponent k) x, IsSetMatching M → M.card ≤ 2 * k) ∧
    (∀ x₁ x₂ : ApexV k, x₁ ≠ x₂ → pairDegree (apexComponent k) x₁ x₂ ≤ 2 * k) := by
  have hVertCard : Fintype.card (ApexV k) = 4 * k + 3 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  have hClique3 : ∀ (b : Bool), IsThreeUniform (apexClique k b) := by
    intro b T hT
    rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩
    have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    have hInj : Function.Injective (fun u : Fin (2 * k + 1) => (some (b, u) : ApexV k)) :=
      fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2
    have hNotNone : (none : ApexV k) ∉ e.image (fun u => some (b, u)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
      cases hEq
    rw [Finset.card_insert_of_notMem hNotNone, Finset.card_image_of_injective e hInj, he2]
  have hCliqueCard : ∀ b : Bool, (apexClique k b).card = k * (2 * k + 1) := by
    intro b
    dsimp [apexClique]
    have hInj : Function.Injective (fun u : Fin (2 * k + 1) => (some (b, u) : ApexV k)) :=
      fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
      have hmul : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
      rw [hmul]; omega
    · intro e₁ _ e₂ _ hEq
      have hNot₁ : (none : ApexV k) ∉ e₁.image (fun u => some (b, u)) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, h⟩; cases h
      have hNot₂ : (none : ApexV k) ∉ e₂.image (fun u => some (b, u)) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, h⟩; cases h
      have hImEq : e₁.image (fun u => (some (b, u) : ApexV k)) =
          e₂.image (fun u => (some (b, u) : ApexV k)) := by
        dsimp at hEq
        rw [← Finset.erase_insert hNot₁, ← Finset.erase_insert hNot₂, hEq]
      ext u
      constructor
      · intro hu
        have : (some (b, u) : ApexV k) ∈ e₁.image (fun v => some (b, v)) :=
          Finset.mem_image_of_mem _ hu
        rw [hImEq] at this
        rcases Finset.mem_image.mp this with ⟨v, hv, hEqV⟩
        rwa [← hInj hEqV]
      · intro hu
        have : (some (b, u) : ApexV k) ∈ e₂.image (fun v => some (b, v)) :=
          Finset.mem_image_of_mem _ hu
        rw [← hImEq] at this
        rcases Finset.mem_image.mp this with ⟨v, hv, hEqV⟩
        rwa [← hInj hEqV]
  have hNoneMem : ∀ T ∈ apexComponent k, (none : ApexV k) ∈ T := by
    intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2 <;>
    · rcases Finset.mem_image.mp ‹_› with ⟨e, _, rfl⟩
      exact Finset.mem_insert_self _ _
  have h3A : IsThreeUniform (apexComponent k) := by
    intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · exact hClique3 false T h1
    · exact hClique3 true T h2
  refine ⟨hVertCard, h3A, ?_, ?_, ?_, ?_⟩
  · have hDisj : Disjoint (apexClique k false) (apexClique k true) := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e₂, _, hEq⟩
      have hne₁ : e₁.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp he₁).2]; omega)
      obtain ⟨u, hu⟩ := hne₁
      have hIn : (some (false, u) : ApexV k) ∈
          insert (none : ApexV k) (e₂.image (fun v => some (true, v))) := by
        rw [hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
      simp only [Finset.mem_insert, Finset.mem_image] at hIn
      rcases hIn with h | ⟨v, _, h⟩ <;> cases h
    dsimp [apexComponent]
    rw [Finset.card_union_of_disjoint hDisj, hCliqueCard false, hCliqueCard true]
    ring
  · intro M hMA hMatch
    exact matching_card_le_one_of_common_elem (none : ApexV k) hMatch
      (fun T hT => hNoneMem T (hMA hT))
  · intro x M hML hMatch
    cases x with
    | none =>
        let E_f := (linkGraph (apexComponent k) none).filter
          (fun e => e ⊆ (Finset.univ : Finset (Fin (2 * k + 1))).image (fun u => some (false, u)))
        let E_t := (linkGraph (apexComponent k) none).filter
          (fun e => e ⊆ (Finset.univ : Finset (Fin (2 * k + 1))).image (fun u => some (true, u)))
        have hSub : M ⊆ E_f ∪ E_t := by
          intro e' he'
          have heL := hML he'
          rcases Finset.mem_image.mp heL with ⟨T, hTf, rfl⟩
          rcases Finset.mem_filter.mp hTf with ⟨hTA, _⟩
          rcases Finset.mem_union.mp hTA with h1 | h2
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heL, ?_⟩)
            rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩
            intro z hz
            rcases Finset.mem_erase.mp hz with ⟨hzN, hzI⟩
            rcases Finset.mem_insert.mp hzI with rfl | hzIm
            · exfalso; exact hzN rfl
            · rcases Finset.mem_image.mp hzIm with ⟨u, _, rfl⟩
              exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heL, ?_⟩)
            rcases Finset.mem_image.mp h2 with ⟨e, _, rfl⟩
            intro z hz
            rcases Finset.mem_erase.mp hz with ⟨hzN, hzI⟩
            rcases Finset.mem_insert.mp hzI with rfl | hzIm
            · exfalso; exact hzN rfl
            · rcases Finset.mem_image.mp hzIm with ⟨u, _, rfl⟩
              exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
        have hBound : ∀ (b : Bool) (Mb : Finset (Finset (ApexV k))),
            Mb ⊆ (linkGraph (apexComponent k) none).filter
              (fun e => e ⊆ (Finset.univ : Finset (Fin (2 * k + 1))).image (fun u => some (b, u))) →
            IsSetMatching Mb → Mb.card ≤ k := by
          intro b Mb hMb hMatchB
          let Ub := (Finset.univ : Finset (Fin (2 * k + 1))).image
            (fun u => (some (b, u) : ApexV k))
          have hUbCard : Ub.card = 2 * k + 1 := by
            rw [Finset.card_image_of_injective _
              (fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2),
              Finset.card_univ, Fintype.card_fin]
          have hmul := matching_mul_card_le_support (k := 2) (U := Ub) hMatchB
            (fun e he => linkGraph_mem_card h3A none (Finset.mem_filter.mp (hMb he)).1)
            (fun e he => (Finset.mem_filter.mp (hMb he)).2)
          rw [hUbCard] at hmul; omega
        have hsum := matching_card_union_le (b₁ := k) (b₂ := k) hSub hMatch
          (hBound false) (hBound true)
        omega
    | some bu =>
        have h1 : M.card ≤ 1 :=
          matching_card_le_one_of_common_elem (none : ApexV k) hMatch (fun e' he' => by
            rcases Finset.mem_image.mp (hML he') with ⟨T, hTf, rfl⟩
            exact Finset.mem_erase.mpr ⟨by simp, hNoneMem T (Finset.mem_filter.mp hTf).1⟩)
        omega
  · have hNoneSome : ∀ (b : Bool) (u : Fin (2 * k + 1)),
        pairDegree (apexComponent k) none (some (b, u)) ≤ 2 * k := by
      intro b u
      let S_T := (apexComponent k).filter (fun T => (none : ApexV k) ∈ T ∧ some (b, u) ∈ T)
      let U_rem : Finset (Fin (2 * k + 1)) := (Finset.univ : Finset (Fin (2 * k + 1))).erase u
      have hUremCard : U_rem.card = 2 * k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        omega
      have hExistsOther : ∀ T ∈ S_T, ∃ v ∈ U_rem, T = {none, some (b, u), some (b, v)} := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTA, _, huT⟩
        rcases Finset.mem_union.mp hTA with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_image] at huT
          rcases huT with h | ⟨u', hu'e, hEq⟩
          · cases h
          · cases Option.some.inj hEq
            have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
            rcases Finset.mem_insert.mp hu'e with rfl | hy
            · refine ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩, ?_⟩
              ext z; simp [Finset.mem_insert, Finset.mem_singleton]
            · rw [Finset.mem_singleton] at hy; subst hy
              refine ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩, ?_⟩
              ext z; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
        · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_image] at huT
          rcases huT with h | ⟨u', hu'e, hEq⟩
          · cases h
          · cases Option.some.inj hEq
            have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
            rcases Finset.mem_insert.mp hu'e with rfl | hy
            · refine ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩, ?_⟩
              ext z; simp [Finset.mem_insert, Finset.mem_singleton]
            · rw [Finset.mem_singleton] at hy; subst hy
              refine ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩, ?_⟩
              ext z; simp [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hSubIm : S_T ⊆ U_rem.image (fun v => ({none, some (b, u), some (b, v)} : Finset (ApexV k))) := by
        intro T hT
        obtain ⟨v, hv, rfl⟩ := hExistsOther T hT
        exact Finset.mem_image_of_mem _ hv
      calc
        pairDegree (apexComponent k) none (some (b, u)) = S_T.card := rfl
        _ ≤ (U_rem.image _).card := Finset.card_le_card hSubIm
        _ ≤ U_rem.card := Finset.card_image_le
        _ = 2 * k := hUremCard
    intro x₁ x₂ hxne
    cases x₁ with
    | none =>
        cases x₂ with
        | none => exfalso; exact hxne rfl
        | some bu => exact hNoneSome bu.1 bu.2
    | some bu₁ =>
        cases x₂ with
        | none =>
            have hSymm : pairDegree (apexComponent k) (some bu₁) none =
                pairDegree (apexComponent k) none (some bu₁) := by
              dsimp [pairDegree]
              apply congrArg Finset.card; ext T; simp [and_comm]
            rw [hSymm]; exact hNoneSome bu₁.1 bu₁.2
        | some bu₂ =>
            have hLe1 : pairDegree (apexComponent k) (some bu₁) (some bu₂) ≤ 1 := by
              dsimp [pairDegree]
              rw [Finset.card_le_one]
              intro T₁ h₁ T₂ h₂
              rcases Finset.mem_filter.mp h₁ with ⟨hTA₁, hx₁T₁, hx₂T₁⟩
              rcases Finset.mem_filter.mp h₂ with ⟨hTA₂, hx₁T₂, hx₂T₂⟩
              have hSub₁ : ({none, some bu₁, some bu₂} : Finset (ApexV k)) ⊆ T₁ := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact hNoneMem T₁ hTA₁
                · exact hx₁T₁
                · exact hx₂T₁
              have hSub₂ : ({none, some bu₁, some bu₂} : Finset (ApexV k)) ⊆ T₂ := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact hNoneMem T₂ hTA₂
                · exact hx₁T₂
                · exact hx₂T₂
              have hCard3 : ({none, some bu₁, some bu₂} : Finset (ApexV k)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair hxne]
              have hEq₁ := Finset.eq_of_subset_of_card_le hSub₁ (by rw [h3A T₁ hTA₁, hCard3])
              have hEq₂ := Finset.eq_of_subset_of_card_le hSub₂ (by rw [h3A T₂ hTA₂, hCard3])
              exact hEq₁.symm.trans hEq₂
            omega

private abbrev DesignV (k : ℕ) := Fin (2 * k + 1) × Bool

private def distMod (k : ℕ) (i j : Fin (2 * k + 1)) : ℕ :=
  (j.val + (2 * k + 1) - i.val) % (2 * k + 1)

private def isArc (k : ℕ) (i j : Fin (2 * k + 1)) : Bool :=
  decide (1 ≤ distMod k i j ∧ distMod k i j ≤ k)

private lemma isArc_irrefl (k : ℕ) (i : Fin (2 * k + 1)) : isArc k i i = false := by
  have hd : distMod k i i = 0 := by
    dsimp [distMod]
    have : i.val + (2 * k + 1) - i.val = 2 * k + 1 := by omega
    rw [this, Nat.mod_self]
  simp [isArc, hd]

private lemma isArc_trichotomy {k : ℕ} {i j : Fin (2 * k + 1)} (hij : i ≠ j) :
    (isArc k i j = true ∧ isArc k j i = false) ∨
    (isArc k i j = false ∧ isArc k j i = true) := by
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  have hsum : 1 ≤ distMod k i j ∧ distMod k i j ≤ 2 * k ∧
      1 ≤ distMod k j i ∧ distMod k j i ≤ 2 * k ∧
      distMod k i j + distMod k j i = 2 * k + 1 := by
    dsimp [distMod]
    by_cases hlt : i.val < j.val
    · have h1 : (j.val + (2 * k + 1) - i.val) % (2 * k + 1) = j.val - i.val := by
        have : j.val + (2 * k + 1) - i.val = (j.val - i.val) + (2 * k + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + (2 * k + 1) - j.val) % (2 * k + 1) = i.val + (2 * k + 1) - j.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    · have hgt : j.val < i.val := by omega
      have h1 : (j.val + (2 * k + 1) - i.val) % (2 * k + 1) = j.val + (2 * k + 1) - i.val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (i.val + (2 * k + 1) - j.val) % (2 * k + 1) = i.val - j.val := by
        have : i.val + (2 * k + 1) - j.val = (i.val - j.val) + (2 * k + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
  by_cases hle : distMod k i j ≤ k
  · left
    simp only [isArc, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · right
    simp only [isArc, decide_eq_true_eq, decide_eq_false_iff_not]
    omega

private lemma card_filter_isArc (k : ℕ) (i : Fin (2 * k + 1)) :
    ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun j => isArc k i j = true)).card = k := by
  let step : Fin k → Fin (2 * k + 1) :=
    fun d => ⟨(i.val + d.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hDistStep : ∀ d : Fin k, distMod k i (step d) = d.val + 1 := by
    intro d
    dsimp [distMod, step]
    have hi := i.isLt
    have hd := d.isLt
    by_cases hlt : i.val + d.val + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt]
      have : i.val + d.val + 1 + (2 * k + 1) - i.val = (d.val + 1) + (2 * k + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hsub : (i.val + d.val + 1) % (2 * k + 1) = i.val + d.val + 1 - (2 * k + 1) := by
        have hEq : i.val + d.val + 1 = (i.val + d.val + 1 - (2 * k + 1)) + (2 * k + 1) := by omega
        conv_lhs => rw [hEq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : (i.val + d.val + 1 - (2 * k + 1)) + (2 * k + 1) - i.val = d.val + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  symm
  calc
    k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
    _ = ((Finset.univ : Finset (Fin (2 * k + 1))).filter (fun j => isArc k i j = true)).card := by
      refine Finset.card_bij (fun d _ => step d) ?_ ?_ ?_
      · intro d _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [isArc, decide_eq_true_eq, hDistStep d]
        omega
      · intro d₁ _ d₂ _ hEq
        have h1 := hDistStep d₁
        have h2 := hDistStep d₂
        rw [hEq] at h1
        exact Fin.ext (by omega)
      · intro j hj
        have hArc : 1 ≤ distMod k i j ∧ distMod k i j ≤ k := by
          simpa [isArc, decide_eq_true_eq] using (Finset.mem_filter.mp hj).2
        let d : Fin k := ⟨distMod k i j - 1, by omega⟩
        refine ⟨d, Finset.mem_univ d, Fin.ext ?_⟩
        dsimp [step, d, distMod]
        have hi := i.isLt
        have hj' := j.isLt
        by_cases hle : i.val ≤ j.val
        · have hne : i.val < j.val := by
            by_contra heq
            have hij : i = j := Fin.ext (by omega)
            subst hij
            have := isArc_irrefl k i
            have hj2 := (Finset.mem_filter.mp hj).2
            rw [this] at hj2; cases hj2
          have h1 : (j.val + (2 * k + 1) - i.val) % (2 * k + 1) = j.val - i.val := by
            have : j.val + (2 * k + 1) - i.val = (j.val - i.val) + (2 * k + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : i.val + (j.val - i.val - 1) + 1 = j.val := by omega
          rw [this, Nat.mod_eq_of_lt hj']
        · have h1 : (j.val + (2 * k + 1) - i.val) % (2 * k + 1) = j.val + (2 * k + 1) - i.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : i.val + (j.val + (2 * k + 1) - i.val - 1) + 1 = j.val + (2 * k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj']

private def signedTriples (k : ℕ) : Finset (Finset (DesignV k)) :=
  ((Finset.univ : Finset (DesignV k)).powersetCard 3).filter (fun T =>
    (T.image Prod.fst).card = 3 ∧ (T.filter (fun p => p.2 = true)).card % 2 = 0)

private def mkTourTriple {k : ℕ} (i j : Fin (2 * k + 1)) (b : Bool) : Finset (DesignV k) :=
  {(i, false), (i, true), (j, b)}

private def tourTriples (k : ℕ) : Finset (Finset (DesignV k)) :=
  (((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
      (fun p => isArc k p.1 p.2 = true)) ×ˢ (Finset.univ : Finset Bool)).image
    (fun x => mkTourTriple x.1.1 x.1.2 x.2)

private def designBlock (k : ℕ) : Finset (Finset (DesignV k)) :=
  signedTriples k ∪ tourTriples k

private lemma mkTourTriple_card_and_fst {k : ℕ} {i j : Fin (2 * k + 1)}
    (hij : i ≠ j) (b : Bool) :
    (mkTourTriple i j b).card = 3 ∧ ((mkTourTriple i j b).image Prod.fst).card = 2 := by
  constructor
  · dsimp [mkTourTriple]
    have h1 : ((i, false) : DesignV k) ≠ (i, true) := by simp
    have h2 : ((i, false) : DesignV k) ≠ (j, b) := fun h => hij (Prod.mk.inj h).1
    have h3 : ((i, true) : DesignV k) ≠ (j, b) := fun h => hij (Prod.mk.inj h).1
    rw [Finset.card_insert_of_notMem, Finset.card_pair h3]
    simp [h1, h2]
  · have hIm : (mkTourTriple i j b).image Prod.fst = {i, j} := by
      ext u
      simp [mkTourTriple]
    rw [hIm, Finset.card_pair hij]

private lemma designBlock_isThreeUniform (k : ℕ) : IsThreeUniform (designBlock k) := by
  intro T hT
  rcases Finset.mem_union.mp hT with h1 | h2
  · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
  · rcases Finset.mem_image.mp h2 with ⟨⟨⟨i, j⟩, b⟩, hmem, rfl⟩
    have hArc : isArc k i j = true := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
    have hij : i ≠ j := fun h => by subst h; rw [isArc_irrefl] at hArc; cases hArc
    exact (mkTourTriple_card_and_fst hij b).1

private lemma disjoint_signed_tour (k : ℕ) : Disjoint (signedTriples k) (tourTriples k) := by
  rw [Finset.disjoint_left]
  intro T h1 h2
  have hc3 : (T.image Prod.fst).card = 3 := (Finset.mem_filter.mp h1).2.1
  rcases Finset.mem_image.mp h2 with ⟨⟨⟨i, j⟩, b⟩, hmem, rfl⟩
  have hArc : isArc k i j = true := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
  have hij : i ≠ j := fun h => by subst h; rw [isArc_irrefl] at hArc; cases hArc
  have hc2 := (mkTourTriple_card_and_fst hij b).2
  rw [hc2] at hc3
  omega

private lemma mkTourTriple_eq_iff {k : ℕ} {i₁ j₁ i₂ j₂ : Fin (2 * k + 1)} {b₁ b₂ : Bool}
    (hne₁ : i₁ ≠ j₁) (hne₂ : i₂ ≠ j₂) :
    mkTourTriple i₁ j₁ b₁ = mkTourTriple i₂ j₂ b₂ ↔ i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ := by
  constructor
  · intro hEq
    have hIf : ((i₁, false) : DesignV k) ∈ mkTourTriple i₂ j₂ b₂ := by
      rw [← hEq]; simp [mkTourTriple]
    have hIt : ((i₁, true) : DesignV k) ∈ mkTourTriple i₂ j₂ b₂ := by
      rw [← hEq]; simp [mkTourTriple]
    simp only [mkTourTriple, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hIf hIt
    have hi : i₁ = i₂ := by
      rcases hIf with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, hb⟩
      · exact h
      · cases h
      · rcases hIt with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hb'⟩
        · exact h'
        · exact h'
        · rw [← hb] at hb'; cases hb'
    subst hi
    have hj : ((j₁, b₁) : DesignV k) ∈ mkTourTriple i₁ j₂ b₂ := by
      rw [← hEq]; simp [mkTourTriple]
    simp only [mkTourTriple, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hj
    rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hjEq, hbEq⟩
    · exfalso; exact hne₁ h.symm
    · exfalso; exact hne₁ h.symm
    · exact ⟨rfl, hjEq, hbEq⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma bool_parity_three_iff (b₁ b₂ b₃ : Bool) :
    ((if b₁ = true then 1 else 0) + (if b₂ = true then 1 else 0) +
      (if b₃ = true then 1 else 0)) % 2 = 0 ↔ b₃ = xor b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private lemma designBlock_pairDegree_eq {k : ℕ} (hk : 1 ≤ k)
    (p q : DesignV k) (hpq : p ≠ q) :
    pairDegree (designBlock k) p q = 2 * k := by
  have hSplit : pairDegree (designBlock k) p q =
      pairDegree (signedTriples k) p q + pairDegree (tourTriples k) p q := by
    dsimp [pairDegree, designBlock]
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (disjoint_signed_tour k)
  rw [hSplit]
  by_cases hfst : p.1 = q.1
  · have hSigned0 : pairDegree (signedTriples k) p q = 0 := by
      dsimp [pairDegree]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTs, hpT, hqT⟩
      have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTs).1).2
      have hIm3 : (T.image Prod.fst).card = 3 := (Finset.mem_filter.mp hTs).2.1
      have hSub : ({p, q} : Finset (DesignV k)) ⊆ T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hpT
        · rw [Finset.mem_singleton] at hz'; subst hz'; exact hqT
      have hSdiff1 : (T \ {p, q}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hSub
        rw [hT3, Finset.card_pair hpq] at this; omega
      obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hSdiff1
      have hTeq : T = {p, q, r} := by
        ext z
        constructor
        · intro hz
          by_cases hzp : z = p
          · subst hzp; simp
          · by_cases hzq : z = q
            · subst hzq; simp
            · have : z ∈ T \ {p, q} := by simp [hz, hzp, hzq]
              rw [hrEq, Finset.mem_singleton] at this
              rw [this]; simp
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | hzr
          · exact hpT
          · exact hqT
          · rw [hzr]
            have : r ∈ T \ {p, q} := by rw [hrEq]; exact Finset.mem_singleton_self r
            exact (Finset.mem_sdiff.mp this).1
      have hImSub : T.image Prod.fst ⊆ {p.1, r.1} := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
        rw [hTeq] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · simp
        · simp [hfst]
        · simp
      have hle2 : (T.image Prod.fst).card ≤ 2 :=
        (Finset.card_le_card hImSub).trans (Finset.card_le_two)
      omega
    have hTour2k : pairDegree (tourTriples k) p q = 2 * k := by
      let i := p.1
      have hSetPQ : ({p, q} : Finset (DesignV k)) = {(i, false), (i, true)} := by
        rcases p with ⟨ip, bp⟩
        rcases q with ⟨iq, bq⟩
        dsimp [i] at hfst ⊢
        subst hfst
        cases bp <;> cases bq
        · exfalso; exact hpq rfl
        · rfl
        · ext z; simp [or_comm]
        · exfalso; exact hpq rfl
      have hMemPQ : ∀ T : Finset (DesignV k),
          (p ∈ T ∧ q ∈ T) ↔ ((i, false) ∈ T ∧ (i, true) ∈ T) := by
        intro T
        have hiff : ({p, q} : Finset (DesignV k)) ⊆ T ↔
            ({(i, false), (i, true)} : Finset (DesignV k)) ⊆ T := by rw [hSetPQ]
        simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hiff
      let J := ((Finset.univ : Finset (Fin (2 * k + 1))).filter
        (fun j => isArc k i j = true)) ×ˢ (Finset.univ : Finset Bool)
      have hJcard : J.card = 2 * k := by
        dsimp [J]
        rw [Finset.card_product, card_filter_isArc k i]
        change k * 2 = 2 * k
        ring
      have hBijJ : J.card = pairDegree (tourTriples k) p q := by
        dsimp [pairDegree]
        refine Finset.card_bij (fun jb _ => mkTourTriple i jb.1 jb.2) ?_ ?_ ?_
        · intro jb hjb
          have hArc : isArc k i jb.1 = true :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hjb).1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨((i, jb.1), jb.2), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hArc⟩, Finset.mem_univ _⟩, rfl⟩, ?_⟩
          rw [hMemPQ]; simp [mkTourTriple]
        · intro jb₁ h₁ jb₂ h₂ hEq
          have hArc₁ : isArc k i jb₁.1 = true :=
            (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
          have hArc₂ : isArc k i jb₂.1 = true :=
            (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
          have hne₁ : i ≠ jb₁.1 := fun h => by rw [← h, isArc_irrefl] at hArc₁; cases hArc₁
          have hne₂ : i ≠ jb₂.1 := fun h => by rw [← h, isArc_irrefl] at hArc₂; cases hArc₂
          obtain ⟨_, hj, hb⟩ := (mkTourTriple_eq_iff hne₁ hne₂).mp hEq
          exact Prod.ext hj hb
        · intro T hT
          rcases Finset.mem_filter.mp hT with ⟨hTt, hpqT⟩
          rw [hMemPQ] at hpqT
          rcases Finset.mem_image.mp hTt with ⟨⟨⟨u, v⟩, c⟩, hmem, rfl⟩
          have hArc : isArc k u v = true :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
          have huv : u ≠ v := fun h => by subst h; rw [isArc_irrefl] at hArc; cases hArc
          rcases hpqT with ⟨hIf, hIt⟩
          simp only [mkTourTriple, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hIf hIt
          have hui : i = u := by
            rcases hIf with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, hc⟩
            · exact h
            · cases h
            · rcases hIt with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hc'⟩
              · exact h'
              · exact h'
              · rw [← hc] at hc'; cases hc'
          subst hui
          exact ⟨(v, c), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hArc⟩, Finset.mem_univ _⟩, rfl⟩
      exact hBijJ.symm.trans hJcard
    rw [hSigned0, hTour2k, Nat.zero_add]
  · have hSigned : pairDegree (signedTriples k) p q = 2 * k - 1 := by
      let L := ((Finset.univ : Finset (Fin (2 * k + 1))).erase p.1).erase q.1
      have hLcard : L.card = 2 * k - 1 := by
        have hqIn : q.1 ∈ (Finset.univ : Finset (Fin (2 * k + 1))).erase p.1 :=
          Finset.mem_erase.mpr ⟨Ne.symm hfst, Finset.mem_univ q.1⟩
        rw [Finset.card_erase_of_mem hqIn, Finset.card_erase_of_mem (Finset.mem_univ p.1),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hLcard]
      dsimp [pairDegree]
      symm
      refine Finset.card_bij (fun l _ => ({p, q, (l, xor p.2 q.2)} : Finset (DesignV k))) ?_ ?_ ?_
      · intro l hl
        have hlq : l ≠ q.1 := (Finset.mem_erase.mp hl).1
        have hlp : l ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        let r : DesignV k := (l, xor p.2 q.2)
        have hpr : p ≠ r := fun h => hlp (congrArg Prod.fst h).symm
        have hqr : q ≠ r := fun h => hlq (congrArg Prod.fst h).symm
        have hCardT : ({p, q, r} : Finset (DesignV k)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hqr]
          simp [hpq, hpr]
        have hImT : (({p, q, r} : Finset (DesignV k)).image Prod.fst).card = 3 := by
          have hImEq : ({p, q, r} : Finset (DesignV k)).image Prod.fst = {p.1, q.1, l} := by
            ext u; simp [r]
          rw [hImEq, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hlq)]
          simp [hfst, Ne.symm hlp]
        have hParT : (({p, q, r} : Finset (DesignV k)).filter (fun x => x.2 = true)).card % 2 = 0 := by
          have hNotP : p ∉ ({q, r} : Finset (DesignV k)) := by simp [hpq, hpr]
          have hNotQ : q ∉ ({r} : Finset (DesignV k)) := by simp [hqr]
          have hSum : (({p, q, r} : Finset (DesignV k)).filter (fun x => x.2 = true)).card =
              (if p.2 = true then 1 else 0) + (if q.2 = true then 1 else 0) +
              (if xor p.2 q.2 = true then 1 else 0) := by
            rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
            rcases p with ⟨ip, bp⟩; rcases q with ⟨iq, bq⟩
            dsimp [r] at hNotP hNotQ ⊢
            cases bp <;> cases bq <;>
              simp [Finset.card_insert_of_notMem, hfst, Ne.symm hlp, Ne.symm hlq]
          rw [hSum]
          exact (bool_parity_three_iff p.2 q.2 (xor p.2 q.2)).mpr rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCardT⟩, hImT, hParT⟩, ?_⟩
        simp
      · intro l₁ hl₁ l₂ hl₂ hEq
        have hl₁q : l₁ ≠ q.1 := (Finset.mem_erase.mp hl₁).1
        have hl₁p : l₁ ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl₁).2).1
        have hIn : ((l₁, xor p.2 q.2) : DesignV k) ∈ ({p, q, (l₂, xor p.2 q.2)} : Finset (DesignV k)) := by
          rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with h | h | h
        · exfalso; exact hl₁p (congrArg Prod.fst h)
        · exfalso; exact hl₁q (congrArg Prod.fst h)
        · exact (Prod.mk.inj h).1
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTs, hpT, hqT⟩
        rcases Finset.mem_filter.mp hTs with ⟨hTp3, hIm3, hPar⟩
        have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hTp3).2
        have hSub : ({p, q} : Finset (DesignV k)) ⊆ T := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hpT
          · rw [Finset.mem_singleton] at hz'; subst hz'; exact hqT
        have hSdiff1 : (T \ {p, q}).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hSub
          rw [hT3, Finset.card_pair hpq] at this; omega
        obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hSdiff1
        have hrNot : r ∉ ({p, q} : Finset (DesignV k)) := by
          have : r ∈ T \ {p, q} := by rw [hrEq]; exact Finset.mem_singleton_self r
          exact (Finset.mem_sdiff.mp this).2
        have hpr : p ≠ r := fun h => hrNot (by simp [h])
        have hqr : q ≠ r := fun h => hrNot (by simp [h])
        have hTeq : T = {p, q, r} := by
          ext z
          constructor
          · intro hz
            by_cases hzp : z = p
            · subst hzp; simp
            · by_cases hzq : z = q
              · subst hzq; simp
              · have : z ∈ T \ {p, q} := by simp [hz, hzp, hzq]
                rw [hrEq, Finset.mem_singleton] at this
                rw [this]; simp
          · intro hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | hzr
            · exact hpT
            · exact hqT
            · rw [hzr]
              have : r ∈ T \ {p, q} := by rw [hrEq]; exact Finset.mem_singleton_self r
              exact (Finset.mem_sdiff.mp this).1
        have hrp1 : r.1 ≠ p.1 := by
          intro hEq1
          have hImSub : T.image Prod.fst ⊆ {p.1, q.1} := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
            rw [hTeq] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> simp [hEq1]
          have := (Finset.card_le_card hImSub).trans Finset.card_le_two
          omega
        have hrq1 : r.1 ≠ q.1 := by
          intro hEq1
          have hImSub : T.image Prod.fst ⊆ {p.1, q.1} := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
            rw [hTeq] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> simp [hEq1]
          have := (Finset.card_le_card hImSub).trans Finset.card_le_two
          omega
        have hr2 : r.2 = xor p.2 q.2 := by
          rw [hTeq] at hPar
          have hSum : (({p, q, r} : Finset (DesignV k)).filter (fun x => x.2 = true)).card =
              (if p.2 = true then 1 else 0) + (if q.2 = true then 1 else 0) +
              (if r.2 = true then 1 else 0) := by
            rcases p with ⟨ip, bp⟩; rcases q with ⟨iq, bq⟩; rcases r with ⟨ir, br⟩
            dsimp at hfst hrp1 hrq1 ⊢
            cases bp <;> cases bq <;> cases br <;>
              simp [Finset.filter_insert, Finset.filter_singleton,
                Finset.card_insert_of_notMem, hfst, Ne.symm hrp1, Ne.symm hrq1]
          rw [hSum] at hPar
          exact (bool_parity_three_iff p.2 q.2 r.2).mp hPar
        refine ⟨r.1, Finset.mem_erase.mpr ⟨hrq1, Finset.mem_erase.mpr ⟨hrp1, Finset.mem_univ _⟩⟩, ?_⟩
        rcases r with ⟨ir, br⟩
        dsimp at hr2
        rw [← hr2, ← hTeq]
    have hTour1 : pairDegree (tourTriples k) p q = 1 := by
      dsimp [pairDegree]
      rcases isArc_trichotomy hfst with ⟨hPQ, hQP⟩ | ⟨hPQ, hQP⟩
      · have hSing : (tourTriples k).filter (fun T => p ∈ T ∧ q ∈ T) =
            {mkTourTriple p.1 q.1 q.2} := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hTt, hpT, hqT⟩
            rcases Finset.mem_image.mp hTt with ⟨⟨⟨u, v⟩, c⟩, hmem, rfl⟩
            have hArc : isArc k u v = true :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
            simp only [mkTourTriple, Finset.mem_insert, Finset.mem_singleton] at hpT hqT
            have hp_uv : p.1 = u ∨ p.1 = v := by
              rcases hpT with h | h | h <;> simp [congrArg Prod.fst h]
            have hq_uv : q.1 = u ∨ q.1 = v := by
              rcases hqT with h | h | h <;> simp [congrArg Prod.fst h]
            rcases hp_uv with rfl | rfl
            · rcases hq_uv with hEq | rfl
              · exfalso; exact hfst hEq.symm
              · rcases hqT with h | h | h
                · exfalso; exact hfst (congrArg Prod.fst h).symm
                · exfalso; exact hfst (congrArg Prod.fst h).symm
                · rw [← (Prod.mk.inj h).2]
            · rcases hq_uv with rfl | hEq
              · rw [hQP] at hArc; cases hArc
              · exfalso; exact hfst hEq.symm
          · rintro rfl
            refine ⟨Finset.mem_image.mpr ⟨((p.1, q.1), q.2), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPQ⟩, Finset.mem_univ _⟩, rfl⟩, ?_, ?_⟩
            · rcases p with ⟨ip, bp⟩; cases bp <;> simp [mkTourTriple]
            · rcases q with ⟨iq, bq⟩; simp [mkTourTriple]
        rw [hSing, Finset.card_singleton]
      · have hSing : (tourTriples k).filter (fun T => p ∈ T ∧ q ∈ T) =
            {mkTourTriple q.1 p.1 p.2} := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hTt, hpT, hqT⟩
            rcases Finset.mem_image.mp hTt with ⟨⟨⟨u, v⟩, c⟩, hmem, rfl⟩
            have hArc : isArc k u v = true :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
            simp only [mkTourTriple, Finset.mem_insert, Finset.mem_singleton] at hpT hqT
            have hp_uv : p.1 = u ∨ p.1 = v := by
              rcases hpT with h | h | h <;> simp [congrArg Prod.fst h]
            have hq_uv : q.1 = u ∨ q.1 = v := by
              rcases hqT with h | h | h <;> simp [congrArg Prod.fst h]
            rcases hq_uv with rfl | rfl
            · rcases hp_uv with hEq | rfl
              · exfalso; exact hfst hEq
              · rcases hpT with h | h | h
                · exfalso; exact hfst (Prod.mk.inj h).1
                · exfalso; exact hfst (Prod.mk.inj h).1
                · rw [← (Prod.mk.inj h).2]
            · rcases hp_uv with rfl | hEq
              · rw [hPQ] at hArc; cases hArc
              · exfalso; exact hfst hEq
          · rintro rfl
            refine ⟨Finset.mem_image.mpr ⟨((q.1, p.1), p.2), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQP⟩, Finset.mem_univ _⟩, rfl⟩, ?_, ?_⟩
            · rcases p with ⟨ip, bp⟩; simp [mkTourTriple]
            · rcases q with ⟨iq, bq⟩; cases bq <;> simp [mkTourTriple]
        rw [hSing, Finset.card_singleton]
    rw [hSigned, hTour1]; omega

private lemma designBlock_props {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DesignV k) = 4 * k + 2 ∧
    IsThreeUniform (designBlock k) ∧
    (designBlock k).card = ((2 * k) * (2 * k + 1) * (4 * k + 1)) / 3 ∧
    (∀ M ⊆ designBlock k, IsSetMatching M → M.card ≤ (4 * k + 2) / 3) ∧
    (∀ x : DesignV k, ∀ M ⊆ linkGraph (designBlock k) x, IsSetMatching M → M.card ≤ 2 * k) ∧
    (∀ p q : DesignV k, p ≠ q → pairDegree (designBlock k) p q ≤ 2 * k) := by
  have hVert : Fintype.card (DesignV k) = 4 * k + 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have h3D : IsThreeUniform (designBlock k) := designBlock_isThreeUniform k
  refine ⟨hVert, h3D, ?_, ?_, ?_, ?_⟩
  · let P2 := (Finset.univ : Finset (DesignV k)).powersetCard 2
    have hP2card : P2.card = (2 * k + 1) * (4 * k + 1) := by
      dsimp [P2]
      rw [Finset.card_powersetCard, Finset.card_univ, hVert, Nat.choose_two_right]
      have hmul : (4 * k + 2) * (4 * k + 2 - 1) = 2 * ((2 * k + 1) * (4 * k + 1)) := by
        have : 4 * k + 2 - 1 = 4 * k + 1 := by omega
        rw [this]; ring
      rw [hmul]; omega
    have hSum1 : ∑ e ∈ P2, ((designBlock k).filter (fun T => e ⊆ T)).card =
        P2.card * (2 * k) := by
      calc
        ∑ e ∈ P2, ((designBlock k).filter (fun T => e ⊆ T)).card
            = ∑ e ∈ P2, (2 * k) := by
              refine Finset.sum_congr rfl ?_
              intro e he
              have he2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
              obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he2
              have hEqF : (designBlock k).filter (fun T => ({p, q} : Finset (DesignV k)) ⊆ T) =
                  (designBlock k).filter (fun T => p ∈ T ∧ q ∈ T) := by
                ext T
                simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
              rw [hEqF]
              exact designBlock_pairDegree_eq hk p q hpq
        _ = P2.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
    have hSum2 : ∑ e ∈ P2, ((designBlock k).filter (fun T => e ⊆ T)).card =
        (designBlock k).card * 3 := by
      calc
        ∑ e ∈ P2, ((designBlock k).filter (fun T => e ⊆ T)).card
            = ∑ e ∈ P2, ∑ T ∈ designBlock k, (if e ⊆ T then (1 : ℕ) else 0) := by
              refine Finset.sum_congr rfl (fun e _ => ?_)
              rw [Finset.card_filter]
        _ = ∑ T ∈ designBlock k, ∑ e ∈ P2, (if e ⊆ T then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ T ∈ designBlock k, (P2.filter (fun e => e ⊆ T)).card := by
              refine Finset.sum_congr rfl (fun T _ => ?_)
              rw [Finset.card_filter]
        _ = ∑ T ∈ designBlock k, 3 := by
              refine Finset.sum_congr rfl ?_
              intro T hT
              have hEqP : P2.filter (fun e => e ⊆ T) = T.powersetCard 2 := by
                ext e
                simp [P2, Finset.mem_powersetCard, and_comm]
              rw [hEqP, Finset.card_powersetCard, h3D T hT]
              decide
        _ = (designBlock k).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
    have hMul3 : (designBlock k).card * 3 = (2 * k) * (2 * k + 1) * (4 * k + 1) := by
      rw [← hSum2, hSum1, hP2card]; ring
    omega
  · intro M hMD hMatch
    have hmul := matching_mul_card_le_support (k := 3) (U := (Finset.univ : Finset (DesignV k)))
      hMatch (fun T hT => h3D T (hMD hT)) (fun _ _ => Finset.subset_univ _)
    rw [Finset.card_univ, hVert] at hmul; omega
  · intro x M hML hMatch
    let Ux := (Finset.univ : Finset (DesignV k)).erase x
    have hUxCard : Ux.card = 4 * k + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hVert]; omega
    have hmul := matching_mul_card_le_support (k := 2) (U := Ux) hMatch
      (fun e he => linkGraph_mem_card h3D x (hML he))
      (fun e he y hy => Finset.mem_erase.mpr
        ⟨fun h => not_mem_of_mem_linkGraph (hML he) (h ▸ hy), Finset.mem_univ y⟩)
    rw [hUxCard] at hmul; omega
  · intro p q hpq
    rw [designBlock_pairDegree_eq hk p q hpq]

private def ChainV (k : ℕ) : ℕ → Type
  | 0 => DesignV k
  | c + 1 => ChainV k c ⊕ ApexV k

private instance instFintypeChainV (k : ℕ) : (c : ℕ) → Fintype (ChainV k c)
  | 0 => inferInstanceAs (Fintype (DesignV k))
  | c + 1 => @instFintypeSum (ChainV k c) (ApexV k) (instFintypeChainV k c) inferInstance

private instance instDecidableEqChainV (k : ℕ) : (c : ℕ) → DecidableEq (ChainV k c)
  | 0 => inferInstanceAs (DecidableEq (DesignV k))
  | c + 1 => @instDecidableEqSum (ChainV k c) (ApexV k) (instDecidableEqChainV k c) inferInstance

private def chainFamily (k : ℕ) : (c : ℕ) → Finset (Finset (ChainV k c))
  | 0 => designBlock k
  | c + 1 => sumFamily (chainFamily k c) (apexComponent k)

private lemma chainFamily_props {k : ℕ} (hk : 1 ≤ k) :
    ∀ c : ℕ,
      Fintype.card (ChainV k c) = (4 * k + 2) + c * (4 * k + 3) ∧
      IsThreeUniform (chainFamily k c) ∧
      (chainFamily k c).card =
        ((2 * k) * (2 * k + 1) * (4 * k + 1)) / 3 + c * ((2 * k) * (2 * k + 1)) ∧
      (∀ M ⊆ chainFamily k c, IsSetMatching M → M.card ≤ (4 * k + 2) / 3 + c) ∧
      (∀ x : ChainV k c, ∀ M ⊆ linkGraph (chainFamily k c) x, IsSetMatching M → M.card ≤ 2 * k) ∧
      (∀ x y : ChainV k c, x ≠ y → pairDegree (chainFamily k c) x y ≤ 2 * k)
  | 0 => by
      obtain ⟨hV, h3, hC, hM, hL, hP⟩ := designBlock_props hk
      refine ⟨?_, h3, ?_, ?_, hL, hP⟩
      · change Fintype.card (DesignV k) = (4 * k + 2) + 0 * (4 * k + 3)
        rw [hV]; ring
      · change (designBlock k).card = _
        rw [hC]; ring
      · intro M hMF hMatch
        have hm := hM M hMF hMatch
        exact hm
  | c + 1 => by
      obtain ⟨hV, h3, hC, hM, hL, hP⟩ := chainFamily_props hk c
      obtain ⟨hVA, h3A, hCA, hMA, hLA, hPA⟩ := apexComponent_props hk
      have hs := sumFamily_props (D := 2 * k) (m₁ := (4 * k + 2) / 3 + c) (m₂ := 1)
        h3 h3A hM hMA hL hLA hP hPA
      refine ⟨?_, hs.1, ?_, ?_, hs.2.2.2.1, hs.2.2.2.2⟩
      · change Fintype.card (ChainV k c ⊕ ApexV k) = _
        rw [Fintype.card_sum, hV, hVA]; ring
      · change (sumFamily (chainFamily k c) (apexComponent k)).card = _
        rw [hs.2.1, hC, hCA]; ring
      · intro M hMS hMatch
        have hm : M.card ≤ (4 * k + 2) / 3 + c + 1 := hs.2.2.1 M hMS hMatch
        rwa [Nat.add_assoc] at hm

/-- **General Even-`D` Rank-3 Sunflower Lower Bound (`D = 2 * k ≥ 2`, `r = 2 * k + 1`):**
For every `k ≥ 1`, letting `D = 2 * k`, there exists a `3`-uniform `(D + 1)`-sunflower-free
family on `(2 * D + 2) + (D - (2 * D + 2) / 3) * (2 * D + 3)` vertices of exact cardinality
`(D * (D + 1) * (2 * D + 1)) / 3 + (D - (2 * D + 2) / 3) * (D * (D + 1))`. -/
theorem even_degree_sunflower_free_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    let D := 2 * k
    let N := (2 * D + 2) + (D - (2 * D + 2) / 3) * (2 * D + 3)
    ∃ F : Finset (Finset (Fin N)),
      IsThreeUniform F ∧
      IsSunflowerFree (D + 1) F ∧
      F.card = (D * (D + 1) * (2 * D + 1)) / 3 + (D - (2 * D + 2) / 3) * (D * (D + 1)) := by
  intro D N
  let c := D - (2 * D + 2) / 3
  obtain ⟨hV, h3₀, hC₀, hM₀, hL₀, hP₀⟩ := chainFamily_props hk c
  have hSF₀ : IsSunflowerFree (D + 1) (chainFamily k c) := by
    rw [isSunflowerFree_iff_three_obstructions (D := D) (by dsimp [D]; omega) h3₀]
    refine ⟨?_, hL₀, hP₀⟩
    intro M hMF hMatch
    have hm := hM₀ M hMF hMatch
    have hsum : (4 * k + 2) / 3 + c = D := by dsimp [c, D]; omega
    omega
  have hCardVN : Fintype.card (ChainV k c) = N := by
    dsimp [N, c, D] at hV ⊢
    have h1 : 4 * k + 2 = 2 * (2 * k) + 2 := by ring
    have h2 : 4 * k + 3 = 2 * (2 * k) + 3 := by ring
    rw [h1, h2] at hV
    exact hV
  let σ : ChainV k c ≃ Fin N := (Fintype.equivFin (ChainV k c)).trans (finCongr hCardVN)
  obtain ⟨F, h3, hSF, hCardEq⟩ := transport_sunflower_free σ h3₀ hSF₀
  refine ⟨F, h3, hSF, ?_⟩
  rw [hCardEq, hC₀]
  dsimp [c, D]
  have h1 : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
  rw [h1]

/-- There exists a `266`-triple `3`-uniform `7`-sunflower-free family on `Fin 44`
(`f(3, 7) ≥ 266`). -/
theorem seven_petal_witness_exists :
    ∃ F : Finset (Finset (Fin 44)),
      IsThreeUniform F ∧ IsSunflowerFree 7 F ∧ F.card = 266 := by
  simpa using even_degree_sunflower_free_lower_bound (k := 3) (by omega)


/-! ## Section 3: Chvátal–Hanson, Neighborhood Bound, and Intersecting Families -/

/-- Maximum vertex degree bound `h(D) = C(D, D)` from Chvátal–Hanson. -/
def sunflowerH (D : ℕ) : ℕ :=
  chvatalHanson D D

/-- Reduced link edge bound `g(D) = C(D, D - 1)` from Chvátal–Hanson. -/
def sunflowerG (D : ℕ) : ℕ :=
  chvatalHanson D (D - 1)

/-- Closed-neighborhood upper bound `B(D) = ⌊(3h(D) + 3g(D) - 1) / 2⌋`. -/
def sunflowerB (D : ℕ) : ℕ :=
  (3 * sunflowerH D + 3 * sunflowerG D - 1) / 2

/-- Closed neighborhood of a set `T` in `F`: all members of `F` intersecting `T`. -/
def closedNeighborhood {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  F.filter (fun A => ¬ Disjoint A T)

lemma linkGraph_isPairGraph {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (h3 : IsThreeUniform F) (x : α) :
    IsPairGraph (linkGraph F x) :=
  fun _ he => linkGraph_mem_card h3 x he

lemma pairVertexDeg_subset {α : Type*} [DecidableEq α]
    {E₁ E₂ : Finset (Finset α)} (hsub : E₁ ⊆ E₂) (x : α) :
    pairVertexDeg E₁ x ≤ pairVertexDeg E₂ x :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

lemma pairVertexDeg_linkGraph_le {α : Type*} [DecidableEq α]
    {D : ℕ} {F : Finset (Finset α)}
    (hP : ∀ x y : α, x ≠ y → pairDegree F x y ≤ D) (x y : α) :
    pairVertexDeg (linkGraph F x) y ≤ D := by
  by_cases hyx : y = x
  · subst hyx
    have hZero : pairVertexDeg (linkGraph F y) y = 0 := by
      dsimp [pairVertexDeg]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heL, hye⟩
      exact not_mem_of_mem_linkGraph heL hye
    rw [hZero]; exact Nat.zero_le D
  · let S := (linkGraph F x).filter (fun e => y ∈ e)
    have hInj : Set.InjOn (insert x) (S : Set (Finset α)) := by
      intro e₁ he₁ e₂ he₂ hEq
      have hx₁ : x ∉ e₁ := not_mem_of_mem_linkGraph (Finset.mem_filter.mp he₁).1
      have hx₂ : x ∉ e₂ := not_mem_of_mem_linkGraph (Finset.mem_filter.mp he₂).1
      rw [← Finset.erase_insert hx₁, ← Finset.erase_insert hx₂, hEq]
    have hSub : S.image (insert x) ⊆ F.filter (fun T => x ∈ T ∧ y ∈ T) := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨e, heS, rfl⟩
      rcases Finset.mem_filter.mp heS with ⟨heL, hye⟩
      rcases Finset.mem_image.mp heL with ⟨T₀, hT₀f, rfl⟩
      rcases Finset.mem_filter.mp hT₀f with ⟨hT₀F, hxT₀⟩
      rw [Finset.insert_erase hxT₀]
      exact Finset.mem_filter.mpr ⟨hT₀F, hxT₀, (Finset.mem_erase.mp hye).2⟩
    calc
      pairVertexDeg (linkGraph F x) y = S.card := rfl
      _ = (S.image (insert x)).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ pairDegree F x y := Finset.card_le_card hSub
      _ ≤ D := hP x y (Ne.symm hyx)

/-- Every vertex in a `3`-uniform `(D + 1)`-sunflower-free family (`D ≥ 1`) has degree at most
`sunflowerH D = C(D, D)`. -/
theorem vertexDegree_le_sunflowerH {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 1 ≤ D) {F : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree (D + 1) F) (x : α) :
    vertexDegree F x ≤ sunflowerH D := by
  obtain ⟨_, hL, hP⟩ := (isSunflowerFree_iff_three_obstructions hD h3).mp hSF
  rw [← linkGraph_card_eq_vertexDegree]
  exact chvatal_hanson_pair_family D D (linkGraph F x)
    (linkGraph_isPairGraph h3 x)
    (pairVertexDeg_linkGraph_le hP x)
    (fun M hML hMatch => hL x M hML hMatch)

/-- **Closed-Neighborhood Bound:** In any `3`-uniform `(D + 1)`-sunflower-free family `F` (`D ≥ 1`),
every member `T ∈ F` has `|N(T)| ≤ sunflowerB D = ⌊(3h(D) + 3g(D) - 1) / 2⌋`. -/
theorem closedNeighborhood_card_le {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 1 ≤ D) {F : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree (D + 1) F)
    {T : Finset α} (hTF : T ∈ F) :
    (closedNeighborhood F T).card ≤ sunflowerB D := by
  obtain ⟨_, hL, hP⟩ := (isSunflowerFree_iff_three_obstructions hD h3).mp hSF
  have hT3 : T.card = 3 := h3 T hTF
  let S1 := F.filter (fun A => (A ∩ T).card = 1)
  let S2 := F.filter (fun A => (A ∩ T).card = 2)
  have hDisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have hTnot12 : T ∉ S1 ∪ S2 := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · have := (Finset.mem_filter.mp h1).2
      rw [Finset.inter_self, hT3] at this; omega
    · have := (Finset.mem_filter.mp h2).2
      rw [Finset.inter_self, hT3] at this; omega
  have hN_eq : closedNeighborhood F T = insert T (S1 ∪ S2) := by
    ext A
    simp only [closedNeighborhood, S1, S2, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hAF, hnd⟩
      have hpos : 0 < (A ∩ T).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
      have hle3 : (A ∩ T).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hT3])
      rcases (by omega : (A ∩ T).card = 1 ∨ (A ∩ T).card = 2 ∨ (A ∩ T).card = 3) with h1 | h2 | h3c
      · exact Or.inr (Or.inl ⟨hAF, h1⟩)
      · exact Or.inr (Or.inr ⟨hAF, h2⟩)
      · left
        have hEqT : A ∩ T = T :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hSubA : T ⊆ A := by rw [← hEqT]; exact Finset.inter_subset_left
        exact (Finset.eq_of_subset_of_card_le hSubA (by rw [h3 A hAF, hT3])).symm
    · rintro (rfl | ⟨hAF, h1⟩ | ⟨hAF, h2⟩)
      · refine ⟨hTF, ?_⟩
        rw [Finset.not_disjoint_iff]
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hT3]; omega)
        exact ⟨x, hx, hx⟩
      · refine ⟨hAF, Finset.not_disjoint_iff.mpr ?_⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h1]; omega)
        exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
      · refine ⟨hAF, Finset.not_disjoint_iff.mpr ?_⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h2]; omega)
        exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  have hN_card : (closedNeighborhood F T).card = 1 + S1.card + S2.card := by
    rw [hN_eq, Finset.card_insert_of_notMem hTnot12, Finset.card_union_of_disjoint hDisj12]
    omega
  -- Step 1: S1.card ≤ 3 * sunflowerG D
  have hS1_le : S1.card ≤ 3 * sunflowerG D := by
    let U : α → Finset (Finset α) := fun x => F.filter (fun A => A ∩ T = {x})
    have hS1_sub : S1 ⊆ T.biUnion U := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAF, hc1⟩
      obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hc1
      have hxT : x ∈ T := by
        have : x ∈ A ∩ T := by rw [hxEq]; exact Finset.mem_singleton_self x
        exact (Finset.mem_inter.mp this).2
      exact Finset.mem_biUnion.mpr ⟨x, hxT, Finset.mem_filter.mpr ⟨hAF, hxEq⟩⟩
    have hUx_le : ∀ x ∈ T, (U x).card ≤ sunflowerG D := by
      intro x hxT
      let Ex : Finset (Finset α) := (U x).image (fun A => A.erase x)
      have hxInU : ∀ A ∈ U x, x ∈ A := by
        intro A hA
        have hxEq := (Finset.mem_filter.mp hA).2
        have : x ∈ A ∩ T := by rw [hxEq]; exact Finset.mem_singleton_self x
        exact (Finset.mem_inter.mp this).1
      have hInj : Set.InjOn (fun A : Finset α => A.erase x) (U x : Set (Finset α)) := by
        intro A₁ h₁ A₂ h₂ hEq
        dsimp at hEq
        rw [← Finset.insert_erase (hxInU A₁ h₁), ← Finset.insert_erase (hxInU A₂ h₂), hEq]
      have hExSub : Ex ⊆ linkGraph F x := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨A, hAU, rfl⟩
        exact Finset.mem_image.mpr
          ⟨A, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAU).1, hxInU A hAU⟩, rfl⟩
      have hExCard : (U x).card = Ex.card := (Finset.card_image_of_injOn hInj).symm
      rw [hExCard]
      refine chvatal_hanson_pair_family D (D - 1) Ex
        (fun e he => linkGraph_mem_card h3 x (hExSub he))
        (fun y => (pairVertexDeg_subset hExSub y).trans (pairVertexDeg_linkGraph_le hP x y)) ?_
      intro M hMEx hMatch
      let e₀ : Finset α := T.erase x
      have he₀L : e₀ ∈ linkGraph F x :=
        Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hTF, hxT⟩, rfl⟩
      have he₀Card : e₀.card = 2 := linkGraph_mem_card h3 x he₀L
      have hDisj₀ : ∀ e ∈ M, Disjoint e₀ e := by
        intro e heM
        rcases Finset.mem_image.mp (hMEx heM) with ⟨A, hAU, rfl⟩
        have hAT : A ∩ T = {x} := (Finset.mem_filter.mp hAU).2
        rw [Finset.disjoint_left]
        intro z hzT hzA
        rcases Finset.mem_erase.mp hzT with ⟨hzx, hzInT⟩
        rcases Finset.mem_erase.mp hzA with ⟨_, hzInA⟩
        have : z ∈ A ∩ T := Finset.mem_inter.mpr ⟨hzInA, hzInT⟩
        rw [hAT, Finset.mem_singleton] at this
        exact hzx this
      have he₀NotM : e₀ ∉ M := by
        intro hm
        have hd := hDisj₀ e₀ hm
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [he₀Card]; omega)
        exact Finset.disjoint_left.mp hd hz hz
      have hInsSub : insert e₀ M ⊆ linkGraph F x := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact he₀L
        · exact hExSub (hMEx heM)
      have hInsMatch : IsPairMatching (insert e₀ M) := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint e₁ e₂
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | hm₁ <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | hm₂
        · exfalso; exact hne rfl
        · exact hDisj₀ e₂ hm₂
        · exact (hDisj₀ e₁ hm₁).symm
        · exact hMatch hm₁ hm₂ hne
      have hInsLe : (insert e₀ M).card ≤ D := hL x (insert e₀ M) hInsSub hInsMatch
      rw [Finset.card_insert_of_notMem he₀NotM] at hInsLe
      omega
    calc
      S1.card ≤ (T.biUnion U).card := Finset.card_le_card hS1_sub
      _ ≤ ∑ x ∈ T, (U x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T, sunflowerG D := Finset.sum_le_sum hUx_le
      _ = 3 * sunflowerG D := by rw [Finset.sum_const, hT3, smul_eq_mul]
  -- Step 2: 3 + S1.card + 2 * S2.card ≤ 3 * sunflowerH D
  have hDegSum : 3 + S1.card + 2 * S2.card ≤ 3 * sunflowerH D := by
    have hLHS : ∑ A ∈ closedNeighborhood F T, (A ∩ T).card = 3 + S1.card + 2 * S2.card := by
      rw [hN_eq, Finset.sum_insert hTnot12, Finset.sum_union hDisj12, Finset.inter_self, hT3]
      have hSum1 : ∑ A ∈ S1, (A ∩ T).card = S1.card := by
        calc
          ∑ A ∈ S1, (A ∩ T).card = ∑ _A ∈ S1, 1 :=
            Finset.sum_congr rfl (fun A hA => (Finset.mem_filter.mp hA).2)
          _ = S1.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]
      have hSum2 : ∑ A ∈ S2, (A ∩ T).card = 2 * S2.card := by
        calc
          ∑ A ∈ S2, (A ∩ T).card = ∑ _A ∈ S2, 2 :=
            Finset.sum_congr rfl (fun A hA => (Finset.mem_filter.mp hA).2)
          _ = 2 * S2.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [hSum1, hSum2]
      ring
    have hSubF : closedNeighborhood F T ⊆ F := Finset.filter_subset _ F
    have hInterCount : ∀ A : Finset α, (A ∩ T).card = ∑ x ∈ T, (if x ∈ A then 1 else 0) := by
      intro A
      have : A ∩ T = T.filter (fun x => x ∈ A) := by
        ext x; simp [and_comm]
      rw [this, Finset.card_filter]
    have hRHS : ∑ A ∈ F, (A ∩ T).card ≤ 3 * sunflowerH D := by
      calc
        ∑ A ∈ F, (A ∩ T).card
            = ∑ A ∈ F, ∑ x ∈ T, (if x ∈ A then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl (fun A _ => hInterCount A)
        _ = ∑ x ∈ T, ∑ A ∈ F, (if x ∈ A then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ x ∈ T, vertexDegree F x :=
              Finset.sum_congr rfl (fun x _ => (Finset.card_filter (fun A => x ∈ A) F).symm)
        _ ≤ ∑ _x ∈ T, sunflowerH D :=
              Finset.sum_le_sum (fun x _ => vertexDegree_le_sunflowerH hD h3 hSF x)
        _ = 3 * sunflowerH D := by rw [Finset.sum_const, hT3, smul_eq_mul]
    calc
      3 + S1.card + 2 * S2.card = ∑ A ∈ closedNeighborhood F T, (A ∩ T).card := hLHS.symm
      _ ≤ ∑ A ∈ F, (A ∩ T).card := Finset.sum_le_sum_of_subset hSubF
      _ ≤ 3 * sunflowerH D := hRHS
  dsimp [sunflowerB]
  omega

/-! ### Intersecting `2`-Graphs and `3`-Graphs -/

/-- Every intersecting `2`-uniform pair graph of maximum vertex degree at most `D` (`D ≥ 3`)
has at most `D` edges (either a star of size `≤ D` or contained in a triangle of size `≤ 3`). -/
lemma intersecting_pairs_card_le {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 3 ≤ D) {G : Finset (Finset α)}
    (hPair : IsPairGraph G) (hDeg : ∀ z : α, pairVertexDeg G z ≤ D)
    (hInter : ∀ e₁ ∈ G, ∀ e₂ ∈ G, ¬ Disjoint e₁ e₂) :
    G.card ≤ D := by
  by_cases hne : G.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hPair e₀ he₀)
    by_cases hAllA : ∀ e ∈ G, a ∈ e
    · have hEq : G = G.filter (fun e => a ∈ e) := by
        ext e; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h, hAllA e h⟩, fun h => h.1⟩
      rw [hEq]; exact hDeg a
    · push Not at hAllA
      obtain ⟨e₁, he₁, haNot₁⟩ := hAllA
      by_cases hAllB : ∀ e ∈ G, b ∈ e
      · have hEq : G = G.filter (fun e => b ∈ e) := by
          ext e; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h, hAllB e h⟩, fun h => h.1⟩
        rw [hEq]; exact hDeg b
      · push Not at hAllB
        obtain ⟨e₂, he₂, hbNot₂⟩ := hAllB
        have hb₁ : b ∈ e₁ := by
          obtain ⟨z, hz₁, hz₀⟩ := Finset.not_disjoint_iff.mp (hInter e₁ he₁ _ he₀)
          rcases Finset.mem_insert.mp hz₀ with rfl | hzb
          · exfalso; exact haNot₁ hz₁
          · rwa [Finset.mem_singleton.mp hzb] at hz₁
        have ha₂ : a ∈ e₂ := by
          obtain ⟨z, hz₂, hz₀⟩ := Finset.not_disjoint_iff.mp (hInter e₂ he₂ _ he₀)
          rcases Finset.mem_insert.mp hz₀ with rfl | hzb
          · exact hz₂
          · rw [Finset.mem_singleton] at hzb; subst hzb; exfalso; exact hbNot₂ hz₂
        obtain ⟨c, hc₁, hc₂⟩ := Finset.not_disjoint_iff.mp (hInter e₁ he₁ e₂ he₂)
        have hca : c ≠ a := fun h => by subst h; exact haNot₁ hc₁
        have hcb : c ≠ b := fun h => by subst h; exact hbNot₂ hc₂
        have he₁Eq : e₁ = {b, c} := by
          have hSub : ({b, c} : Finset α) ⊆ e₁ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzc
            · exact hb₁
            · rwa [Finset.mem_singleton.mp hzc]
          exact (Finset.eq_of_subset_of_card_le hSub
            (by rw [hPair e₁ he₁, Finset.card_pair hcb.symm])).symm
        have he₂Eq : e₂ = {a, c} := by
          have hSub : ({a, c} : Finset α) ⊆ e₂ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzc
            · exact ha₂
            · rwa [Finset.mem_singleton.mp hzc]
          exact (Finset.eq_of_subset_of_card_le hSub
            (by rw [hPair e₂ he₂, Finset.card_pair hca.symm])).symm
        let tri : Finset α := {a, b, c}
        have hTriCard : tri.card = 3 := by
          dsimp [tri]
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
          simp [hab, hca.symm]
        have hSubP : G ⊆ tri.powersetCard 2 := by
          intro e he
          refine Finset.mem_powersetCard.mpr ⟨?_, hPair e he⟩
          obtain ⟨u, hu, hu₀⟩ := Finset.not_disjoint_iff.mp (hInter e he _ he₀)
          obtain ⟨v, hv, hv₁⟩ := Finset.not_disjoint_iff.mp (hInter e he e₁ he₁)
          obtain ⟨w, hw, hw₂⟩ := Finset.not_disjoint_iff.mp (hInter e he e₂ he₂)
          rw [he₁Eq] at hv₁
          rw [he₂Eq] at hw₂
          have huT : u ∈ tri := by
            dsimp [tri]
            rcases Finset.mem_insert.mp hu₀ with rfl | h
            · simp
            · rw [Finset.mem_singleton] at h; subst h; simp
          have hvT : v ∈ tri := by
            dsimp [tri]
            rcases Finset.mem_insert.mp hv₁ with rfl | h
            · simp
            · rw [Finset.mem_singleton] at h; subst h; simp
          have hwT : w ∈ tri := by
            dsimp [tri]
            rcases Finset.mem_insert.mp hw₂ with rfl | h
            · simp
            · rw [Finset.mem_singleton] at h; subst h; simp
          by_cases huv : u = v
          · subst huv
            have hub : u = b := by
              rcases Finset.mem_insert.mp hu₀ with rfl | h
              · rcases Finset.mem_insert.mp hv₁ with h' | h'
                · exact h'
                · rw [Finset.mem_singleton] at h'; exfalso; exact hca h'.symm
              · exact Finset.mem_singleton.mp h
            subst u
            have hwb : b ≠ w := fun h => by
              subst h
              rcases Finset.mem_insert.mp hw₂ with h' | h'
              · exact hab h'.symm
              · exact hcb (Finset.mem_singleton.mp h').symm
            have hPairSub : ({b, w} : Finset α) ⊆ e := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzw
              · exact hu
              · rwa [Finset.mem_singleton.mp hzw]
            have heEq : e = {b, w} := (Finset.eq_of_subset_of_card_le hPairSub
              (by rw [hPair e he, Finset.card_pair hwb])).symm
            rw [heEq]
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzw
            · exact huT
            · rw [Finset.mem_singleton] at hzw; subst hzw; exact hwT
          · have hPairSub : ({u, v} : Finset α) ⊆ e := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzv
              · exact hu
              · rwa [Finset.mem_singleton.mp hzv]
            have heEq : e = {u, v} := (Finset.eq_of_subset_of_card_le hPairSub
              (by rw [hPair e he, Finset.card_pair huv])).symm
            rw [heEq]
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzv
            · exact huT
            · rw [Finset.mem_singleton] at hzv; subst hzv; exact hvT
        calc
          G.card ≤ (tri.powersetCard 2).card := Finset.card_le_card hSubP
          _ = Nat.choose 3 2 := by rw [Finset.card_powersetCard, hTriCard]
          _ = 3 := by decide
          _ ≤ D := hD
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le D

/-- Any `2`-uniform pair graph whose edges all intersect two disjoint `2`-element sets `e₁, e₂`
has at most `4` edges. -/
lemma cross_hitting_two_disjoint_pairs_card_le_four {α : Type*} [DecidableEq α]
    {H : Finset (Finset α)} (hPair : IsPairGraph H)
    {e₁ e₂ : Finset α} (hc₁ : e₁.card = 2) (hc₂ : e₂.card = 2) (hDisj : Disjoint e₁ e₂)
    (hHit : ∀ f ∈ H, ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂) :
    H.card ≤ 4 := by
  have hSub : H ⊆ (e₁ ×ˢ e₂).image (fun p => ({p.1, p.2} : Finset α)) := by
    intro f hf
    obtain ⟨h1, h2⟩ := hHit f hf
    obtain ⟨u, huf, hue₁⟩ := Finset.not_disjoint_iff.mp h1
    obtain ⟨v, hvf, hve₂⟩ := Finset.not_disjoint_iff.mp h2
    have huv : u ≠ v := fun h => by subst h; exact Finset.disjoint_left.mp hDisj hue₁ hve₂
    have hSubF : ({u, v} : Finset α) ⊆ f := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzv
      · exact huf
      · rwa [Finset.mem_singleton.mp hzv]
    have hfEq : f = {u, v} := (Finset.eq_of_subset_of_card_le hSubF
      (by rw [hPair f hf, Finset.card_pair huv])).symm
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hue₁, hve₂⟩, hfEq.symm⟩
  calc
    H.card ≤ ((e₁ ×ˢ e₂).image (fun p => ({p.1, p.2} : Finset α))).card :=
      Finset.card_le_card hSub
    _ ≤ (e₁ ×ˢ e₂).card := Finset.card_image_le
    _ = 4 := by rw [Finset.card_product, hc₁, hc₂]

/-- Any `2`-uniform pair graph of maximum vertex degree at most `D` whose edges all intersect
a `2`-element set `f₀` has at most `2 * D` edges. -/
lemma cross_hitting_one_pair_card_le_two_mul {α : Type*} [DecidableEq α]
    {D : ℕ} {G : Finset (Finset α)}
    (hDeg : ∀ z : α, pairVertexDeg G z ≤ D)
    {f₀ : Finset α} (hf₀ : f₀.card = 2)
    (hHit : ∀ e ∈ G, ¬ Disjoint e f₀) :
    G.card ≤ 2 * D := by
  obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hf₀
  have hSub : G ⊆ G.filter (fun e => u ∈ e) ∪ G.filter (fun e => v ∈ e) := by
    intro e he
    obtain ⟨z, hze, hzf⟩ := Finset.not_disjoint_iff.mp (hHit e he)
    rcases Finset.mem_insert.mp hzf with rfl | hzv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hze⟩)
    · rw [Finset.mem_singleton] at hzv; subst hzv
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hze⟩)
  calc
    G.card ≤ (G.filter (fun e => u ∈ e) ∪ G.filter (fun e => v ∈ e)).card :=
      Finset.card_le_card hSub
    _ ≤ pairVertexDeg G u + pairVertexDeg G v := Finset.card_union_le _ _
    _ ≤ D + D := Nat.add_le_add (hDeg u) (hDeg v)
    _ = 2 * D := by ring

/-- An intersecting `3`-uniform subfamily `P ⊆ F` of a `(D + 1)`-sunflower-free family (`D ≥ 4`)
with no common point across all members has cardinality at most `4 * D`. -/
lemma not_star_intersecting_triples_card_le_four_mul {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 4 ≤ D) {F P : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree (D + 1) F)
    (hPF : P ⊆ F) (hInter : ∀ A ∈ P, ∀ B ∈ P, ¬ Disjoint A B)
    (hNotStar : ¬ ∃ x : α, ∀ A ∈ P, x ∈ A) :
    P.card ≤ 4 * D := by
  by_cases hPne : P.Nonempty
  · obtain ⟨_, _, hPairD⟩ := (isSunflowerFree_iff_three_obstructions (by omega) h3).mp hSF
    have hNo1 : ∀ x : α, ∃ B ∈ P, x ∉ B := by
      intro x
      by_contra hall
      push Not at hall
      exact hNotStar ⟨x, hall⟩
    by_cases hHit2 : ∃ x y : α, x ≠ y ∧ ∀ B ∈ P, x ∈ B ∨ y ∈ B
    · -- Minimum hitting set of size 2
      obtain ⟨x, y, hxy, hCoverXY⟩ := hHit2
      let P_xy := P.filter (fun B => x ∈ B ∧ y ∈ B)
      let P_x := P.filter (fun B => x ∈ B ∧ y ∉ B)
      let P_y := P.filter (fun B => y ∈ B ∧ x ∉ B)
      have hPsub : P ⊆ P_xy ∪ (P_x ∪ P_y) := by
        intro B hB
        by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hx, hy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hB, hx, hy⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hB, hy, hx⟩))
        · exfalso
          rcases hCoverXY B hB with h1 | h2
          · exact hx h1
          · exact hy h2
      have hPxy_le : P_xy.card ≤ D :=
        (Finset.card_le_card (Finset.filter_subset_filter _ hPF)).trans (hPairD x y hxy)
      let G₁ : Finset (Finset α) := P_x.image (fun B => B.erase x)
      let G₂ : Finset (Finset α) := P_y.image (fun B => B.erase y)
      have hG₁_card : P_x.card = G₁.card := by
        symm
        refine Finset.card_image_of_injOn ?_
        intro B₁ h₁ B₂ h₂ hEq
        dsimp at hEq
        rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp h₂).2.1, hEq]
      have hG₂_card : P_y.card = G₂.card := by
        symm
        refine Finset.card_image_of_injOn ?_
        intro B₁ h₁ B₂ h₂ hEq
        dsimp at hEq
        rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp h₂).2.1, hEq]
      have hG₁_sub : G₁ ⊆ linkGraph F x := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨B, hB, rfl⟩
        rcases Finset.mem_filter.mp hB with ⟨hBP, hxB, _⟩
        exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hPF hBP, hxB⟩, rfl⟩
      have hG₂_sub : G₂ ⊆ linkGraph F y := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨B, hB, rfl⟩
        rcases Finset.mem_filter.mp hB with ⟨hBP, hyB, _⟩
        exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hPF hBP, hyB⟩, rfl⟩
      have hG₁_pair : IsPairGraph G₁ := fun e he => linkGraph_mem_card h3 x (hG₁_sub he)
      have hG₂_pair : IsPairGraph G₂ := fun e he => linkGraph_mem_card h3 y (hG₂_sub he)
      have hG₁_deg : ∀ z : α, pairVertexDeg G₁ z ≤ D :=
        fun z => (pairVertexDeg_subset hG₁_sub z).trans (pairVertexDeg_linkGraph_le hPairD x z)
      have hG₂_deg : ∀ z : α, pairVertexDeg G₂ z ≤ D :=
        fun z => (pairVertexDeg_subset hG₂_sub z).trans (pairVertexDeg_linkGraph_le hPairD y z)
      have hG₁_ne : G₁.Nonempty := by
        obtain ⟨B, hBP, hyNot⟩ := hNo1 y
        have hxB : x ∈ B := (hCoverXY B hBP).resolve_right hyNot
        exact ⟨B.erase x, Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hBP, hxB, hyNot⟩, rfl⟩⟩
      have hG₂_ne : G₂.Nonempty := by
        obtain ⟨B, hBP, hxNot⟩ := hNo1 x
        have hyB : y ∈ B := (hCoverXY B hBP).resolve_left hxNot
        exact ⟨B.erase y, Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hBP, hyB, hxNot⟩, rfl⟩⟩
      have hCross : ∀ e ∈ G₁, ∀ f ∈ G₂, ¬ Disjoint e f := by
        intro e he f hf
        rcases Finset.mem_image.mp he with ⟨B₁, hB₁, rfl⟩
        rcases Finset.mem_image.mp hf with ⟨B₂, hB₂, rfl⟩
        rcases Finset.mem_filter.mp hB₁ with ⟨hB₁P, _, hyNot₁⟩
        rcases Finset.mem_filter.mp hB₂ with ⟨hB₂P, _, hxNot₂⟩
        obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp (hInter B₁ hB₁P B₂ hB₂P)
        have hzx : z ≠ x := fun h => by subst h; exact hxNot₂ hz₂
        have hzy : z ≠ y := fun h => by subst h; exact hyNot₁ hz₁
        exact Finset.not_disjoint_iff.mpr
          ⟨z, Finset.mem_erase.mpr ⟨hzx, hz₁⟩, Finset.mem_erase.mpr ⟨hzy, hz₂⟩⟩
      have hSumG : G₁.card + G₂.card ≤ 3 * D := by
        by_cases hInt₁ : ∀ e₁ ∈ G₁, ∀ e₂ ∈ G₁, ¬ Disjoint e₁ e₂
        · by_cases hInt₂ : ∀ f₁ ∈ G₂, ∀ f₂ ∈ G₂, ¬ Disjoint f₁ f₂
          · have h1 := intersecting_pairs_card_le (by omega) hG₁_pair hG₁_deg hInt₁
            have h2 := intersecting_pairs_card_le (by omega) hG₂_pair hG₂_deg hInt₂
            omega
          · push Not at hInt₂
            obtain ⟨f₁, hf₁, f₂, hf₂, hDisjF⟩ := hInt₂
            have h1 := cross_hitting_two_disjoint_pairs_card_le_four hG₁_pair
              (hG₂_pair f₁ hf₁) (hG₂_pair f₂ hf₂) hDisjF
              (fun e he => ⟨hCross e he f₁ hf₁, hCross e he f₂ hf₂⟩)
            obtain ⟨e₀, he₀⟩ := hG₁_ne
            have h2 := cross_hitting_one_pair_card_le_two_mul hG₂_deg (hG₁_pair e₀ he₀)
              (fun f hf hd => hCross e₀ he₀ f hf hd.symm)
            omega
        · push Not at hInt₁
          obtain ⟨e₁, he₁, e₂, he₂, hDisjE⟩ := hInt₁
          have h2 := cross_hitting_two_disjoint_pairs_card_le_four hG₂_pair
            (hG₁_pair e₁ he₁) (hG₁_pair e₂ he₂) hDisjE
            (fun f hf => ⟨fun hd => hCross e₁ he₁ f hf hd.symm, fun hd => hCross e₂ he₂ f hf hd.symm⟩)
          obtain ⟨f₀, hf₀⟩ := hG₂_ne
          have h1 := cross_hitting_one_pair_card_le_two_mul hG₁_deg (hG₂_pair f₀ hf₀)
            (fun e he => hCross e he f₀ hf₀)
          omega
      calc
        P.card ≤ (P_xy ∪ (P_x ∪ P_y)).card := Finset.card_le_card hPsub
        _ ≤ P_xy.card + (P_x ∪ P_y).card := Finset.card_union_le _ _
        _ ≤ P_xy.card + (P_x.card + P_y.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = P_xy.card + (G₁.card + G₂.card) := by rw [hG₁_card, hG₂_card]
        _ ≤ 4 * D := by omega
    · -- Minimum hitting set of size 3: at most 1 + 3 * 4 = 13 ≤ 4 * D triples
      have hNo2 : ∀ x y : α, ∃ B ∈ P, x ∉ B ∧ y ∉ B := by
        intro x y
        by_cases hxy : x = y
        · subst hxy
          obtain ⟨B, hBP, hxNot⟩ := hNo1 x
          exact ⟨B, hBP, hxNot, hxNot⟩
        · by_contra hall
          push Not at hall
          exact hHit2 ⟨x, y, hxy, fun B hB => by
            by_cases hx : x ∈ B
            · exact Or.inl hx
            · exact Or.inr (hall B hB hx)⟩
      obtain ⟨A₀, hA₀P⟩ := hPne
      have hA₀3 : A₀.card = 3 := h3 A₀ (hPF hA₀P)
      let P₂ : α → Finset (Finset α) := fun z => P.filter (fun T => T ∩ A₀ = A₀.erase z)
      let P₁ : α → Finset (Finset α) := fun z => P.filter (fun T => T ∩ A₀ = {z})
      have hP_decomp : P ⊆ insert A₀ (A₀.biUnion (fun z => P₂ z ∪ P₁ z)) := by
        intro T hTP
        have hT3 : T.card = 3 := h3 T (hPF hTP)
        have hpos : 0 < (T ∩ A₀).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hInter T hTP A₀ hA₀P))
        have hle3 : (T ∩ A₀).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hA₀3])
        rcases (by omega : (T ∩ A₀).card = 1 ∨ (T ∩ A₀).card = 2 ∨ (T ∩ A₀).card = 3) with
          hc1 | hc2 | hc3
        · obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hc1
          have hzA₀ : z ∈ A₀ := by
            have : z ∈ T ∩ A₀ := by rw [hzEq]; exact Finset.mem_singleton_self z
            exact (Finset.mem_inter.mp this).2
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨z, hzA₀, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTP, hzEq⟩)⟩)
        · have hSdiff1 : (A₀ \ (T ∩ A₀)).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := T) (s₂ := A₀))
            rw [hA₀3, hc2] at this; omega
          obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hSdiff1
          have hzMem : z ∈ A₀ \ (T ∩ A₀) := by rw [hzEq]; exact Finset.mem_singleton_self z
          have hzA₀ : z ∈ A₀ := (Finset.mem_sdiff.mp hzMem).1
          have hInterEq : T ∩ A₀ = A₀.erase z := by
            ext w
            constructor
            · intro hw
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hw).2⟩
              intro hEq; subst hEq
              exact (Finset.mem_sdiff.mp hzMem).2 hw
            · intro hw
              rcases Finset.mem_erase.mp hw with ⟨hwz, hwA₀⟩
              by_contra hnot
              have : w ∈ A₀ \ (T ∩ A₀) := Finset.mem_sdiff.mpr ⟨hwA₀, hnot⟩
              rw [hzEq, Finset.mem_singleton] at this
              exact hwz this
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨z, hzA₀, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTP, hInterEq⟩)⟩)
        · have hEqA : T ∩ A₀ = A₀ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hSubT : A₀ ⊆ T := by rw [← hEqA]; exact Finset.inter_subset_left
          have hTA : T = A₀ := (Finset.eq_of_subset_of_card_le hSubT (by omega)).symm
          exact Finset.mem_insert.mpr (Or.inl hTA)
      have hP1_elem_le_two : ∀ z ∈ A₀, ∀ u : α, u ∉ A₀ →
          (P.filter (fun T => T ∩ A₀ = {z} ∧ u ∈ T)).card ≤ 2 := by
        intro z hzA₀ u huNotA₀
        have huz : u ≠ z := fun h => by subst h; exact huNotA₀ hzA₀
        obtain ⟨C, hCP, hzNotC, huNotC⟩ := hNo2 z u
        obtain ⟨a, haC, haA₀⟩ := Finset.not_disjoint_iff.mp (hInter C hCP A₀ hA₀P)
        have hCsdiff_le : (C \ A₀).card ≤ 2 := by
          have hSubE : C \ A₀ ⊆ C.erase a := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwC, hwNotA⟩
            exact Finset.mem_erase.mpr ⟨fun h => hwNotA (h ▸ haA₀), hwC⟩
          calc
            (C \ A₀).card ≤ (C.erase a).card := Finset.card_le_card hSubE
            _ = 2 := by rw [Finset.card_erase_of_mem haC, h3 C (hPF hCP)]
        have hSubIm : P.filter (fun T => T ∩ A₀ = {z} ∧ u ∈ T) ⊆
            (C \ A₀).image (fun w => insert w ({z, u} : Finset α)) := by
          intro T hTf
          rcases Finset.mem_filter.mp hTf with ⟨hTP, hTA₀, huT⟩
          have hzT : z ∈ T := by
            have : z ∈ T ∩ A₀ := by rw [hTA₀]; exact Finset.mem_singleton_self z
            exact (Finset.mem_inter.mp this).1
          obtain ⟨w, hwT, hwC⟩ := Finset.not_disjoint_iff.mp (hInter T hTP C hCP)
          have hwNotA₀ : w ∉ A₀ := by
            intro hwA₀
            have : w ∈ T ∩ A₀ := Finset.mem_inter.mpr ⟨hwT, hwA₀⟩
            rw [hTA₀, Finset.mem_singleton] at this
            subst this; exact hzNotC hwC
          have hwNotZU : w ∉ ({z, u} : Finset α) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hwNotA₀ (h ▸ hzA₀), fun h => huNotC (h ▸ hwC)⟩
          have hSubT : insert w ({z, u} : Finset α) ⊆ T := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact hwT
            · exact hzT
            · exact huT
          have hCardIns : (insert w ({z, u} : Finset α)).card = 3 := by
            rw [Finset.card_insert_of_notMem hwNotZU, Finset.card_pair huz.symm]
          have hTeq : T = insert w ({z, u} : Finset α) :=
            (Finset.eq_of_subset_of_card_le hSubT (by rw [h3 T (hPF hTP), hCardIns])).symm
          exact Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwC, hwNotA₀⟩, hTeq.symm⟩
        calc
          (P.filter (fun T => T ∩ A₀ = {z} ∧ u ∈ T)).card
              ≤ ((C \ A₀).image (fun w => insert w ({z, u} : Finset α))).card :=
                Finset.card_le_card hSubIm
          _ ≤ (C \ A₀).card := Finset.card_image_le
          _ ≤ 2 := hCsdiff_le
      have hPairBound : ∀ z ∈ A₀, (P₂ z ∪ P₁ z).card ≤ 4 := by
        intro z hzA₀
        have hEr2 : (A₀.erase z).card = 2 := by
          rw [Finset.card_erase_of_mem hzA₀, hA₀3]
        obtain ⟨x, y, hxy, hErEq⟩ := Finset.card_eq_two.mp hEr2
        have hP₂_le : (P₂ z).card ≤ 2 := by
          obtain ⟨B, hBP, hxNotB, hyNotB⟩ := hNo2 x y
          obtain ⟨a, haB, haA₀⟩ := Finset.not_disjoint_iff.mp (hInter B hBP A₀ hA₀P)
          have haEqZ : a = z := by
            by_contra hneZ
            have : a ∈ A₀.erase z := Finset.mem_erase.mpr ⟨hneZ, haA₀⟩
            rw [hErEq] at this
            rcases Finset.mem_insert.mp this with rfl | h
            · exact hxNotB haB
            · rw [Finset.mem_singleton] at h; subst h; exact hyNotB haB
          rw [haEqZ] at haB
          have hBer2 : (B.erase z).card = 2 := by
            rw [Finset.card_erase_of_mem haB, h3 B (hPF hBP)]
          have hSubIm : P₂ z ⊆ (B.erase z).image (fun w => insert w (A₀.erase z)) := by
            intro T hTf
            rcases Finset.mem_filter.mp hTf with ⟨hTP, hTA₀⟩
            obtain ⟨w, hwT, hwB⟩ := Finset.not_disjoint_iff.mp (hInter T hTP B hBP)
            have hwNotA₀ : w ∉ A₀ := by
              intro hwA₀
              have : w ∈ T ∩ A₀ := Finset.mem_inter.mpr ⟨hwT, hwA₀⟩
              rw [hTA₀, hErEq] at this
              rcases Finset.mem_insert.mp this with rfl | h
              · exact hxNotB hwB
              · rw [Finset.mem_singleton] at h; subst h; exact hyNotB hwB
            have hwNotEr : w ∉ A₀.erase z :=
              fun hm => hwNotA₀ (Finset.mem_of_mem_erase hm)
            have hSubT : insert w (A₀.erase z) ⊆ T := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hvEr
              · exact hwT
              · have : v ∈ T ∩ A₀ := by rwa [hTA₀]
                exact (Finset.mem_inter.mp this).1
            have hCardIns : (insert w (A₀.erase z)).card = 3 := by
              rw [Finset.card_insert_of_notMem hwNotEr, hEr2]
            have hTeq : T = insert w (A₀.erase z) :=
              (Finset.eq_of_subset_of_card_le hSubT (by rw [h3 T (hPF hTP), hCardIns])).symm
            exact Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨fun h => hwNotA₀ (h ▸ hzA₀), hwB⟩, hTeq.symm⟩
          calc
            (P₂ z).card ≤ ((B.erase z).image (fun w => insert w (A₀.erase z))).card :=
              Finset.card_le_card hSubIm
            _ ≤ (B.erase z).card := Finset.card_image_le
            _ = 2 := hBer2
        by_cases hP₂ne : (P₂ z).Nonempty
        · obtain ⟨E, hEP₂⟩ := hP₂ne
          rcases Finset.mem_filter.mp hEP₂ with ⟨hEP, hEA₀⟩
          have hEsdiff1 : (E \ A₀).card = 1 := by
            have := Finset.card_sdiff_add_card_inter E A₀
            rw [hEA₀, hEr2, h3 E (hPF hEP)] at this; omega
          obtain ⟨u₀, hu₀Eq⟩ := Finset.card_eq_one.mp hEsdiff1
          have hu₀NotA₀ : u₀ ∉ A₀ := by
            have : u₀ ∈ E \ A₀ := by rw [hu₀Eq]; exact Finset.mem_singleton_self u₀
            exact (Finset.mem_sdiff.mp this).2
          have hP₁_sub : P₁ z ⊆ P.filter (fun T => T ∩ A₀ = {z} ∧ u₀ ∈ T) := by
            intro T hTf
            rcases Finset.mem_filter.mp hTf with ⟨hTP, hTA₀⟩
            obtain ⟨w, hwT, hwE⟩ := Finset.not_disjoint_iff.mp (hInter T hTP E hEP)
            have hwNotA₀ : w ∉ A₀ := by
              intro hwA₀
              have h1 : w ∈ T ∩ A₀ := Finset.mem_inter.mpr ⟨hwT, hwA₀⟩
              rw [hTA₀, Finset.mem_singleton] at h1; subst h1
              have h2 : w ∈ E ∩ A₀ := Finset.mem_inter.mpr ⟨hwE, hwA₀⟩
              rw [hEA₀] at h2
              exact (Finset.mem_erase.mp h2).1 rfl
            have hwu₀ : w = u₀ := by
              have : w ∈ E \ A₀ := Finset.mem_sdiff.mpr ⟨hwE, hwNotA₀⟩
              rwa [hu₀Eq, Finset.mem_singleton] at this
            subst hwu₀
            exact Finset.mem_filter.mpr ⟨hTP, hTA₀, hwT⟩
          have hP₁_le : (P₁ z).card ≤ 2 :=
            (Finset.card_le_card hP₁_sub).trans (hP1_elem_le_two z hzA₀ u₀ hu₀NotA₀)
          calc
            (P₂ z ∪ P₁ z).card ≤ (P₂ z).card + (P₁ z).card := Finset.card_union_le _ _
            _ ≤ 4 := by omega
        · have hP₂empty : P₂ z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP₂ne
          rw [hP₂empty, Finset.empty_union]
          obtain ⟨E, hEP, hzNotE⟩ := hNo1 z
          obtain ⟨a, haE, haA₀⟩ := Finset.not_disjoint_iff.mp (hInter E hEP A₀ hA₀P)
          have hEsdiff_le : (E \ A₀).card ≤ 2 := by
            have hSubE : E \ A₀ ⊆ E.erase a := by
              intro w hw
              rcases Finset.mem_sdiff.mp hw with ⟨hwE, hwNotA⟩
              exact Finset.mem_erase.mpr ⟨fun h => hwNotA (h ▸ haA₀), hwE⟩
            calc
              (E \ A₀).card ≤ (E.erase a).card := Finset.card_le_card hSubE
              _ = 2 := by rw [Finset.card_erase_of_mem haE, h3 E (hPF hEP)]
          have hP₁_sub : P₁ z ⊆
              (E \ A₀).biUnion (fun u => P.filter (fun T => T ∩ A₀ = {z} ∧ u ∈ T)) := by
            intro T hTf
            rcases Finset.mem_filter.mp hTf with ⟨hTP, hTA₀⟩
            obtain ⟨u, huT, huE⟩ := Finset.not_disjoint_iff.mp (hInter T hTP E hEP)
            have huNotA₀ : u ∉ A₀ := by
              intro huA₀
              have : u ∈ T ∩ A₀ := Finset.mem_inter.mpr ⟨huT, huA₀⟩
              rw [hTA₀, Finset.mem_singleton] at this
              subst this; exact hzNotE huE
            exact Finset.mem_biUnion.mpr
              ⟨u, Finset.mem_sdiff.mpr ⟨huE, huNotA₀⟩,
                Finset.mem_filter.mpr ⟨hTP, hTA₀, huT⟩⟩
          calc
            (P₁ z).card
                ≤ ((E \ A₀).biUnion (fun u =>
                    P.filter (fun T => T ∩ A₀ = {z} ∧ u ∈ T))).card :=
                  Finset.card_le_card hP₁_sub
            _ ≤ ∑ u ∈ E \ A₀, (P.filter (fun T => T ∩ A₀ = {z} ∧ u ∈ T)).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ E \ A₀, 2 :=
                  Finset.sum_le_sum (fun u hu =>
                    hP1_elem_le_two z hzA₀ u (Finset.mem_sdiff.mp hu).2)
            _ = (E \ A₀).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 4 := by omega
      have hTotal13 : P.card ≤ 13 := by
        calc
          P.card ≤ (insert A₀ (A₀.biUnion (fun z => P₂ z ∪ P₁ z))).card :=
            Finset.card_le_card hP_decomp
          _ ≤ 1 + (A₀.biUnion (fun z => P₂ z ∪ P₁ z)).card := by
            have := Finset.card_insert_le A₀ (A₀.biUnion (fun z => P₂ z ∪ P₁ z))
            omega
          _ ≤ 1 + ∑ z ∈ A₀, (P₂ z ∪ P₁ z).card :=
            Nat.add_le_add_left Finset.card_biUnion_le 1
          _ ≤ 1 + ∑ _z ∈ A₀, 4 := Nat.add_le_add_left (Finset.sum_le_sum hPairBound) 1
          _ = 13 := by rw [Finset.sum_const, hA₀3, smul_eq_mul]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hPne, Finset.card_empty]
    omega

/-- Whenever an intersecting subfamily `P ⊆ F` of a `3`-uniform `(D + 1)`-sunflower-free family
(`D ≥ 4`) satisfies `4 * D < P.card`, all members of `P` share a common vertex `x`. -/
theorem intersecting_triples_star_of_gt_four_mul {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 4 ≤ D) {F P : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree (D + 1) F)
    (hPF : P ⊆ F) (hInter : ∀ A ∈ P, ∀ B ∈ P, ¬ Disjoint A B)
    (hLarge : 4 * D < P.card) :
    ∃ x : α, ∀ A ∈ P, x ∈ A := by
  by_contra hNotStar
  have := not_star_intersecting_triples_card_le_four_mul hD h3 hSF hPF hInter hNotStar
  omega

/-- Every intersecting subfamily `P ⊆ F` of a `3`-uniform `(D + 1)`-sunflower-free family
(`D ≥ 4`) has cardinality at most `sunflowerH D = C(D, D)`. -/
theorem intersecting_triples_card_le_h {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 4 ≤ D) {F P : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree (D + 1) F)
    (hPF : P ⊆ F) (hInter : ∀ A ∈ P, ∀ B ∈ P, ¬ Disjoint A B) :
    P.card ≤ sunflowerH D := by
  by_cases hStar : ∃ x : α, ∀ A ∈ P, x ∈ A
  · obtain ⟨x, hxAll⟩ := hStar
    have hSub : P ⊆ F.filter (fun A => x ∈ A) :=
      fun A hA => Finset.mem_filter.mpr ⟨hPF hA, hxAll A hA⟩
    exact (Finset.card_le_card hSub).trans (vertexDegree_le_sunflowerH (by omega) h3 hSF x)
  · have hLe4D := not_star_intersecting_triples_card_le_four_mul hD h3 hSF hPF hInter hStar
    have h4D_le_h : 4 * D ≤ sunflowerH D := by
      dsimp [sunflowerH, chvatalHanson]
      have : 4 * D ≤ D * D := Nat.mul_le_mul_right D hD
      omega
    exact hLe4D.trans h4D_le_h


/-! ## Section 4: Anchor-Cover Counting, Simultaneous Center Deletion, and Upper Bounds -/

/-- Private family of an anchor `T` with respect to an anchor collection `M`:
all members of `F` that intersect `T` and are disjoint from every other anchor `T' ∈ M`. -/
def privateFamily {α : Type*} [DecidableEq α]
    (F M : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  F.filter (fun A => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T')

/-- Case-0 upper bound (`0` large anchors): `⌊D(B(D) + 4D) / 2⌋`. -/
def boundNone (D : ℕ) : ℕ :=
  (D * (sunflowerB D + 4 * D)) / 2

/-- Case-1 upper bound (`1` large anchor):
`min(⌊(D·B(D) + (D - 1)·4D + h(D)) / 2⌋, h(D) + ⌊(D - 1)(B(D) + h(D)) / 2⌋)`. -/
def boundOne (D : ℕ) : ℕ :=
  min ((D * sunflowerB D + (D - 1) * (4 * D) + sunflowerH D) / 2)
      (sunflowerH D + ((D - 1) * (sunflowerB D + sunflowerH D)) / 2)

/-- Case-2 upper bound (`≥ 2` large anchors):
`2h(D) + ⌊(D - 2)(B(D) + h(D)) / 2⌋`. -/
def boundTwo (D : ℕ) : ℕ :=
  2 * sunflowerH D + ((D - 2) * (sunflowerB D + sunflowerH D)) / 2

/-- Combined upper bound on `|F|` for any `3`-uniform `(D + 1)`-sunflower-free family (`D ≥ 4`). -/
def sunflowerUpperBound (D : ℕ) : ℕ :=
  max (boundNone D) (max (boundOne D) (boundTwo D))

/-- **Anchor-Cover Double-Counting Inequality (Equation (1)):**
Whenever an anchor family `M` covers `F` (every `A ∈ F` meets at least one `T ∈ M`),
`2 * F.card ≤ ∑ T ∈ M, (|N_F(T)| + |P_{F, M}(T)|)`. -/
lemma anchor_cover_double_count {α : Type*} [DecidableEq α]
    (F M : Finset (Finset α)) (hCover : ∀ A ∈ F, ∃ T ∈ M, ¬ Disjoint A T) :
    2 * F.card ≤
      ∑ T ∈ M, ((closedNeighborhood F T).card + (privateFamily F M T).card) := by
  have hPointwise : ∀ A ∈ F,
      2 ≤ (M.filter (fun T => ¬ Disjoint A T)).card +
          (M.filter (fun T => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T')).card := by
    intro A hAF
    let H := M.filter (fun T => ¬ Disjoint A T)
    obtain ⟨T₀, hT₀M, hnd₀⟩ := hCover A hAF
    have hHpos : 1 ≤ H.card :=
      Finset.card_pos.mpr ⟨T₀, Finset.mem_filter.mpr ⟨hT₀M, hnd₀⟩⟩
    by_cases hge2 : 2 ≤ H.card
    · change 2 ≤ H.card + _
      omega
    · have hHeq1 : H.card = 1 := by omega
      obtain ⟨T₁, hHsing⟩ := Finset.card_eq_one.mp hHeq1
      have hT₁H : T₁ ∈ H := by rw [hHsing]; exact Finset.mem_singleton_self T₁
      rcases Finset.mem_filter.mp hT₁H with ⟨hT₁M, hnd₁⟩
      have hPriv₁ : T₁ ∈ M.filter
          (fun T => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T') := by
        refine Finset.mem_filter.mpr ⟨hT₁M, hnd₁, ?_⟩
        intro T' hT'M hne
        by_contra hnd'
        have : T' ∈ H := Finset.mem_filter.mpr ⟨hT'M, hnd'⟩
        rw [hHsing, Finset.mem_singleton] at this
        exact hne this
      have hPpos : 1 ≤ (M.filter
          (fun T => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T')).card :=
        Finset.card_pos.mpr ⟨T₁, hPriv₁⟩
      change 2 ≤ H.card + _
      omega
  calc
    2 * F.card = ∑ _A ∈ F, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ A ∈ F, ((M.filter (fun T => ¬ Disjoint A T)).card +
          (M.filter (fun T => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T')).card) :=
        Finset.sum_le_sum hPointwise
    _ = (∑ A ∈ F, (M.filter (fun T => ¬ Disjoint A T)).card) +
        (∑ A ∈ F, (M.filter
          (fun T => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T')).card) :=
        Finset.sum_add_distrib
    _ = (∑ T ∈ M, (closedNeighborhood F T).card) +
        (∑ T ∈ M, (privateFamily F M T).card) := by
        congr 1
        · calc
            ∑ A ∈ F, (M.filter (fun T => ¬ Disjoint A T)).card
                = ∑ A ∈ F, ∑ T ∈ M, (if ¬ Disjoint A T then (1 : ℕ) else 0) :=
                  Finset.sum_congr rfl (fun A _ => Finset.card_filter (fun T => ¬ Disjoint A T) M)
            _ = ∑ T ∈ M, ∑ A ∈ F, (if ¬ Disjoint A T then (1 : ℕ) else 0) := Finset.sum_comm
            _ = ∑ T ∈ M, (closedNeighborhood F T).card :=
                  Finset.sum_congr rfl (fun T _ =>
                    (Finset.card_filter (fun A => ¬ Disjoint A T) F).symm)
        · calc
            ∑ A ∈ F, (M.filter
                (fun T => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T')).card
                = ∑ A ∈ F, ∑ T ∈ M,
                    (if ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T' then (1 : ℕ) else 0) :=
                  Finset.sum_congr rfl (fun A _ =>
                    Finset.card_filter
                      (fun T => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T') M)
            _ = ∑ T ∈ M, ∑ A ∈ F,
                    (if ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T' then (1 : ℕ) else 0) :=
                  Finset.sum_comm
            _ = ∑ T ∈ M, (privateFamily F M T).card :=
                  Finset.sum_congr rfl (fun T _ =>
                    (Finset.card_filter
                      (fun A => ¬ Disjoint A T ∧ ∀ T' ∈ M, T' ≠ T → Disjoint A T') F).symm)
    _ = ∑ T ∈ M, ((closedNeighborhood F T).card + (privateFamily F M T).card) :=
        Finset.sum_add_distrib.symm

private lemma exists_max_matching {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) :
    ∃ M₀ ⊆ F, IsSetMatching M₀ ∧ ∀ M ⊆ F, IsSetMatching M → M.card ≤ M₀.card := by
  classical
  let cands : Finset (Finset (Finset α)) := F.powerset.filter IsSetMatching
  have hEmpty : (∅ : Finset (Finset α)) ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset F), ?_⟩
    intro e₁ he₁
    cases Finset.notMem_empty e₁ he₁
  obtain ⟨M₀, hM₀c, hMax⟩ := Finset.exists_max_image cands Finset.card ⟨∅, hEmpty⟩
  rcases Finset.mem_filter.mp hM₀c with ⟨hPow, hMatch₀⟩
  refine ⟨M₀, Finset.mem_powerset.mp hPow, hMatch₀, ?_⟩
  intro M hMF hMatch
  exact hMax M (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hMF, hMatch⟩)

private lemma insert_isSetMatching {α : Type*} [DecidableEq α]
    {A : Finset α} {M : Finset (Finset α)}
    (hMatch : IsSetMatching M) (hDisj : ∀ T ∈ M, Disjoint A T) :
    IsSetMatching (insert A M) := by
  intro X hX Y hY hne
  change Disjoint X Y
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hX) with rfl | hXM <;>
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hY) with rfl | hYM
  · exfalso; exact hne rfl
  · exact hDisj Y hYM
  · exact (hDisj X hXM).symm
  · exact hMatch hXM hYM hne

private lemma notMem_of_nonempty_disjoint {α : Type*}
    {A : Finset α} {M : Finset (Finset α)}
    (hne : A.Nonempty) (hDisj : ∀ T ∈ M, Disjoint A T) : A ∉ M := by
  intro hm
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.mp (hDisj A hm) hx hx

private lemma max_matching_props {α : Type*} [DecidableEq α]
    {F M₀ : Finset (Finset α)} (h3 : IsThreeUniform F)
    (hM₀F : M₀ ⊆ F) (hMatch₀ : IsSetMatching M₀)
    (hMax : ∀ M ⊆ F, IsSetMatching M → M.card ≤ M₀.card) :
    (∀ A ∈ F, ∃ T ∈ M₀, ¬ Disjoint A T) ∧
    (∀ T ∈ M₀, T ∈ privateFamily F M₀ T) ∧
    (∀ T ∈ M₀, ∀ A₁ ∈ privateFamily F M₀ T, ∀ A₂ ∈ privateFamily F M₀ T, ¬ Disjoint A₁ A₂) := by
  have hNonemptyF : ∀ A ∈ F, A.Nonempty := fun A hAF =>
    Finset.card_pos.mp (by rw [h3 A hAF]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro A hAF
    by_contra hAllDisj
    push Not at hAllDisj
    have hNotIn : A ∉ M₀ := notMem_of_nonempty_disjoint (hNonemptyF A hAF) hAllDisj
    have hSub : insert A M₀ ⊆ F := Finset.insert_subset_iff.mpr ⟨hAF, hM₀F⟩
    have hM' : IsSetMatching (insert A M₀) := insert_isSetMatching hMatch₀ hAllDisj
    have hLe := hMax (insert A M₀) hSub hM'
    rw [Finset.card_insert_of_notMem hNotIn] at hLe
    omega
  · intro T hTM₀
    refine Finset.mem_filter.mpr ⟨hM₀F hTM₀, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hNonemptyF T (hM₀F hTM₀)
      exact Finset.not_disjoint_iff.mpr ⟨x, hx, hx⟩
    · intro T' hT'M₀ hne
      exact hMatch₀ hTM₀ hT'M₀ hne.symm
  · intro T hTM₀ A₁ hA₁ A₂ hA₂ hDisj₁₂
    rcases Finset.mem_filter.mp hA₁ with ⟨hA₁F, _, hA₁Oth⟩
    rcases Finset.mem_filter.mp hA₂ with ⟨hA₂F, _, hA₂Oth⟩
    let M_er := M₀.erase T
    have hDisj₁ : ∀ T' ∈ M_er, Disjoint A₁ T' := fun T' hT' =>
      hA₁Oth T' (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT')
    have hDisj₂ : ∀ T' ∈ M_er, Disjoint A₂ T' := fun T' hT' =>
      hA₂Oth T' (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT')
    have hNot₂ : A₂ ∉ M_er := notMem_of_nonempty_disjoint (hNonemptyF A₂ hA₂F) hDisj₂
    have hDisj₁_ins : ∀ T' ∈ insert A₂ M_er, Disjoint A₁ T' := by
      intro T' hT'
      rcases Finset.mem_insert.mp hT' with rfl | hT'er
      · exact hDisj₁₂
      · exact hDisj₁ T' hT'er
    have hNot₁ : A₁ ∉ insert A₂ M_er :=
      notMem_of_nonempty_disjoint (hNonemptyF A₁ hA₁F) hDisj₁_ins
    let M' := insert A₁ (insert A₂ M_er)
    have hSub' : M' ⊆ F :=
      Finset.insert_subset_iff.mpr
        ⟨hA₁F, Finset.insert_subset_iff.mpr ⟨hA₂F, (Finset.erase_subset T M₀).trans hM₀F⟩⟩
    have hMatch' : IsSetMatching M' :=
      insert_isSetMatching
        (insert_isSetMatching (isSetMatching_subset (Finset.erase_subset T M₀) hMatch₀) hDisj₂)
        hDisj₁_ins
    have hCard' : M'.card = M₀.card + 1 := by
      dsimp [M', M_er]
      rw [Finset.card_insert_of_notMem hNot₁, Finset.card_insert_of_notMem hNot₂,
        Finset.card_erase_of_mem hTM₀]
      have : 1 ≤ M₀.card := Finset.card_pos.mpr ⟨T, hTM₀⟩
      omega
    have hLe := hMax M' hSub' hMatch'
    omega

private lemma pair_graph_avoid_vertices_card {α : Type*} [DecidableEq α]
    {D : ℕ} {G : Finset (Finset α)} (hDeg : ∀ z : α, pairVertexDeg G z ≤ D)
    (U V_obs : Finset α)
    (hObs : ∀ e ∈ G, ¬ Disjoint e U → ¬ Disjoint e V_obs) :
    G.card ≤ (G.filter (fun e => Disjoint e U)).card + V_obs.card * D := by
  have hPart := Finset.card_filter_add_card_filter_not (s := G) (p := fun e => Disjoint e U)
  have hHitSub : G.filter (fun e => ¬ Disjoint e U) ⊆
      V_obs.biUnion (fun z => G.filter (fun e => z ∈ e)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hnd⟩
    obtain ⟨z, hze, hzV⟩ := Finset.not_disjoint_iff.mp (hObs e heG hnd)
    exact Finset.mem_biUnion.mpr ⟨z, hzV, Finset.mem_filter.mpr ⟨heG, hze⟩⟩
  have hHitLe : (G.filter (fun e => ¬ Disjoint e U)).card ≤ V_obs.card * D := by
    calc
      (G.filter (fun e => ¬ Disjoint e U)).card
          ≤ (V_obs.biUnion (fun z => G.filter (fun e => z ∈ e))).card :=
            Finset.card_le_card hHitSub
      _ ≤ ∑ z ∈ V_obs, pairVertexDeg G z := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ V_obs, D := Finset.sum_le_sum (fun z _ => hDeg z)
      _ = V_obs.card * D := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- Unified exchange lemma for simultaneous deletion of `1` or `2` large-anchor centers. -/
private lemma unified_center_removal_exchange {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 4 ≤ D) {F M₀ S_sel M_drop K : Finset (Finset α)}
    (h3 : IsThreeUniform F)
    (hPairD : ∀ x y : α, x ≠ y → pairDegree F x y ≤ D)
    (hM₀F : M₀ ⊆ F) (hMatch₀ : IsSetMatching M₀)
    (hMax : ∀ M ⊆ F, IsSetMatching M → M.card ≤ M₀.card)
    (hS_sub : S_sel ⊆ M₀) (hS_card : S_sel.card ≤ 2)
    (center : Finset α → α)
    (hLarge : ∀ T ∈ S_sel, 4 * D < (privateFamily F M₀ T).card)
    (hCenter : ∀ T ∈ S_sel, ∀ A ∈ privateFamily F M₀ T, center T ∈ A)
    (hDrop_sub : M_drop ⊆ M₀ \ S_sel) (hDrop_card : M_drop.card ≤ 1)
    (hKF : K ⊆ F.filter (fun A => Disjoint A (S_sel.image center)))
    (hKMatch : IsSetMatching K)
    (hKCard : K.card = M_drop.card + 1)
    (hKAvoidRet : ∀ A ∈ K, ∀ T' ∈ (M₀ \ S_sel) \ M_drop, Disjoint A T')
    (hKHitDrop : ∀ T_ret ∈ M_drop, ∀ A ∈ K, ¬ Disjoint A T_ret) :
    False := by
  obtain ⟨_, hPrivSelf, _⟩ := max_matching_props h3 hM₀F hMatch₀ hMax
  have hNonemptyF : ∀ A ∈ F, A.Nonempty := fun A hAF =>
    Finset.card_pos.mp (by rw [h3 A hAF]; omega)
  let M_ret := M₀ \ S_sel
  let C_del := S_sel.image center
  let U_K : Finset α := K.biUnion id
  let S_touch := S_sel.filter (fun T => ¬ Disjoint U_K T)
  let M_keep := (M_ret \ M_drop) ∪ (S_sel \ S_touch)
  have hKF_raw : K ⊆ F := hKF.trans (Finset.filter_subset _ F)
  have hDisjUK_Cdel : Disjoint U_K C_del := by
    rw [Finset.disjoint_left]
    intro x hxU hxC
    rcases Finset.mem_biUnion.mp hxU with ⟨A, hAK, hxA⟩
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hKF hAK)).2 hxA hxC
  have hCenterInT : ∀ T ∈ S_sel, center T ∈ T :=
    fun T hTS => hCenter T hTS T (hPrivSelf T (hS_sub hTS))
  have hCenterNotUK : ∀ T ∈ S_sel, center T ∉ U_K := by
    intro T hTS hm
    exact Finset.disjoint_left.mp hDisjUK_Cdel hm (Finset.mem_image_of_mem center hTS)
  have hKeepSub : M_keep ⊆ M₀ \ S_touch := by
    intro T' hT'
    rcases Finset.mem_union.mp hT' with h1 | h2
    · rcases Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1 with ⟨hM₀, hNotS⟩
      exact Finset.mem_sdiff.mpr ⟨hM₀, fun hTch => hNotS (Finset.mem_filter.mp hTch).1⟩
    · rcases Finset.mem_sdiff.mp h2 with ⟨hS, hNotTch⟩
      exact Finset.mem_sdiff.mpr ⟨hS_sub hS, hNotTch⟩
  have hKeepCard : M_keep.card + S_touch.card + M_drop.card = M₀.card := by
    have h1 : M_ret.card + S_sel.card = M₀.card :=
      Finset.card_sdiff_add_card_eq_card hS_sub
    have h2 : (M_ret \ M_drop).card + M_drop.card = M_ret.card :=
      Finset.card_sdiff_add_card_eq_card hDrop_sub
    have h3s : (S_sel \ S_touch).card + S_touch.card = S_sel.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S_sel)
    have hDisjKeep : Disjoint (M_ret \ M_drop) (S_sel \ S_touch) := by
      rw [Finset.disjoint_left]
      intro T' hL hR
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hL).1).2 (Finset.mem_sdiff.mp hR).1
    have h4 : M_keep.card = (M_ret \ M_drop).card + (S_sel \ S_touch).card :=
      Finset.card_union_of_disjoint hDisjKeep
    omega
  have hKeepDisjUK : ∀ T' ∈ M_keep, Disjoint U_K T' := by
    intro T' hT'
    rcases Finset.mem_union.mp hT' with h1 | h2
    · rw [Finset.disjoint_left]
      intro x hxU hxT'
      rcases Finset.mem_biUnion.mp hxU with ⟨A, hAK, hxA⟩
      exact Finset.disjoint_left.mp (hKAvoidRet A hAK T' h1) hxA hxT'
    · have hNot : ¬ ¬ Disjoint U_K T' := by
        intro hnd
        exact (Finset.mem_sdiff.mp h2).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h2).1, hnd⟩)
      exact not_not.mp hNot
  have hBaseMatch : IsSetMatching (M_keep ∪ K) ∧
      M_keep ∪ K ⊆ F ∧
      (M_keep ∪ K).card + S_touch.card = M₀.card + 1 := by
    have hCrossDisj : ∀ T' ∈ M_keep, ∀ A ∈ K, Disjoint T' A := by
      intro T' hT' A hAK
      refine (Disjoint.mono_left ?_ (hKeepDisjUK T' hT')).symm
      intro x hxA
      exact Finset.mem_biUnion.mpr ⟨A, hAK, hxA⟩
    have hSetDisj : Disjoint M_keep K := by
      rw [Finset.disjoint_left]
      intro A hAM hAK
      obtain ⟨x, hx⟩ := hNonemptyF A (hKF_raw hAK)
      exact Finset.disjoint_left.mp (hCrossDisj A hAM A hAK) hx hx
    refine ⟨?_, Finset.union_subset ((hKeepSub.trans (Finset.sdiff_subset)).trans hM₀F) hKF_raw, ?_⟩
    · intro X hX Y hY hne
      change Disjoint X Y
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hX) with hXM | hXK <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hY) with hYM | hYK
      · exact hMatch₀ ((hKeepSub hXM |> Finset.mem_sdiff.mp).1)
          ((hKeepSub hYM |> Finset.mem_sdiff.mp).1) hne
      · exact hCrossDisj X hXM Y hYK
      · exact (hCrossDisj Y hYM X hXK).symm
      · exact hKMatch hXK hYK hne
    · rw [Finset.card_union_of_disjoint hSetDisj]
      omega
  let G_priv : Finset α → Finset (Finset α) := fun T =>
    (privateFamily F M₀ T).image (fun A => A.erase (center T))
  have hG_props : ∀ T ∈ S_sel,
      IsPairGraph (G_priv T) ∧
      (∀ z : α, pairVertexDeg (G_priv T) z ≤ D) ∧
      4 * D < (G_priv T).card ∧
      (∀ e ∈ G_priv T, insert (center T) e ∈ privateFamily F M₀ T ∧
        ∀ T' ∈ M₀, T' ≠ T → Disjoint e T') := by
    intro T hTS
    have hSubL : G_priv T ⊆ linkGraph F (center T) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨A, hAP, rfl⟩
      exact Finset.mem_image.mpr
        ⟨A, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAP).1, hCenter T hTS A hAP⟩, rfl⟩
    have hInj : Set.InjOn (fun A : Finset α => A.erase (center T))
        (privateFamily F M₀ T : Set (Finset α)) := by
      intro A₁ h₁ A₂ h₂ hEq
      dsimp at hEq
      rw [← Finset.insert_erase (hCenter T hTS A₁ h₁),
        ← Finset.insert_erase (hCenter T hTS A₂ h₂), hEq]
    refine ⟨fun e he => linkGraph_mem_card h3 (center T) (hSubL he),
      fun z => (pairVertexDeg_subset hSubL z).trans (pairVertexDeg_linkGraph_le hPairD (center T) z),
      by rw [Finset.card_image_of_injOn hInj]; exact hLarge T hTS, ?_⟩
    intro e he
    rcases Finset.mem_image.mp he with ⟨A, hAP, rfl⟩
    refine ⟨by rw [Finset.insert_erase (hCenter T hTS A hAP)]; exact hAP, ?_⟩
    intro T' hT'M₀ hne
    exact Disjoint.mono_left (Finset.erase_subset _ A)
      ((Finset.mem_filter.mp hAP).2.2 T' hT'M₀ hne)
  have hTch_le2 : S_touch.card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ S_sel)).trans hS_card
  rcases (by omega : S_touch.card = 0 ∨ S_touch.card = 1 ∨ S_touch.card = 2) with
    ht0 | ht1 | ht2
  · have hLe := hMax (M_keep ∪ K) hBaseMatch.2.1 hBaseMatch.1
    omega
  · obtain ⟨T₁, hTchEq⟩ := Finset.card_eq_one.mp ht1
    have hT₁Tch : T₁ ∈ S_touch := by rw [hTchEq]; exact Finset.mem_singleton_self T₁
    have hT₁S : T₁ ∈ S_sel := (Finset.mem_filter.mp hT₁Tch).1
    obtain ⟨_, hDeg₁, hGt₁, hSpec₁⟩ := hG_props T₁ hT₁S
    let V_obs := U_K \ (M_drop.biUnion id)
    have hVobs_le4 : V_obs.card ≤ 4 := by
      rcases (by omega : M_drop.card = 0 ∨ M_drop.card = 1) with hd0 | hd1
      · have hK1 : K.card = 1 := by omega
        obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hK1
        have hUK_eq : U_K = A := by simp [U_K]
        calc
          V_obs.card ≤ U_K.card := Finset.card_le_card Finset.sdiff_subset
          _ = 3 := by rw [hUK_eq]; exact h3 A (hKF_raw (Finset.mem_singleton_self A))
          _ ≤ 4 := by omega
      · obtain ⟨T_ret, rfl⟩ := Finset.card_eq_one.mp hd1
        have hK2 : K.card = 2 := by omega
        obtain ⟨A₁, A₂, _, hKEq⟩ := Finset.card_eq_two.mp hK2
        have hA₁K : A₁ ∈ K := by rw [hKEq]; simp
        have hA₂K : A₂ ∈ K := by rw [hKEq]; simp
        have hHit₁ : 1 ≤ (A₁ ∩ T_ret).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
            (hKHitDrop T_ret (Finset.mem_singleton_self T_ret) A₁ hA₁K))
        have hHit₂ : 1 ≤ (A₂ ∩ T_ret).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
            (hKHitDrop T_ret (Finset.mem_singleton_self T_ret) A₂ hA₂K))
        have hSd₁ : (A₁ \ T_ret).card ≤ 2 := by
          have := Finset.card_sdiff_add_card_inter A₁ T_ret
          rw [h3 A₁ (hKF_raw hA₁K)] at this; omega
        have hSd₂ : (A₂ \ T_ret).card ≤ 2 := by
          have := Finset.card_sdiff_add_card_inter A₂ T_ret
          rw [h3 A₂ (hKF_raw hA₂K)] at this; omega
        have hVsub : V_obs ⊆ (A₁ \ T_ret) ∪ (A₂ \ T_ret) := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxNotD⟩
          have hxNotT : x ∉ T_ret := fun hm => hxNotD (by simp [hm])
          rcases Finset.mem_biUnion.mp hxU with ⟨A, hAK, hxA⟩
          rw [hKEq] at hAK
          rcases Finset.mem_insert.mp hAK with rfl | h2
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxNotT⟩)
          · rw [Finset.mem_singleton] at h2; subst h2
            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxA, hxNotT⟩)
        calc
          V_obs.card ≤ ((A₁ \ T_ret) ∪ (A₂ \ T_ret)).card := Finset.card_le_card hVsub
          _ ≤ (A₁ \ T_ret).card + (A₂ \ T_ret).card := Finset.card_union_le _ _
          _ ≤ 4 := by omega
    have hObs₁ : ∀ e ∈ G_priv T₁, ¬ Disjoint e U_K → ¬ Disjoint e V_obs := by
      intro e he hnd
      obtain ⟨z, hze, hzU⟩ := Finset.not_disjoint_iff.mp hnd
      refine Finset.not_disjoint_iff.mpr ⟨z, hze, Finset.mem_sdiff.mpr ⟨hzU, ?_⟩⟩
      intro hzD
      rcases Finset.mem_biUnion.mp hzD with ⟨T_ret, hTrD, hzTr⟩
      have hTrRet : T_ret ∈ M₀ \ S_sel := hDrop_sub hTrD
      have hTrM₀ : T_ret ∈ M₀ := (Finset.mem_sdiff.mp hTrRet).1
      have hTrNe : T_ret ≠ T₁ := fun h => (Finset.mem_sdiff.mp hTrRet).2 (h ▸ hT₁S)
      exact Finset.disjoint_left.mp ((hSpec₁ e he).2 T_ret hTrM₀ hTrNe) hze hzTr
    have hCount₁ := pair_graph_avoid_vertices_card hDeg₁ U_K V_obs hObs₁
    have hMul4 : V_obs.card * D ≤ 4 * D := Nat.mul_le_mul_right D hVobs_le4
    have hPos₁ : 0 < ((G_priv T₁).filter (fun e => Disjoint e U_K)).card := by omega
    obtain ⟨e₁, he₁F⟩ := Finset.card_pos.mp hPos₁
    rcases Finset.mem_filter.mp he₁F with ⟨he₁G, hDisjE₁U⟩
    let P₁ := insert (center T₁) e₁
    have hP₁Priv : P₁ ∈ privateFamily F M₀ T₁ := (hSpec₁ e₁ he₁G).1
    have hP₁F : P₁ ∈ F := (Finset.mem_filter.mp hP₁Priv).1
    have hDisjP₁Base : ∀ X ∈ M_keep ∪ K, Disjoint P₁ X := by
      intro X hX
      rcases Finset.mem_union.mp hX with hXM | hXK
      · rcases Finset.mem_sdiff.mp (hKeepSub hXM) with ⟨hXM₀, hXNotTch⟩
        have hXne : X ≠ T₁ := fun h => hXNotTch (h ▸ hT₁Tch)
        exact (Finset.mem_filter.mp hP₁Priv).2.2 X hXM₀ hXne
      · have hSubU : X ⊆ U_K := fun z hz => Finset.mem_biUnion.mpr ⟨X, hXK, hz⟩
        have hP₁DisjU : Disjoint P₁ U_K :=
          Finset.disjoint_insert_left.mpr ⟨hCenterNotUK T₁ hT₁S, hDisjE₁U⟩
        exact Disjoint.mono_right hSubU hP₁DisjU
    have hP₁Not : P₁ ∉ M_keep ∪ K :=
      notMem_of_nonempty_disjoint (hNonemptyF P₁ hP₁F) hDisjP₁Base
    have hFinalSub : insert P₁ (M_keep ∪ K) ⊆ F :=
      Finset.insert_subset_iff.mpr ⟨hP₁F, hBaseMatch.2.1⟩
    have hFinalMatch : IsSetMatching (insert P₁ (M_keep ∪ K)) :=
      insert_isSetMatching hBaseMatch.1 hDisjP₁Base
    have hLe := hMax (insert P₁ (M_keep ∪ K)) hFinalSub hFinalMatch
    rw [Finset.card_insert_of_notMem hP₁Not] at hLe
    omega
  · obtain ⟨T₁, T₂, hT₁₂, hTchEq⟩ := Finset.card_eq_two.mp ht2
    have hT₁Tch : T₁ ∈ S_touch := by rw [hTchEq]; simp
    have hT₂Tch : T₂ ∈ S_touch := by rw [hTchEq]; simp
    have hT₁S : T₁ ∈ S_sel := (Finset.mem_filter.mp hT₁Tch).1
    have hT₂S : T₂ ∈ S_sel := (Finset.mem_filter.mp hT₂Tch).1
    obtain ⟨hPair₁, hDeg₁, hGt₁, hSpec₁⟩ := hG_props T₁ hT₁S
    obtain ⟨hPair₂, hDeg₂, hGt₂, hSpec₂⟩ := hG_props T₂ hT₂S
    have hObsLe3 : ∀ Tb ∈ S_touch, (U_K \ ((M_drop.biUnion id) ∪ Tb)).card ≤ 3 := by
      intro Tb hTbTch
      have hTbS : Tb ∈ S_sel := (Finset.mem_filter.mp hTbTch).1
      have hHitTb : 1 ≤ (U_K ∩ Tb).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
          (Finset.mem_filter.mp hTbTch).2)
      rcases (by omega : M_drop.card = 0 ∨ M_drop.card = 1) with hd0 | hd1
      · have hK1 : K.card = 1 := by omega
        obtain ⟨A, hKEq⟩ := Finset.card_eq_one.mp hK1
        have hUK_eq : U_K = A := by simp [U_K, hKEq]
        have hSubTb : U_K \ ((M_drop.biUnion id) ∪ Tb) ⊆ U_K \ Tb :=
          Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_right
        have hSum := Finset.card_sdiff_add_card_inter U_K Tb
        have hAK : A ∈ K := by rw [hKEq]; exact Finset.mem_singleton_self A
        have hUK3 : U_K.card = 3 := by
          rw [hUK_eq]; exact h3 A (hKF_raw hAK)
        have := Finset.card_le_card hSubTb
        omega
      · obtain ⟨T_ret, hDEq⟩ := Finset.card_eq_one.mp hd1
        have hTrInD : T_ret ∈ M_drop := by rw [hDEq]; exact Finset.mem_singleton_self T_ret
        have hTrRet : T_ret ∈ M₀ \ S_sel := hDrop_sub hTrInD
        have hTrM₀ : T_ret ∈ M₀ := (Finset.mem_sdiff.mp hTrRet).1
        have hTrNeTb : T_ret ≠ Tb := fun h => (Finset.mem_sdiff.mp hTrRet).2 (h ▸ hTbS)
        have hDisjTrTb : Disjoint T_ret Tb := hMatch₀ hTrM₀ (hS_sub hTbS) hTrNeTb
        have hK2 : K.card = 2 := by omega
        obtain ⟨A₁, A₂, hA₁₂, hKEq⟩ := Finset.card_eq_two.mp hK2
        have hA₁K : A₁ ∈ K := by rw [hKEq]; simp
        have hA₂K : A₂ ∈ K := by rw [hKEq]; simp
        have hDisjA₁₂ : Disjoint A₁ A₂ := hKMatch hA₁K hA₂K hA₁₂
        have hUK_eq : U_K = A₁ ∪ A₂ := by
          ext x; simp [U_K, hKEq]
        have hUK6 : U_K.card = 6 := by
          rw [hUK_eq, Finset.card_union_of_disjoint hDisjA₁₂,
            h3 A₁ (hKF_raw hA₁K), h3 A₂ (hKF_raw hA₂K)]
        have hHit₁ : 1 ≤ (A₁ ∩ T_ret).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
            (hKHitDrop T_ret hTrInD A₁ hA₁K))
        have hHit₂ : 1 ≤ (A₂ ∩ T_ret).card :=
          Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
            (hKHitDrop T_ret hTrInD A₂ hA₂K))
        have hHitTr2 : 2 ≤ (U_K ∩ T_ret).card := by
          have hSubTr : (A₁ ∩ T_ret) ∪ (A₂ ∩ T_ret) ⊆ U_K ∩ T_ret := by
            intro x hx
            rw [hUK_eq]
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_inter.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h1).2⟩
            · exact Finset.mem_inter.mpr
                ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h2).2⟩
          have hDisjInter : Disjoint (A₁ ∩ T_ret) (A₂ ∩ T_ret) :=
            Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hDisjA₁₂
          have hLe := Finset.card_le_card hSubTr
          rw [Finset.card_union_of_disjoint hDisjInter] at hLe
          omega
        have hD_eq : M_drop.biUnion id = T_ret := by simp [hDEq]
        rw [hD_eq]
        have hInter3 : 3 ≤ (U_K ∩ (T_ret ∪ Tb)).card := by
          have hEqI : U_K ∩ (T_ret ∪ Tb) = (U_K ∩ T_ret) ∪ (U_K ∩ Tb) :=
            Finset.inter_union_distrib_left U_K T_ret Tb
          have hDisjI : Disjoint (U_K ∩ T_ret) (U_K ∩ Tb) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjTrTb
          rw [hEqI, Finset.card_union_of_disjoint hDisjI]
          omega
        have hSum := Finset.card_sdiff_add_card_inter U_K (T_ret ∪ Tb)
        omega
    let H₁ := (G_priv T₁).filter (fun e => Disjoint e U_K)
    let H₂ := (G_priv T₂).filter (fun e => Disjoint e U_K)
    have hH₁_gt : D < H₁.card := by
      let V₁ := U_K \ ((M_drop.biUnion id) ∪ T₂)
      have hObs₁ : ∀ e ∈ G_priv T₁, ¬ Disjoint e U_K → ¬ Disjoint e V₁ := by
        intro e he hnd
        obtain ⟨z, hze, hzU⟩ := Finset.not_disjoint_iff.mp hnd
        refine Finset.not_disjoint_iff.mpr ⟨z, hze, Finset.mem_sdiff.mpr ⟨hzU, ?_⟩⟩
        intro hzDT
        rcases Finset.mem_union.mp hzDT with hzD | hzT₂
        · rcases Finset.mem_biUnion.mp hzD with ⟨T_ret, hTrD, hzTr⟩
          have hTrRet : T_ret ∈ M₀ \ S_sel := hDrop_sub hTrD
          exact Finset.disjoint_left.mp
            ((hSpec₁ e he).2 T_ret (Finset.mem_sdiff.mp hTrRet).1
              (fun h => (Finset.mem_sdiff.mp hTrRet).2 (h ▸ hT₁S))) hze hzTr
        · exact Finset.disjoint_left.mp
            ((hSpec₁ e he).2 T₂ (hS_sub hT₂S) hT₁₂.symm) hze hzT₂
      have hCnt := pair_graph_avoid_vertices_card hDeg₁ U_K V₁ hObs₁
      have hV₁_le : V₁.card ≤ 3 := hObsLe3 T₂ hT₂Tch
      have hMul : V₁.card * D ≤ 3 * D := Nat.mul_le_mul_right D hV₁_le
      dsimp [H₁]; omega
    have hH₂_gt : D < H₂.card := by
      let V₂ := U_K \ ((M_drop.biUnion id) ∪ T₁)
      have hObs₂ : ∀ e ∈ G_priv T₂, ¬ Disjoint e U_K → ¬ Disjoint e V₂ := by
        intro e he hnd
        obtain ⟨z, hze, hzU⟩ := Finset.not_disjoint_iff.mp hnd
        refine Finset.not_disjoint_iff.mpr ⟨z, hze, Finset.mem_sdiff.mpr ⟨hzU, ?_⟩⟩
        intro hzDT
        rcases Finset.mem_union.mp hzDT with hzD | hzT₁
        · rcases Finset.mem_biUnion.mp hzD with ⟨T_ret, hTrD, hzTr⟩
          have hTrRet : T_ret ∈ M₀ \ S_sel := hDrop_sub hTrD
          exact Finset.disjoint_left.mp
            ((hSpec₂ e he).2 T_ret (Finset.mem_sdiff.mp hTrRet).1
              (fun h => (Finset.mem_sdiff.mp hTrRet).2 (h ▸ hT₂S))) hze hzTr
        · exact Finset.disjoint_left.mp
            ((hSpec₂ e he).2 T₁ (hS_sub hT₁S) hT₁₂) hze hzT₁
      have hCnt := pair_graph_avoid_vertices_card hDeg₂ U_K V₂ hObs₂
      have hV₂_le : V₂.card ≤ 3 := hObsLe3 T₁ hT₁Tch
      have hMul : V₂.card * D ≤ 3 * D := Nat.mul_le_mul_right D hV₂_le
      dsimp [H₂]; omega
    have hH₁_pair : IsPairGraph H₁ := fun e he => hPair₁ e (Finset.mem_filter.mp he).1
    have hH₂_pair : IsPairGraph H₂ := fun e he => hPair₂ e (Finset.mem_filter.mp he).1
    have hH₁_deg : ∀ z : α, pairVertexDeg H₁ z ≤ D :=
      fun z => (pairVertexDeg_subset (Finset.filter_subset _ _) z).trans (hDeg₁ z)
    have hNotInt₁ : ¬ (∀ e_a ∈ H₁, ∀ e_b ∈ H₁, ¬ Disjoint e_a e_b) := by
      intro hInt
      have := intersecting_pairs_card_le (by omega) hH₁_pair hH₁_deg hInt
      omega
    push Not at hNotInt₁
    obtain ⟨e_a, he_a, e_b, he_b, hDisjAB⟩ := hNotInt₁
    have hNotHit₂ : ¬ (∀ f ∈ H₂, ¬ Disjoint f e_a ∧ ¬ Disjoint f e_b) := by
      intro hHitAll
      have := cross_hitting_two_disjoint_pairs_card_le_four hH₂_pair
        (hH₁_pair e_a he_a) (hH₁_pair e_b he_b) hDisjAB hHitAll
      omega
    have hExistsDisj : ∃ e₁ ∈ H₁, ∃ e₂ ∈ H₂, Disjoint e₁ e₂ := by
      by_contra hNoPair
      apply hNotHit₂
      intro f hf
      constructor
      · intro hdf; exact hNoPair ⟨e_a, he_a, f, hf, hdf.symm⟩
      · intro hdf; exact hNoPair ⟨e_b, he_b, f, hf, hdf.symm⟩
    obtain ⟨e₁, he₁H, e₂, he₂H, hDisjE₁₂⟩ := hExistsDisj
    rcases Finset.mem_filter.mp he₁H with ⟨he₁G, hDisjE₁U⟩
    rcases Finset.mem_filter.mp he₂H with ⟨he₂G, hDisjE₂U⟩
    let P₁ := insert (center T₁) e₁
    let P₂ := insert (center T₂) e₂
    have hP₁Priv : P₁ ∈ privateFamily F M₀ T₁ := (hSpec₁ e₁ he₁G).1
    have hP₂Priv : P₂ ∈ privateFamily F M₀ T₂ := (hSpec₂ e₂ he₂G).1
    have hP₁F : P₁ ∈ F := (Finset.mem_filter.mp hP₁Priv).1
    have hP₂F : P₂ ∈ F := (Finset.mem_filter.mp hP₂Priv).1
    have hDisjP₁₂ : Disjoint P₁ P₂ := by
      have hDisjT₁₂ : Disjoint T₁ T₂ := hMatch₀ (hS_sub hT₁S) (hS_sub hT₂S) hT₁₂
      have hc₁NotP₂ : center T₁ ∉ P₂ := by
        simp only [P₂, Finset.mem_insert, not_or]
        refine ⟨fun hEq => Finset.disjoint_left.mp hDisjT₁₂ (hCenterInT T₁ hT₁S)
          (hEq ▸ hCenterInT T₂ hT₂S), ?_⟩
        intro hm
        exact Finset.disjoint_left.mp ((hSpec₂ e₂ he₂G).2 T₁ (hS_sub hT₁S) hT₁₂)
          hm (hCenterInT T₁ hT₁S)
      have hc₂NotE₁ : center T₂ ∉ e₁ := fun hm =>
        Finset.disjoint_left.mp ((hSpec₁ e₁ he₁G).2 T₂ (hS_sub hT₂S) hT₁₂.symm)
          hm (hCenterInT T₂ hT₂S)
      exact Finset.disjoint_insert_left.mpr
        ⟨hc₁NotP₂, Finset.disjoint_insert_right.mpr ⟨hc₂NotE₁, hDisjE₁₂⟩⟩
    have hDisjP₂Base : ∀ X ∈ M_keep ∪ K, Disjoint P₂ X := by
      intro X hX
      rcases Finset.mem_union.mp hX with hXM | hXK
      · rcases Finset.mem_sdiff.mp (hKeepSub hXM) with ⟨hXM₀, hXNotTch⟩
        have hXne : X ≠ T₂ := fun h => hXNotTch (h ▸ hT₂Tch)
        exact (Finset.mem_filter.mp hP₂Priv).2.2 X hXM₀ hXne
      · have hSubU : X ⊆ U_K := fun z hz => Finset.mem_biUnion.mpr ⟨X, hXK, hz⟩
        exact Disjoint.mono_right hSubU
          (Finset.disjoint_insert_left.mpr ⟨hCenterNotUK T₂ hT₂S, hDisjE₂U⟩)
    have hDisjP₁Base : ∀ X ∈ insert P₂ (M_keep ∪ K), Disjoint P₁ X := by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hXB
      · exact hDisjP₁₂
      · rcases Finset.mem_union.mp hXB with hXM | hXK
        · rcases Finset.mem_sdiff.mp (hKeepSub hXM) with ⟨hXM₀, hXNotTch⟩
          have hXne : X ≠ T₁ := fun h => hXNotTch (h ▸ hT₁Tch)
          exact (Finset.mem_filter.mp hP₁Priv).2.2 X hXM₀ hXne
        · have hSubU : X ⊆ U_K := fun z hz => Finset.mem_biUnion.mpr ⟨X, hXK, hz⟩
          exact Disjoint.mono_right hSubU
            (Finset.disjoint_insert_left.mpr ⟨hCenterNotUK T₁ hT₁S, hDisjE₁U⟩)
    have hP₂Not : P₂ ∉ M_keep ∪ K :=
      notMem_of_nonempty_disjoint (hNonemptyF P₂ hP₂F) hDisjP₂Base
    have hP₁Not : P₁ ∉ insert P₂ (M_keep ∪ K) :=
      notMem_of_nonempty_disjoint (hNonemptyF P₁ hP₁F) hDisjP₁Base
    let M_final := insert P₁ (insert P₂ (M_keep ∪ K))
    have hFinalSub : M_final ⊆ F :=
      Finset.insert_subset_iff.mpr ⟨hP₁F, Finset.insert_subset_iff.mpr ⟨hP₂F, hBaseMatch.2.1⟩⟩
    have hFinalMatch : IsSetMatching M_final :=
      insert_isSetMatching (insert_isSetMatching hBaseMatch.1 hDisjP₂Base) hDisjP₁Base
    have hLe := hMax M_final hFinalSub hFinalMatch
    dsimp [M_final] at hLe
    rw [Finset.card_insert_of_notMem hP₁Not, Finset.card_insert_of_notMem hP₂Not] at hLe
    omega

/-- **Center-Removal Cardinality Bound (Equation (2)):**
Removing the centers of any `q ≤ 2` large anchors deletes at most `q * h(D)` triples and
leaves a residual family covered by `v - q` retained anchors with intersecting private families,
yielding `|F| ≤ q * h(D) + ⌊(v - q)(B(D) + h(D)) / 2⌋`. -/
private lemma center_removal_card_le {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 4 ≤ D) {F M₀ S_sel : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree (D + 1) F)
    (hM₀F : M₀ ⊆ F) (hMatch₀ : IsSetMatching M₀)
    (hMax : ∀ M ⊆ F, IsSetMatching M → M.card ≤ M₀.card)
    (hS_sub : S_sel ⊆ M₀) (hS_card : S_sel.card ≤ 2)
    (hLarge : ∀ T ∈ S_sel, 4 * D < (privateFamily F M₀ T).card) :
    F.card ≤ S_sel.card * sunflowerH D +
      ((M₀.card - S_sel.card) * (sunflowerB D + sunflowerH D)) / 2 := by
  by_cases hFne : F.Nonempty
  · obtain ⟨A₀, hA₀F⟩ := hFne
    obtain ⟨x₀, _⟩ := Finset.card_pos.mp (by rw [h3 A₀ hA₀F]; omega)
    obtain ⟨_, _, hPairD⟩ := (isSunflowerFree_iff_three_obstructions (by omega) h3).mp hSF
    obtain ⟨_, _, hPrivInt⟩ := max_matching_props h3 hM₀F hMatch₀ hMax
    have hExCenter : ∀ T : Finset α, ∃ x : α,
        T ∈ S_sel → ∀ A ∈ privateFamily F M₀ T, x ∈ A := by
      intro T
      by_cases hTS : T ∈ S_sel
      · obtain ⟨x, hx⟩ := intersecting_triples_star_of_gt_four_mul hD h3 hSF
          (Finset.filter_subset _ F) (hPrivInt T (hS_sub hTS)) (hLarge T hTS)
        exact ⟨x, fun _ => hx⟩
      · exact ⟨x₀, fun h => False.elim (hTS h)⟩
    choose center hCenter using hExCenter
    let C_del := S_sel.image center
    let F_res := F.filter (fun A => Disjoint A C_del)
    let M_ret := M₀ \ S_sel
    have hDelBound : F.card ≤ F_res.card + S_sel.card * sunflowerH D := by
      have hPart := Finset.card_filter_add_card_filter_not (s := F)
        (p := fun A => Disjoint A C_del)
      have hDelSub : F.filter (fun A => ¬ Disjoint A C_del) ⊆
          C_del.biUnion (fun c => F.filter (fun A => c ∈ A)) := by
        intro A hAf
        rcases Finset.mem_filter.mp hAf with ⟨hAF, hnd⟩
        obtain ⟨c, hcA, hcC⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨hAF, hcA⟩⟩
      have hDelCard : (F.filter (fun A => ¬ Disjoint A C_del)).card ≤
          S_sel.card * sunflowerH D := by
        calc
          (F.filter (fun A => ¬ Disjoint A C_del)).card
              ≤ (C_del.biUnion (fun c => F.filter (fun A => c ∈ A))).card :=
                Finset.card_le_card hDelSub
          _ ≤ ∑ c ∈ C_del, vertexDegree F c := Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ C_del, sunflowerH D :=
                Finset.sum_le_sum (fun c _ => vertexDegree_le_sunflowerH (by omega) h3 hSF c)
          _ = C_del.card * sunflowerH D := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ S_sel.card * sunflowerH D :=
                Nat.mul_le_mul_right _ Finset.card_image_le
      dsimp [F_res]
      omega
    have hRetCover : ∀ A ∈ F_res, ∃ T ∈ M_ret, ¬ Disjoint A T := by
      intro A hAF_res
      by_contra hNoCov
      push Not at hNoCov
      exact unified_center_removal_exchange hD h3 hPairD hM₀F hMatch₀ hMax
        hS_sub hS_card center hLarge hCenter
        (M_drop := ∅) (K := {A})
        (Finset.empty_subset _) (by simp)
        (Finset.singleton_subset_iff.mpr hAF_res)
        (by intro X hX Y hY hne
            rw [Finset.mem_coe, Finset.mem_singleton] at hX hY
            exfalso; exact hne (hX.trans hY.symm))
        (by simp)
        (by intro X hX T' hT'
            rw [Finset.mem_singleton] at hX; subst hX
            exact hNoCov T' (Finset.mem_sdiff.mp hT').1)
        (by intro T_ret hTr; cases Finset.notMem_empty T_ret hTr)
    have hRetPrivInt : ∀ T_ret ∈ M_ret,
        ∀ A₁ ∈ privateFamily F_res M_ret T_ret,
        ∀ A₂ ∈ privateFamily F_res M_ret T_ret, ¬ Disjoint A₁ A₂ := by
      intro T_ret hTrRet A₁ hA₁ A₂ hA₂ hDisj₁₂
      rcases Finset.mem_filter.mp hA₁ with ⟨hA₁Res, hHit₁, hAvoid₁⟩
      rcases Finset.mem_filter.mp hA₂ with ⟨hA₂Res, hHit₂, hAvoid₂⟩
      have hA₁neA₂ : A₁ ≠ A₂ := by
        intro hEq; subst hEq
        obtain ⟨z, hz⟩ := Finset.card_pos.mp
          (by rw [h3 A₁ (Finset.mem_filter.mp hA₁Res).1]; omega)
        exact Finset.disjoint_left.mp hDisj₁₂ hz hz
      exact unified_center_removal_exchange hD h3 hPairD hM₀F hMatch₀ hMax
        hS_sub hS_card center hLarge hCenter
        (M_drop := {T_ret}) (K := {A₁, A₂})
        (Finset.singleton_subset_iff.mpr hTrRet) (by simp)
        (by intro X hX
            rcases Finset.mem_insert.mp hX with rfl | h2
            · exact hA₁Res
            · rw [Finset.mem_singleton] at h2; subst h2; exact hA₂Res)
        (by intro X hX Y hY hne
            change Disjoint X Y
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hX) with rfl | hX2 <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hY) with rfl | hY2
            · exfalso; exact hne rfl
            · rw [Finset.mem_singleton] at hY2; subst hY2; exact hDisj₁₂
            · rw [Finset.mem_singleton] at hX2; subst hX2; exact hDisj₁₂.symm
            · rw [Finset.mem_singleton] at hX2 hY2; exfalso; exact hne (hX2.trans hY2.symm))
        (by rw [Finset.card_pair hA₁neA₂, Finset.card_singleton])
        (by intro X hX T' hT'
            rcases Finset.mem_sdiff.mp hT' with ⟨hT'Ret, hT'NotDrop⟩
            have hT'ne : T' ≠ T_ret := fun h => hT'NotDrop (Finset.mem_singleton.mpr h)
            rcases Finset.mem_insert.mp hX with rfl | h2
            · exact hAvoid₁ T' hT'Ret hT'ne
            · rw [Finset.mem_singleton] at h2; subst h2; exact hAvoid₂ T' hT'Ret hT'ne)
        (by intro Tr hTr X hX
            rw [Finset.mem_singleton] at hTr; subst hTr
            rcases Finset.mem_insert.mp hX with rfl | h2
            · exact hHit₁
            · rw [Finset.mem_singleton] at h2; subst h2; exact hHit₂)
    have hDouble := anchor_cover_double_count F_res M_ret hRetCover
    have hTermLe : ∀ T_ret ∈ M_ret,
        (closedNeighborhood F_res T_ret).card + (privateFamily F_res M_ret T_ret).card ≤
          sunflowerB D + sunflowerH D := by
      intro T_ret hTrRet
      have hTrF : T_ret ∈ F := hM₀F (Finset.mem_sdiff.mp hTrRet).1
      have hNle : (closedNeighborhood F_res T_ret).card ≤ sunflowerB D :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ F))).trans
          (closedNeighborhood_card_le (by omega) h3 hSF hTrF)
      have hPle : (privateFamily F_res M_ret T_ret).card ≤ sunflowerH D :=
        intersecting_triples_card_le_h hD h3 hSF
          ((Finset.filter_subset _ F_res).trans (Finset.filter_subset _ F))
          (hRetPrivInt T_ret hTrRet)
      exact Nat.add_le_add hNle hPle
    have hRetCard : M_ret.card = M₀.card - S_sel.card := by
      have := Finset.card_sdiff_add_card_eq_card hS_sub
      dsimp [M_ret]; omega
    have hFres2 : 2 * F_res.card ≤ (M₀.card - S_sel.card) * (sunflowerB D + sunflowerH D) := by
      calc
        2 * F_res.card
            ≤ ∑ T_ret ∈ M_ret,
                ((closedNeighborhood F_res T_ret).card +
                 (privateFamily F_res M_ret T_ret).card) := hDouble
        _ ≤ ∑ _T_ret ∈ M_ret, (sunflowerB D + sunflowerH D) := Finset.sum_le_sum hTermLe
        _ = (M₀.card - S_sel.card) * (sunflowerB D + sunflowerH D) := by
            rw [Finset.sum_const, smul_eq_mul, hRetCard]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]
    exact Nat.zero_le _

/-- **General Rank-3 Sunflower-Free Upper Bound (`D = r - 1 ≥ 4`, `r ≥ 5`):**
Every `3`-uniform `(D + 1)`-sunflower-free family `F` on any ground set `α` satisfies
`F.card ≤ sunflowerUpperBound D`. -/
theorem sunflower_free_triples_upper_bound {α : Type*} [DecidableEq α]
    {D : ℕ} (hD : 4 ≤ D) {F : Finset (Finset α)}
    (h3 : IsThreeUniform F) (hSF : IsSunflowerFree (D + 1) F) :
    F.card ≤ sunflowerUpperBound D := by
  obtain ⟨hMatchD, _, _⟩ := (isSunflowerFree_iff_three_obstructions (by omega) h3).mp hSF
  obtain ⟨M₀, hM₀F, hMatch₀, hMax⟩ := exists_max_matching F
  obtain ⟨hCover₀, _, hPrivInt₀⟩ := max_matching_props h3 hM₀F hMatch₀ hMax
  have hv_le : M₀.card ≤ D := hMatchD M₀ hM₀F hMatch₀
  let L_set := M₀.filter (fun T => 4 * D < (privateFamily F M₀ T).card)
  have hDouble₀ := anchor_cover_double_count F M₀ hCover₀
  by_cases hL0 : L_set.card = 0
  · -- Case 0: no large anchors
    have hLempty : L_set = ∅ := Finset.card_eq_zero.mp hL0
    have hSmall : ∀ T ∈ M₀, (privateFamily F M₀ T).card ≤ 4 * D := by
      intro T hTM₀
      by_contra hgt
      have : T ∈ L_set := Finset.mem_filter.mpr ⟨hTM₀, by omega⟩
      rw [hLempty] at this
      exact Finset.notMem_empty T this
    have h2F : 2 * F.card ≤ D * (sunflowerB D + 4 * D) := by
      calc
        2 * F.card
            ≤ ∑ T ∈ M₀, ((closedNeighborhood F T).card + (privateFamily F M₀ T).card) :=
              hDouble₀
        _ ≤ ∑ _T ∈ M₀, (sunflowerB D + 4 * D) := Finset.sum_le_sum (fun T hT =>
              Nat.add_le_add (closedNeighborhood_card_le (by omega) h3 hSF (hM₀F hT))
                (hSmall T hT))
        _ = M₀.card * (sunflowerB D + 4 * D) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ D * (sunflowerB D + 4 * D) := Nat.mul_le_mul_right _ hv_le
    have hLeNone : F.card ≤ boundNone D := by dsimp [boundNone]; omega
    exact hLeNone.trans (le_max_left _ _)
  · by_cases hL1 : L_set.card = 1
    · -- Case 1: exactly one large anchor
      obtain ⟨T_big, hLEq⟩ := Finset.card_eq_one.mp hL1
      have hTbigM₀ : T_big ∈ M₀ := by
        have : T_big ∈ L_set := by rw [hLEq]; exact Finset.mem_singleton_self T_big
        exact (Finset.mem_filter.mp this).1
      have hv_ge1 : 1 ≤ M₀.card := Finset.card_pos.mpr ⟨T_big, hTbigM₀⟩
      -- Bound 1a: direct double-counting (1)
      have hSmallOther : ∀ T ∈ M₀.erase T_big, (privateFamily F M₀ T).card ≤ 4 * D := by
        intro T hTer
        rcases Finset.mem_erase.mp hTer with ⟨hne, hTM₀⟩
        by_contra hgt
        have : T ∈ L_set := Finset.mem_filter.mpr ⟨hTM₀, by omega⟩
        rw [hLEq, Finset.mem_singleton] at this
        exact hne this
      have h2F_1a : 2 * F.card ≤
          D * sunflowerB D + (D - 1) * (4 * D) + sunflowerH D := by
        calc
          2 * F.card
              ≤ ∑ T ∈ M₀, ((closedNeighborhood F T).card + (privateFamily F M₀ T).card) :=
                hDouble₀
          _ = ((closedNeighborhood F T_big).card + (privateFamily F M₀ T_big).card) +
              ∑ T ∈ M₀.erase T_big,
                ((closedNeighborhood F T).card + (privateFamily F M₀ T).card) :=
              (Finset.add_sum_erase M₀ _ hTbigM₀).symm
          _ ≤ (sunflowerB D + sunflowerH D) +
              ∑ _T ∈ M₀.erase T_big, (sunflowerB D + 4 * D) := by
              refine Nat.add_le_add
                (Nat.add_le_add
                  (closedNeighborhood_card_le (by omega) h3 hSF (hM₀F hTbigM₀))
                  (intersecting_triples_card_le_h hD h3 hSF
                    (Finset.filter_subset _ F) (hPrivInt₀ T_big hTbigM₀)))
                (Finset.sum_le_sum (fun T hTer =>
                  Nat.add_le_add
                    (closedNeighborhood_card_le (by omega) h3 hSF
                      (hM₀F (Finset.mem_of_mem_erase hTer)))
                    (hSmallOther T hTer)))
          _ = (sunflowerB D + sunflowerH D) + (M₀.card - 1) * (sunflowerB D + 4 * D) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hTbigM₀]
          _ ≤ (sunflowerB D + sunflowerH D) + (D - 1) * (sunflowerB D + 4 * D) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
          _ = D * sunflowerB D + (D - 1) * (4 * D) + sunflowerH D := by
              have hd1 : 1 + (D - 1) = D := by omega
              calc
                (sunflowerB D + sunflowerH D) + (D - 1) * (sunflowerB D + 4 * D)
                    = (1 + (D - 1)) * sunflowerB D + (D - 1) * (4 * D) + sunflowerH D := by ring
                _ = D * sunflowerB D + (D - 1) * (4 * D) + sunflowerH D := by rw [hd1]
      have h1a : F.card ≤ (D * sunflowerB D + (D - 1) * (4 * D) + sunflowerH D) / 2 := by omega
      -- Bound 1b: center-removal inequality (2) with q = 1
      have hCR1 := center_removal_card_le hD h3 hSF hM₀F hMatch₀ hMax
        (Finset.filter_subset _ M₀) (by omega : L_set.card ≤ 2)
        (fun T hTL => (Finset.mem_filter.mp hTL).2)
      rw [hL1, Nat.one_mul] at hCR1
      have hMono1 : ((M₀.card - 1) * (sunflowerB D + sunflowerH D)) / 2 ≤
          ((D - 1) * (sunflowerB D + sunflowerH D)) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
      have h1b : F.card ≤ sunflowerH D + ((D - 1) * (sunflowerB D + sunflowerH D)) / 2 := by
        omega
      have hLeOne : F.card ≤ boundOne D := le_min h1a h1b
      exact hLeOne.trans ((le_max_left _ _).trans (le_max_right _ _))
    · -- Case 2: at least two large anchors
      have hLge2 : 2 ≤ L_set.card := by omega
      obtain ⟨S_sel, hSL, hS2⟩ := Finset.exists_subset_card_eq hLge2
      have hCR2 := center_removal_card_le hD h3 hSF hM₀F hMatch₀ hMax
        (hSL.trans (Finset.filter_subset _ M₀)) (by omega : S_sel.card ≤ 2)
        (fun T hTS => (Finset.mem_filter.mp (hSL hTS)).2)
      rw [hS2] at hCR2
      have hMono2 : ((M₀.card - 2) * (sunflowerB D + sunflowerH D)) / 2 ≤
          ((D - 2) * (sunflowerB D + sunflowerH D)) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
      have hLeTwo : F.card ≤ boundTwo D := by dsimp [boundTwo]; omega
      exact hLeTwo.trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### Concrete Numerical Corollaries for `r = 5, 6, 7` -/

/-- **Five-Petal Upper Bound (`f(3, 5) ≤ 132`):**
Every `3`-uniform `5`-sunflower-free family has at most `132` members. -/
theorem five_petal_upper_bound {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (h3 : IsThreeUniform F) (hSF : IsSunflowerFree 5 F) :
    F.card ≤ 132 := by
  have h := sunflower_free_triples_upper_bound (D := 4) (by omega) h3 hSF
  have hval : sunflowerUpperBound 4 = 132 := by decide
  rwa [hval] at h

/-- **Six-Petal Upper Bound (`f(3, 6) ≤ 232`):**
Every `3`-uniform `6`-sunflower-free family has at most `232` members. -/
theorem six_petal_upper_bound {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (h3 : IsThreeUniform F) (hSF : IsSunflowerFree 6 F) :
    F.card ≤ 232 := by
  have h := sunflower_free_triples_upper_bound (D := 5) (by omega) h3 hSF
  have hval : sunflowerUpperBound 5 = 232 := by decide
  rwa [hval] at h

/-- **Seven-Petal Upper Bound (`f(3, 7) ≤ 417`):**
Every `3`-uniform `7`-sunflower-free family has at most `417` members. -/
theorem seven_petal_upper_bound {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (h3 : IsThreeUniform F) (hSF : IsSunflowerFree 7 F) :
    F.card ≤ 417 := by
  have h := sunflower_free_triples_upper_bound (D := 6) (by omega) h3 hSF
  have hval : sunflowerUpperBound 6 = 417 := by decide
  rwa [hval] at h

/-- **Combined Five-Petal Bounds (`86 ≤ f(3, 5) ≤ 132`).** -/
theorem five_petal_bounds :
    (∃ F : Finset (Finset (Fin 22)), IsThreeUniform F ∧ IsSunflowerFree 5 F ∧ F.card = 86) ∧
    (∀ {α : Type} [DecidableEq α] (F : Finset (Finset α)),
      IsThreeUniform F → IsSunflowerFree 5 F → F.card ≤ 132) :=
  ⟨five_petal_witness_exists, fun _ h3 hSF => five_petal_upper_bound h3 hSF⟩

/-- **Combined Seven-Petal Bounds (`266 ≤ f(3, 7) ≤ 417`).** -/
theorem seven_petal_bounds :
    (∃ F : Finset (Finset (Fin 44)), IsThreeUniform F ∧ IsSunflowerFree 7 F ∧ F.card = 266) ∧
    (∀ {α : Type} [DecidableEq α] (F : Finset (Finset α)),
      IsThreeUniform F → IsSunflowerFree 7 F → F.card ≤ 417) :=
  ⟨seven_petal_witness_exists, fun _ h3 hSF => seven_petal_upper_bound h3 hSF⟩

end TruthMines.SunflowerBounds
