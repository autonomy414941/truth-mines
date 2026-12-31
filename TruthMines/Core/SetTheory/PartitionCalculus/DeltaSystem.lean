/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Zorn

/-!
# Shanin's Δ-System Lemma

This module formalizes the **Δ-System Lemma** (also known as the **Sunflower Lemma** for infinite
families of sets), both for finite sets and for arbitrary bounded-cardinality sets:

- `IsDeltaSystem`, `IsFinsetDeltaSystem`, and `isFinsetDeltaSystem_iff_isDeltaSystem`:
  Δ-systems (sunflowers) for families of sets and finite sets, and their equivalence.
- `delta_system_lemma_finset`: the finite-set Δ-System Lemma for every uncountable regular
  cardinal `κ` (Kunen, *Set Theory*, Chapter II, Theorem 1.5).
- `delta_system_lemma_uncountable`: specialization to `κ = ℵ₁`.
- `delta_system_lemma_cardinal`: **Shanin's General Cardinal Δ-System Lemma** (Shanin 1946;
  Kunen, Chapter II, Theorem 1.6; Jech, *Set Theory*, 3rd ed., Theorem 9.18), proved via Fodor's
  pressing-down lemma (`exists_isStationary_preimage_singleton`).
- `delta_system_lemma_pow`: explicit specialization to `κ = Order.succ (2 ^ lam)` and
  `θ = Order.succ lam` for families of sets of cardinality at most `lam` (`ℵ₀ ≤ lam`).
-/

@[expose] public section

set_option autoImplicit false

universe u

open Cardinal Order Ordinal Set

namespace TruthMines.Core.SetTheory.PartitionCalculus

/-! ### Δ-systems -/

/-- A family `ℱ` of sets forms a **Δ-system** (sunflower) with root `root` if every two
distinct members of `ℱ` have intersection `root`. -/
def IsDeltaSystem {α : Type*} (ℱ : Set (Set α)) (root : Set α) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → A ∩ B = root

/-- A family `ℱ` of finite sets forms a **Δ-system** (sunflower) with root `r` if every two
distinct members of `ℱ` have intersection `r`. -/
def IsFinsetDeltaSystem {α : Type*} [DecidableEq α] (ℱ : Set (Finset α)) (r : Finset α) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → A ∩ B = r

theorem IsDeltaSystem.mono {α : Type*} {ℱ 𝒢 : Set (Set α)} {root : Set α}
    (h : IsDeltaSystem ℱ root) (hsub : 𝒢 ⊆ ℱ) : IsDeltaSystem 𝒢 root :=
  fun _ hA _ hB hne => h _ (hsub hA) _ (hsub hB) hne

theorem IsFinsetDeltaSystem.mono {α : Type*} [DecidableEq α] {ℱ 𝒢 : Set (Finset α)}
    {r : Finset α} (h : IsFinsetDeltaSystem ℱ r) (hsub : 𝒢 ⊆ ℱ) :
    IsFinsetDeltaSystem 𝒢 r :=
  fun _ hA _ hB hne => h _ (hsub hA) _ (hsub hB) hne

/-- Bridge between finite-set Δ-systems and general set Δ-systems. -/
theorem isFinsetDeltaSystem_iff_isDeltaSystem {α : Type*} [DecidableEq α]
    {ℱ : Set (Finset α)} {r : Finset α} :
    IsFinsetDeltaSystem ℱ r ↔
      IsDeltaSystem ((fun s : Finset α => (s : Set α)) '' ℱ) (r : Set α) := by
  constructor
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun heq => hne (congrArg _ heq)
    rw [← Finset.coe_inter, h A hA B hB hAB]
  · intro h A hA B hB hne
    have hne' : (A : Set α) ≠ (B : Set α) := fun heq => hne (Finset.coe_injective heq)
    have hinter := h (A : Set α) ⟨A, hA, rfl⟩ (B : Set α) ⟨B, hB, rfl⟩ hne'
    rw [← Finset.coe_inter] at hinter
    exact Finset.coe_injective hinter

/-! ### Finite-Set Δ-System Lemma -/

private theorem delta_system_lemma_finset_uniform {α : Type u} [DecidableEq α]
    {κ : Cardinal.{u}} (hκ_unc : ℵ₀ < κ) (hκ_reg : κ.IsRegular) :
    ∀ (n : ℕ) (ℱ : Set (Finset α)), κ ≤ #ℱ → (∀ A ∈ ℱ, A.card = n) →
      ∃ (𝒢 : Set (Finset α)) (r : Finset α),
        𝒢 ⊆ ℱ ∧ κ ≤ #𝒢 ∧ IsFinsetDeltaSystem 𝒢 r := by
  intro n
  induction n with
  | zero =>
    intro ℱ hℱ hcard
    refine ⟨ℱ, ∅, Subset.rfl, hℱ, fun A hA B hB hne => ?_⟩
    exfalso
    exact hne ((Finset.card_eq_zero.1 (hcard A hA)).trans (Finset.card_eq_zero.1 (hcard B hB)).symm)
  | succ n ih =>
    intro ℱ hℱ hcard
    by_cases hhit : ∃ x : α, κ ≤ #{A : Finset α | A ∈ ℱ ∧ x ∈ A}
    · obtain ⟨x, hx⟩ := hhit
      let ℱ₁ : Set (Finset α) := {A | A ∈ ℱ ∧ x ∈ A}
      let ℱ₂ : Set (Finset α) := (fun A => A.erase x) '' ℱ₁
      have hinj : InjOn (fun A : Finset α => A.erase x) ℱ₁ := by
        intro A hA B hB hAB
        dsimp only at hAB
        rw [← Finset.insert_erase hA.2, ← Finset.insert_erase hB.2, hAB]
      have hℱ₂_card : κ ≤ #ℱ₂ := by
        have hmk : #ℱ₂ = #ℱ₁ := Cardinal.mk_image_eq_of_injOn _ _ hinj
        rw [hmk]
        exact hx
      have hℱ₂_unif : ∀ B ∈ ℱ₂, B.card = n := by
        rintro _ ⟨A, ⟨hA, hxA⟩, rfl⟩
        rw [Finset.card_erase_of_mem hxA, hcard A hA]
        exact Nat.pred_succ n
      obtain ⟨𝒢₂, r₂, h𝒢₂_sub, h𝒢₂_card, h𝒢₂_ds⟩ := ih ℱ₂ hℱ₂_card hℱ₂_unif
      let 𝒢 : Set (Finset α) := {A | A ∈ ℱ₁ ∧ A.erase x ∈ 𝒢₂}
      have h𝒢_sub : 𝒢 ⊆ ℱ := fun A hA => hA.1.1
      have h𝒢_img : (fun A : Finset α => A.erase x) '' 𝒢 = 𝒢₂ := by
        ext B
        constructor
        · rintro ⟨A, hA, rfl⟩
          exact hA.2
        · intro hB
          obtain ⟨A, hA₁, rfl⟩ := h𝒢₂_sub hB
          exact ⟨A, ⟨hA₁, hB⟩, rfl⟩
      have h𝒢_card : κ ≤ #𝒢 := by
        have hmk : #𝒢₂ = #𝒢 := by
          rw [← h𝒢_img]
          exact Cardinal.mk_image_eq_of_injOn _ _ (hinj.mono fun A hA => hA.1)
        rw [← hmk]
        exact h𝒢₂_card
      refine ⟨𝒢, insert x r₂, h𝒢_sub, h𝒢_card, fun A hA B hB hne => ?_⟩
      have hne' : A.erase x ≠ B.erase x := fun heq => hne (hinj hA.1 hB.1 heq)
      have hinter := h𝒢₂_ds (A.erase x) hA.2 (B.erase x) hB.2 hne'
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      by_cases hyx : y = x
      · subst hyx
        simp [hA.1.2, hB.1.2]
      · have hy : y ∈ A.erase x ∩ B.erase x ↔ y ∈ r₂ := by rw [hinter]
        simp only [Finset.mem_inter, Finset.mem_erase, hyx, ne_eq, not_false_eq_true,
          true_and] at hy
        simp [hyx, hy]
    · push Not at hhit
      -- No element appears in κ many members of ℱ; Zorn's lemma gives a pairwise disjoint subfamily
      -- of cardinality at least κ.
      let 𝒟 : Set (Set (Finset α)) := {𝒢 | 𝒢 ⊆ ℱ ∧ 𝒢.Pairwise Disjoint}
      have hzorn : ∀ c ⊆ 𝒟, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒟, ∀ s ∈ c, s ⊆ ub := by
        intro c hc hchain
        refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
        intro A hA B hB hne
        obtain ⟨s₁, hs₁, hAs₁⟩ := mem_sUnion.1 hA
        obtain ⟨s₂, hs₂, hBs₂⟩ := mem_sUnion.1 hB
        rcases hchain.total hs₁ hs₂ with h₁₂ | h₂₁
        · exact (hc hs₂).2 (h₁₂ hAs₁) hBs₂ hne
        · exact (hc hs₁).2 hAs₁ (h₂₁ hBs₂) hne
      obtain ⟨𝒢, h𝒢_mem, h𝒢_max⟩ := zorn_subset 𝒟 hzorn
      have h𝒢_card : κ ≤ #𝒢 := by
        by_contra hlt
        push Not at hlt
        let U : Set α := ⋃ A ∈ 𝒢, (A : Set α)
        have hU_lt : #U < κ := by
          rw [Cardinal.card_biUnion_lt_iff_forall_of_isRegular hκ_reg hlt]
          intro A _
          exact (Cardinal.lt_aleph0_iff_set_finite.2 A.finite_toSet).trans hκ_unc
        let ℱ_hit : Set (Finset α) := ⋃ x ∈ U, {A : Finset α | A ∈ ℱ ∧ x ∈ A}
        have hhit_lt : #ℱ_hit < κ := by
          rw [Cardinal.card_biUnion_lt_iff_forall_of_isRegular hκ_reg hU_lt]
          intro x _
          exact hhit x
        have hdiff_ne : (ℱ \ ℱ_hit).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          exact ((Cardinal.mk_le_mk_of_subset hempty).trans_lt hhit_lt).not_ge hℱ
        obtain ⟨A₀, hA₀_mem, hA₀_not_hit⟩ := hdiff_ne
        have hA₀_disj : ∀ B ∈ 𝒢, Disjoint A₀ B := by
          intro B hB
          rw [Finset.disjoint_left]
          intro x hxA₀ hxB
          apply hA₀_not_hit
          exact mem_biUnion (mem_biUnion hB hxB) ⟨hA₀_mem, hxA₀⟩
        have hA₀_not_mem : A₀ ∉ 𝒢 := by
          intro hA₀𝒢
          have hne_A₀ : A₀.Nonempty :=
            Finset.card_pos.1 (by rw [hcard A₀ hA₀_mem]; exact Nat.succ_pos n)
          obtain ⟨x, hx⟩ := hne_A₀
          exact Finset.disjoint_left.1 (hA₀_disj A₀ hA₀𝒢) hx hx
        have hins_mem : insert A₀ 𝒢 ∈ 𝒟 := by
          refine ⟨insert_subset hA₀_mem h𝒢_mem.1, ?_⟩
          intro A hA B hB hne
          rcases mem_insert_iff.1 hA with rfl | hA'
          · rcases mem_insert_iff.1 hB with rfl | hB'
            · exact (hne rfl).elim
            · exact hA₀_disj B hB'
          · rcases mem_insert_iff.1 hB with rfl | hB'
            · exact (hA₀_disj A hA').symm
            · exact h𝒢_mem.2 hA' hB' hne
        exact hA₀_not_mem (h𝒢_max hins_mem (subset_insert A₀ 𝒢) (mem_insert A₀ 𝒢))
      refine ⟨𝒢, ∅, h𝒢_mem.1, h𝒢_card, fun A hA B hB hne => ?_⟩
      exact Finset.disjoint_iff_inter_eq_empty.1 (h𝒢_mem.2 hA hB hne)

/-- **Finite-Set Δ-System Lemma** (Kunen, Chapter II, Theorem 1.5): for any uncountable regular
cardinal `κ`, every family `ℱ` of finite sets with `κ ≤ #ℱ` contains a Δ-system subfamily
`𝒢 ⊆ ℱ` with `κ ≤ #𝒢`. -/
theorem delta_system_lemma_finset {α : Type u} [DecidableEq α] {κ : Cardinal.{u}}
    (hκ_unc : ℵ₀ < κ) (hκ_reg : κ.IsRegular)
    {ℱ : Set (Finset α)} (hℱ : κ ≤ #ℱ) :
    ∃ (𝒢 : Set (Finset α)) (r : Finset α),
      𝒢 ⊆ ℱ ∧ κ ≤ #𝒢 ∧ IsFinsetDeltaSystem 𝒢 r := by
  have hnat_lt : #(ULift.{u} ℕ) < κ.ord.cof := by
    rw [hκ_reg.cof_ord, Cardinal.mk_uLift, Cardinal.mk_denumerable, Cardinal.lift_aleph0]
    exact hκ_unc
  obtain ⟨⟨n⟩, ℱ', hℱ'_sub, hℱ'_card, hℱ'_eq⟩ :=
    Cardinal.infinite_pigeonhole_set (fun A : ℱ => ULift.up.{u} A.1.card) κ hℱ
      hκ_reg.aleph0_le hnat_lt
  obtain ⟨𝒢, r, h𝒢_sub, h𝒢_card, h𝒢_ds⟩ :=
    delta_system_lemma_finset_uniform hκ_unc hκ_reg n ℱ' hℱ'_card
      (fun A hA => congrArg ULift.down (hℱ'_eq hA))
  exact ⟨𝒢, r, h𝒢_sub.trans hℱ'_sub, h𝒢_card, h𝒢_ds⟩

/-- **Uncountable Finite-Set Δ-System Lemma** (`κ = ℵ₁`): every uncountable family `ℱ` of finite
sets contains an uncountable Δ-system subfamily. -/
theorem delta_system_lemma_uncountable {α : Type u} [DecidableEq α]
    {ℱ : Set (Finset α)} (hℱ : ℵ₁ ≤ #ℱ) :
    ∃ (𝒢 : Set (Finset α)) (r : Finset α),
      𝒢 ⊆ ℱ ∧ ℵ₁ ≤ #𝒢 ∧ IsFinsetDeltaSystem 𝒢 r :=
  delta_system_lemma_finset Cardinal.aleph0_lt_aleph_one Cardinal.isRegular_aleph_one hℱ

/-! ### General Cardinal Δ-System Lemma (Shanin 1946) -/

private lemma mk_Iio_toType_lt {c : Cardinal.{u}} (i : c.ord.ToType) : #(Set.Iio i) < c := by
  simpa [Cardinal.mk_ord_toType] using
    Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])

private lemma isRegularCardinalOrder_toType_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩

private lemma isStationary_inter_isClub {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {s c : Set α} (hα : Order.cof α ≠ ℵ₀) (hs : IsStationary s) (hc : IsClub c) :
    IsStationary (s ∩ c) := by
  intro d hd
  have hcd := hc.inter hα hd
  obtain ⟨x, hx⟩ := hs hcd
  exact ⟨x, ⟨hx.1, hx.2.1⟩, hx.2.2⟩

private lemma isClub_Ioi {α : Type*} [LinearOrder α] [NoMaxOrder α] (a : α) :
    IsClub (Set.Ioi a) := by
  refine ⟨?_, ?_⟩
  · intro t ht ht₀ _ x hx
    obtain ⟨y, hy⟩ := ht₀
    exact (ht hy).trans_le (hx.1 hy)
  · intro x
    obtain ⟨y, hy⟩ := exists_gt (max a x)
    exact ⟨y, (le_max_left a x).trans_lt hy, (le_max_right a x).trans hy.le⟩

private lemma card_eq_of_isStationary_toType_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {S : Set κ.ord.ToType} (hS : IsStationary S) : #S = κ := by
  have : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.2 hκ.ord_pos.ne'
  have : NoTopOrder κ.ord.ToType := Order.one_lt_cof_iff.1 (by
    rw [Ordinal.cof_toType, hκ.cof_ord]
    exact Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le)
  have : NoMaxOrder κ.ord.ToType := (noTopOrder_iff_noMaxOrder _).1 inferInstance
  have hScof : IsCofinal S := by
    intro a
    obtain ⟨b, hbS, hba⟩ := hS (isClub_Ioi a)
    exact ⟨b, hbS, hba.le⟩
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_subtype_le S).trans_eq (Cardinal.mk_ord_toType κ)
  · have := Order.cof_le hScof
    rwa [Ordinal.cof_toType, hκ.cof_ord] at this

/-- For any regular cardinal `μ < κ` with `κ` regular, the set of elements of `κ.ord.ToType`
whose initial segment has cofinality `μ` is stationary in `κ.ord.ToType`. -/
private lemma isStationary_cof_eq {κ μ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hμ : μ.IsRegular) (hμκ : μ < κ) :
    IsStationary {δ : κ.ord.ToType | Order.cof (Set.Iio δ) = μ} := by
  let _ : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_toType_ord hκ
  intro D hD
  let e := Order.enum D hD.isCofinal
  let f : κ.ord.ToType → κ.ord.ToType := Subtype.val ∘ e
  have hf_norm : Order.IsNormal f := hD.isNormal_enum
  have hμ_ord : μ.ord < κ.ord := Cardinal.ord_lt_ord.2 hμκ
  let xμ : κ.ord.ToType := Ordinal.ToType.mk ⟨μ.ord, hμ_ord⟩
  -- Build an order isomorphism `μ.ord.ToType ≃o Set.Iio xμ`.
  let iso : μ.ord.ToType ≃o Set.Iio xμ :=
    { toFun := fun y =>
        ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1, (Ordinal.ToType.mk.symm y).2.trans hμ_ord⟩,
          by
            change Ordinal.ToType.mk _ < Ordinal.ToType.mk _
            rw [OrderIso.lt_iff_lt]
            exact (Ordinal.ToType.mk.symm y).2⟩
      invFun := fun z =>
        Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm z.1).1, by
          have hz : Ordinal.ToType.mk.symm z.1 < Ordinal.ToType.mk.symm xμ :=
            (Ordinal.ToType.mk.symm).strictMono z.2
          rw [OrderIso.symm_apply_apply] at hz
          exact hz⟩
      left_inv := fun y => by simp
      right_inv := fun z => by ext; simp
      map_rel_iff' := fun {y₁ y₂} => by
        simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, OrderIso.le_iff_le]
        exact (Ordinal.ToType.mk.symm).le_iff_le }
  have hcof_xμ : Order.cof (Set.Iio xμ) = μ := by
    rw [← iso.cof_congr, Ordinal.cof_toType, hμ.cof_ord]
  have hxμ_lim : IsSuccLimit xμ := by
    refine ⟨?_, ?_⟩
    · intro hmin
      have h0 : (0 : Ordinal.{u}) < μ.ord := hμ.ord_pos
      let y0 : κ.ord.ToType := Ordinal.ToType.mk ⟨0, h0.trans hμ_ord⟩
      have hy0 : y0 < xμ := by
        change Ordinal.ToType.mk _ < Ordinal.ToType.mk _
        rw [OrderIso.lt_iff_lt]
        exact h0
      exact (hmin hy0.le).not_gt hy0
    · intro y hcov
      have hy : Ordinal.ToType.mk.symm y < Ordinal.ToType.mk.symm xμ :=
        (Ordinal.ToType.mk.symm).strictMono hcov.lt
      rw [OrderIso.symm_apply_apply] at hy
      have hy' : (Ordinal.ToType.mk.symm y).1 < μ.ord := hy
      have hsucc_lt : (Ordinal.ToType.mk.symm y).1 + 1 < μ.ord :=
        (Cardinal.isSuccLimit_ord hμ.aleph0_le).add_one_lt hy'
      let z : κ.ord.ToType :=
        Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1 + 1, hsucc_lt.trans hμ_ord⟩
      have hyz : y < z := by
        rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
        simp only [z, OrderIso.symm_apply_apply]
        exact Subtype.mk_lt_mk.2 (by
          rw [← Order.succ_eq_add_one]
          exact Order.lt_succ (Ordinal.ToType.mk.symm y).1)
      have hzx : z < xμ := by
        change Ordinal.ToType.mk _ < Ordinal.ToType.mk _
        rw [OrderIso.lt_iff_lt]
        exact hsucc_lt
      exact hcov.2 hyz hzx
  have hlub : IsLUB (f '' Set.Iio xμ) (f xμ) := by
    have hspec := (Order.isNormal_iff.1 hf_norm).2 xμ hxμ_lim
    refine ⟨?_, fun b hb => hspec b fun y hy => hb ⟨y, hy, rfl⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hf_norm.strictMono hy).le
  let g : Set.Iio xμ → Set.Iio (f xμ) := fun y => ⟨f y.1, hf_norm.strictMono y.2⟩
  have hg_strict : StrictMono g := fun y₁ y₂ h => hf_norm.strictMono h
  have hg_cof : IsCofinal (Set.range g) := by
    intro z
    by_contra h
    push Not at h
    have hbd : z.1 ∈ upperBounds (f '' Set.Iio xμ) := by
      rintro _ ⟨y, hy, rfl⟩
      exact (h (g ⟨y, hy⟩) ⟨⟨y, hy⟩, rfl⟩).le
    exact z.2.not_ge (hlub.2 hbd)
  have hcof_fx : Order.cof (Set.Iio (f xμ)) = μ := by
    rw [← Order.cof_congr_of_strictMono hg_strict hg_cof, hcof_xμ]
  exact ⟨f xμ, hcof_fx, (e xμ).2⟩

/-- **Shanin's General Cardinal Δ-System Lemma** (Shanin 1946; Kunen, Chapter II, Theorem 1.6;
Jech, *Set Theory*, 3rd ed., Theorem 9.18): if `κ` is an uncountable regular cardinal, `θ < κ`,
and `a ^ b < κ` for all `a < κ` and `b < θ`, then every family `ℱ` of sets with `κ ≤ #ℱ` and
`∀ A ∈ ℱ, #A < θ` contains a Δ-system subfamily `𝒢 ⊆ ℱ` with `κ ≤ #𝒢`. -/
theorem delta_system_lemma_cardinal {α : Type u} {κ θ : Cardinal.{u}}
    (hκ_unc : ℵ₀ < κ) (hκ_reg : κ.IsRegular) (hθ : θ < κ)
    (hpow : ∀ a < κ, ∀ b < θ, a ^ b < κ)
    {ℱ : Set (Set α)} (hℱ : κ ≤ #ℱ) (hcard : ∀ A ∈ ℱ, #A < θ) :
    ∃ (𝒢 : Set (Set α)) (root : Set α),
      𝒢 ⊆ ℱ ∧ κ ≤ #𝒢 ∧ IsDeltaSystem 𝒢 root := by
  let I := κ.ord.ToType
  have hI_card : #I = κ := Cardinal.mk_ord_toType κ
  have : Nonempty I := Ordinal.nonempty_toType_iff.2 hκ_reg.ord_pos.ne'
  have hcof_I : Order.cof I = κ := by
    rw [Ordinal.cof_toType, hκ_reg.cof_ord]
  have hcof_I_ne : Order.cof I ≠ ℵ₀ := by
    rw [hcof_I]
    exact hκ_unc.ne'
  let _ : IsRegularCardinalOrder I := isRegularCardinalOrder_toType_ord hκ_reg
  have : NoTopOrder I := Order.one_lt_cof_iff.1 (by
    rw [hcof_I]
    exact Cardinal.one_lt_aleph0.trans hκ_unc)
  have : NoMaxOrder I := (noTopOrder_iff_noMaxOrder I).1 inferInstance
  -- Step 1: Index `κ` distinct members of `ℱ` by `I`.
  have hI_le_ℱ : #I ≤ #ℱ := hI_card.le.trans hℱ
  obtain ⟨embA⟩ := (Cardinal.le_def _ _).1 hI_le_ℱ
  let A : I → Set α := fun ξ => (embA ξ).1
  have hA_inj : Function.Injective A := fun ξ₁ ξ₂ h => embA.injective (Subtype.ext h)
  have hA_mem : ∀ ξ, A ξ ∈ ℱ := fun ξ => (embA ξ).2
  -- Step 2: Embed `⋃ ξ, A ξ` into `I` to reduce to subsets of `I`.
  let U : Set α := ⋃ ξ : I, A ξ
  have hU_card : #U ≤ #I := by
    have h1 : #U ≤ Cardinal.sum (fun ξ : I => #(A ξ)) := Cardinal.mk_iUnion_le_sum_mk
    have h2 : Cardinal.sum (fun ξ : I => #(A ξ)) ≤ #I * κ := by
      calc Cardinal.sum (fun ξ : I => #(A ξ))
          ≤ Cardinal.sum (fun _ : I => κ) :=
            Cardinal.sum_le_sum _ _ fun ξ => ((hcard (A ξ) (hA_mem ξ)).trans hθ).le
        _ = #I * κ := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    rw [hI_card] at h2 ⊢
    exact h1.trans (h2.trans (Cardinal.mul_eq_self hκ_reg.aleph0_le).le)
  obtain ⟨embU⟩ := (Cardinal.le_def _ _).1 hU_card
  let B : I → Set I := fun ξ => embU '' {x : U | x.1 ∈ A ξ}
  have hB_card : ∀ ξ, #(B ξ) < θ := by
    intro ξ
    have heq : #(B ξ) = #{x : U | x.1 ∈ A ξ} := Cardinal.mk_image_eq embU.injective
    rw [heq]
    have hsub_le : #{x : U | x.1 ∈ A ξ} ≤ #(A ξ) := by
      refine Cardinal.mk_le_of_injective
        (f := fun x : {x : U | x.1 ∈ A ξ} => (⟨x.1.1, x.2⟩ : A ξ)) ?_
      intro x y h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    exact hsub_le.trans_lt (hcard (A ξ) (hA_mem ξ))
  -- Step 3: Build the closure club `C := {δ : I | ∀ ξ < δ, B ξ ⊆ Iio δ}`.
  let C : Set I := {δ : I | ∀ ξ < δ, B ξ ⊆ Set.Iio δ}
  have hC_club : IsClub C := by
    refine ⟨?_, ?_⟩
    · intro t ht ht₀ _ δ hδ ξ hξδ
      obtain ⟨γ, hγt, hξγ, hγδ⟩ := hδ.exists_between hξδ
      exact (ht hγt ξ hξγ).trans (Set.Iio_subset_Iio hγδ)
    · intro α₀
      have hstep : ∀ β : I, ∃ γ : I, β < γ ∧ ∀ ξ < β, B ξ ⊆ Set.Iio γ := by
        intro β
        have hIio_lt : #(Set.Iio β) < κ := mk_Iio_toType_lt β
        have hUβ_lt : #(⋃ ξ ∈ Set.Iio β, B ξ) < κ := by
          rw [Cardinal.card_biUnion_lt_iff_forall_of_isRegular hκ_reg hIio_lt]
          intro ξ _
          exact (hB_card ξ).trans hθ
        have hnot_cof : ¬ IsCofinal (⋃ ξ ∈ Set.Iio β, B ξ) := by
          intro hcof
          have := Order.cof_le hcof
          rw [hcof_I] at this
          exact this.not_gt hUβ_lt
        obtain ⟨b, hb⟩ := not_isCofinal_iff.1 hnot_cof
        obtain ⟨γ, hγ⟩ := exists_gt (max β b)
        refine ⟨γ, (le_max_left β b).trans_lt hγ, fun ξ hξ x hx => ?_⟩
        exact (hb x (mem_biUnion hξ hx)).trans ((le_max_right β b).trans_lt hγ)
      choose h hh_gt hh_sub using hstep
      let g : ℕ → I := Nat.rec α₀ fun _ x => h x
      have hg_bdd : BddAbove (Set.range g) := by
        refine BddAbove.of_not_isCofinal fun hcof => ?_
        have hle := Order.cof_le hcof
        rw [hcof_I] at hle
        have hr : #(Set.range g) ≤ ℵ₀ := by
          have := Cardinal.mk_range_le_lift (f := g)
          simpa using this
        exact hκ_unc.not_ge (hle.trans hr)
      let _ := WellFoundedLT.toOrderBot I
      let _ := WellFoundedLT.conditionallyCompleteLinearOrderBot I
      let δ := sSup (Set.range g)
      have hδ_lub : IsLUB (Set.range g) δ := isLUB_csSup (Set.range_nonempty g) hg_bdd
      refine ⟨δ, fun ξ hξδ => ?_, hδ_lub.1 ⟨0, rfl⟩⟩
      obtain ⟨_, ⟨n, rfl⟩, hξn, _⟩ := hδ_lub.exists_between hξδ
      have hgn1 : g (n + 1) ≤ δ := hδ_lub.1 ⟨n + 1, rfl⟩
      exact (hh_sub (g n) ξ hξn).trans (Set.Iio_subset_Iio hgn1)
  -- Step 4: Choose a regular cardinal `μ` with `θ ≤ μ < κ`.
  have hμ_exists : ∃ μ : Cardinal.{u}, μ.IsRegular ∧ θ ≤ μ ∧ μ < κ := by
    rcases Cardinal.lt_aleph0_or_isRegular_or_isSingular (c := θ) with hθ_fin | hθ_reg | hθ_sing
    · exact ⟨ℵ₀, Cardinal.isRegular_aleph0, hθ_fin.le, hκ_unc⟩
    · exact ⟨θ, hθ_reg, le_rfl, hθ⟩
    · refine ⟨Order.succ θ, Cardinal.isRegular_succ hθ_sing.aleph0_le, Order.le_succ θ, ?_⟩
      have hkonig : θ < θ ^ θ.ord.cof := Cardinal.lt_power_cof_ord hθ_sing.aleph0_le
      have hpow_lt : θ ^ θ.ord.cof < κ := hpow θ hθ θ.ord.cof hθ_sing.cof_ord_lt
      exact (Order.succ_le_of_lt hkonig).trans_lt hpow_lt
  obtain ⟨μ, hμ_reg, hθ_le_μ, hμ_lt_κ⟩ := hμ_exists
  -- Step 5: Intersect `C` with the stationary set `Sμ := {δ | cof (Iio δ) = μ}` and press down.
  let Sμ : Set I := {δ : I | Order.cof (Set.Iio δ) = μ}
  have hS_stat : IsStationary (Sμ ∩ C) :=
    isStationary_inter_isClub hcof_I_ne (isStationary_cof_eq hκ_reg hμ_reg hμ_lt_κ) hC_club
  have hpress : ∀ δ ∈ Sμ ∩ C, ∃ γ < δ, B δ ∩ Set.Iio δ ⊆ Set.Iio γ := by
    intro δ hδ
    have hcof_δ : Order.cof (Set.Iio δ) = μ := hδ.1
    let T : Set (Set.Iio δ) := {y : Set.Iio δ | y.1 ∈ B δ}
    have hT_card : #T < μ := by
      have hle : #T ≤ #(B δ) := by
        refine Cardinal.mk_le_of_injective (f := fun y : T => (⟨y.1.1, y.2⟩ : B δ)) ?_
        intro y₁ y₂ h
        exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      exact hle.trans_lt ((hB_card δ).trans_le hθ_le_μ)
    have hT_not_cof : ¬ IsCofinal T := by
      intro hcof
      have := Order.cof_le hcof
      rw [hcof_δ] at this
      exact this.not_gt hT_card
    obtain ⟨γ, hγ⟩ := not_isCofinal_iff.1 hT_not_cof
    refine ⟨γ.1, γ.2, fun x hx => ?_⟩
    exact hγ ⟨x, hx.2⟩ hx.1
  classical
  let f : I → I := fun δ => if h : δ ∈ Sμ ∩ C then (hpress δ h).choose else δ
  have hf_reg : ∀ δ ∈ Sμ ∩ C, f δ < δ := fun δ h => by
    have hf' : f δ = (hpress δ h).choose := by simp [f, h.1, h.2]
    rw [hf']
    exact (hpress δ h).choose_spec.1
  -- Fodor's pressing-down lemma!
  obtain ⟨γ₀, hS₁_stat⟩ := exists_isStationary_preimage_singleton hcof_I_ne hS_stat hf_reg
  let S₁ : Set I := (Sμ ∩ C) ∩ f ⁻¹' {γ₀}
  have hS₁_card : #S₁ = κ := card_eq_of_isStationary_toType_ord hκ_reg hS₁_stat
  -- Step 6: Bound the number of possible intersections `P := {R : Set I | R ⊆ Iio γ₀ ∧ #R < θ}`.
  let P : Set (Set I) := {R : Set I | R ⊆ Set.Iio γ₀ ∧ #R < θ}
  have hP_lt : #P < κ := by
    let J := θ.ord.ToType
    let Code := Option (Σ β : J, Set.Iio β → Set.Iio γ₀)
    have hP_inj : ∃ φ : P → Code, Function.Injective φ := by
      have hex : ∀ R : P, ∃ c : Code,
          match c with
          | none => R.1 = ∅
          | some ⟨β, g⟩ => Set.range (fun y : Set.Iio β => (g y).1) = R.1 := by
        intro R
        by_cases hR : R.1 = ∅
        · exact ⟨none, hR⟩
        · have hR_lt : #R.1 < θ := R.2.2
          have hR_ord : (#R.1).ord < θ.ord := Cardinal.ord_lt_ord.2 hR_lt
          let β : J := Ordinal.ToType.mk ⟨(#R.1).ord, hR_ord⟩
          let isoβ : (#R.1).ord.ToType ≃o Set.Iio β :=
            { toFun := fun y =>
                ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1,
                    (Ordinal.ToType.mk.symm y).2.trans hR_ord⟩,
                  by
                    change Ordinal.ToType.mk _ < Ordinal.ToType.mk _
                    rw [OrderIso.lt_iff_lt]
                    exact (Ordinal.ToType.mk.symm y).2⟩
              invFun := fun z =>
                Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm z.1).1, by
                  have hz : Ordinal.ToType.mk.symm z.1 < Ordinal.ToType.mk.symm β :=
                    (Ordinal.ToType.mk.symm).strictMono z.2
                  rw [OrderIso.symm_apply_apply] at hz
                  exact hz⟩
              left_inv := fun y => by simp
              right_inv := fun z => by ext; simp
              map_rel_iff' := fun {y₁ y₂} => by
                simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, OrderIso.le_iff_le]
                exact (Ordinal.ToType.mk.symm).le_iff_le }
          have hmkβ : #(Set.Iio β) = #R.1 := by
            rw [← Cardinal.mk_congr isoβ.toEquiv, Cardinal.mk_ord_toType]
          obtain ⟨eqv⟩ := Cardinal.eq.1 hmkβ
          let g : Set.Iio β → Set.Iio γ₀ := fun y => ⟨(eqv y).1, R.2.1 (eqv y).2⟩
          refine ⟨some ⟨β, g⟩, ?_⟩
          ext x
          constructor
          · rintro ⟨y, rfl⟩
            exact (eqv y).2
          · intro hx
            refine ⟨eqv.symm ⟨x, hx⟩, ?_⟩
            simp [g]
      choose φ hφ using hex
      refine ⟨φ, fun R₁ R₂ h12 => Subtype.ext ?_⟩
      cases h₁ : φ R₁ with
      | none =>
        have h₂ : φ R₂ = none := h12.symm.trans h₁
        have e₁ := hφ R₁; rw [h₁] at e₁
        have e₂ := hφ R₂; rw [h₂] at e₂
        exact e₁.trans e₂.symm
      | some c₁ =>
        have h₂ : φ R₂ = some c₁ := h12.symm.trans h₁
        have e₁ := hφ R₁; rw [h₁] at e₁
        have e₂ := hφ R₂; rw [h₂] at e₂
        exact e₁.symm.trans e₂
    obtain ⟨φ, hφ_inj⟩ := hP_inj
    have hP_le : #P ≤ #Code := Cardinal.mk_le_of_injective hφ_inj
    have hCode_lt : #Code < κ := by
      change #(Option (Σ β : J, Set.Iio β → Set.Iio γ₀)) < κ
      rw [Cardinal.mk_option, Cardinal.mk_sigma]
      have hsum_lt : Cardinal.sum (fun β : J => #(Set.Iio β → Set.Iio γ₀)) < κ := by
        apply Cardinal.sum_lt_of_isRegular hκ_reg
        · rw [Cardinal.mk_ord_toType]
          exact hθ
        · intro β
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
          exact hpow #(Set.Iio γ₀) (mk_Iio_toType_lt γ₀)
            #(Set.Iio β) (mk_Iio_toType_lt β)
      exact Cardinal.add_lt_of_lt hκ_reg.aleph0_le hsum_lt (Cardinal.one_lt_aleph0.trans hκ_unc)
    exact hP_le.trans_lt hCode_lt
  -- Step 7: Pigeonhole on `δ ↦ B δ ∩ Iio δ : S₁ → P` yields a uniform root `R`.
  have hmemP : ∀ δ : S₁, B δ.1 ∩ Set.Iio δ.1 ∈ P := by
    intro δ
    refine ⟨?_, (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt (hB_card δ.1)⟩
    have hδ_in : δ.1 ∈ Sμ ∩ C := δ.2.1
    have hfδ : f δ.1 = γ₀ := δ.2.2
    have hsub := (hpress δ.1 hδ_in).choose_spec.2
    have hchoose : (hpress δ.1 hδ_in).choose = γ₀ := by
      have hf' : f δ.1 = (hpress δ.1 hδ_in).choose := by simp [f, hδ_in.1, hδ_in.2]
      exact hf'.symm.trans hfδ
    rwa [hchoose] at hsub
  obtain ⟨R, S₂, hS₂_sub, hS₂_card, hS₂_eq⟩ :=
    Cardinal.infinite_pigeonhole_set
      (fun δ : S₁ => (⟨B δ.1 ∩ Set.Iio δ.1, hmemP δ⟩ : P))
      κ hS₁_card.ge hκ_reg.aleph0_le (by rwa [hκ_reg.cof_ord])
  -- Step 8: Pull back `S₂` to `𝒢 := A '' S₂` and `root := {x ∈ U | embU ⟨x, _⟩ ∈ R}`.
  have hB_ds : ∀ δ₁ ∈ S₂, ∀ δ₂ ∈ S₂, δ₁ ≠ δ₂ → B δ₁ ∩ B δ₂ = R.1 := by
    have haux : ∀ δ₁ ∈ S₂, ∀ δ₂ ∈ S₂, δ₁ < δ₂ → B δ₁ ∩ B δ₂ = R.1 := by
      intro δ₁ h₁ δ₂ h₂ hlt
      have hδ₂C : δ₂ ∈ C := (hS₂_sub h₂).1.2
      have hB₁_sub : B δ₁ ⊆ Set.Iio δ₂ := hδ₂C δ₁ hlt
      have hR₁ : B δ₁ ∩ Set.Iio δ₁ = R.1 := congrArg Subtype.val (hS₂_eq h₁)
      have hR₂ : B δ₂ ∩ Set.Iio δ₂ = R.1 := congrArg Subtype.val (hS₂_eq h₂)
      have hR_sub_B₁ : R.1 ⊆ B δ₁ := hR₁ ▸ Set.inter_subset_left
      calc B δ₁ ∩ B δ₂
          = (B δ₁ ∩ Set.Iio δ₂) ∩ B δ₂ := by rw [Set.inter_eq_left.2 hB₁_sub]
        _ = B δ₁ ∩ (B δ₂ ∩ Set.Iio δ₂) := by rw [Set.inter_right_comm, Set.inter_assoc]
        _ = B δ₁ ∩ R.1 := by rw [hR₂]
        _ = R.1 := Set.inter_eq_right.2 hR_sub_B₁
    intro δ₁ h₁ δ₂ h₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux δ₁ h₁ δ₂ h₂ hlt
    · rw [Set.inter_comm]
      exact haux δ₂ h₂ δ₁ h₁ hgt
  let 𝒢 : Set (Set α) := A '' S₂
  let root : Set α := {x : α | ∃ hx : x ∈ U, embU ⟨x, hx⟩ ∈ R.1}
  refine ⟨𝒢, root, ?_, ?_, ?_⟩
  · rintro _ ⟨δ, _, rfl⟩
    exact hA_mem δ
  · rwa [Cardinal.mk_image_eq hA_inj]
  · rintro _ ⟨δ₁, h₁, rfl⟩ _ ⟨δ₂, h₂, rfl⟩ hne
    have hne' : δ₁ ≠ δ₂ := fun heq => hne (congrArg A heq)
    have hB_eq := hB_ds δ₁ h₁ δ₂ h₂ hne'
    ext x
    constructor
    · rintro ⟨hx₁, hx₂⟩
      have hxU : x ∈ U := mem_iUnion.2 ⟨δ₁, hx₁⟩
      refine ⟨hxU, ?_⟩
      rw [← hB_eq]
      exact ⟨⟨⟨x, hxU⟩, hx₁, rfl⟩, ⟨⟨x, hxU⟩, hx₂, rfl⟩⟩
    · rintro ⟨hxU, hxR⟩
      rw [← hB_eq] at hxR
      obtain ⟨⟨y₁, hy₁, heq₁⟩, ⟨y₂, hy₂, heq₂⟩⟩ := hxR
      have h1 : y₁ = ⟨x, hxU⟩ := embU.injective heq₁
      have h2 : y₂ = ⟨x, hxU⟩ := embU.injective heq₂
      subst h1; subst h2
      exact ⟨hy₁, hy₂⟩

/-- **Explicit Power-Cardinal Specialization of Shanin's Δ-System Lemma**: for any infinite
cardinal `lam`, every family `ℱ` of sets of cardinality at most `lam` with
`Order.succ (2 ^ lam) ≤ #ℱ` contains a Δ-system subfamily of cardinality at least
`Order.succ (2 ^ lam)`. -/
theorem delta_system_lemma_pow {α : Type u} {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    {ℱ : Set (Set α)} (hℱ : Order.succ ((2 : Cardinal.{u}) ^ lam) ≤ #ℱ)
    (hcard : ∀ A ∈ ℱ, #A ≤ lam) :
    ∃ (𝒢 : Set (Set α)) (root : Set α),
      𝒢 ⊆ ℱ ∧ Order.succ ((2 : Cardinal.{u}) ^ lam) ≤ #𝒢 ∧ IsDeltaSystem 𝒢 root := by
  have h2lam_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ lam := hlam.trans (Cardinal.cantor lam).le
  have hκ_unc : ℵ₀ < Order.succ ((2 : Cardinal.{u}) ^ lam) := h2lam_inf.trans_lt (Order.lt_succ _)
  have hκ_reg : (Order.succ ((2 : Cardinal.{u}) ^ lam)).IsRegular :=
    Cardinal.isRegular_succ h2lam_inf
  have hθ_lt : Order.succ lam < Order.succ ((2 : Cardinal.{u}) ^ lam) :=
    (Order.succ_le_of_lt (Cardinal.cantor lam)).trans_lt (Order.lt_succ _)
  have hpow : ∀ a < Order.succ ((2 : Cardinal.{u}) ^ lam), ∀ b < Order.succ lam,
      a ^ b < Order.succ ((2 : Cardinal.{u}) ^ lam) := by
    intro a ha b hb
    rw [Order.lt_succ_iff] at ha hb ⊢
    calc a ^ b
        ≤ ((2 : Cardinal.{u}) ^ lam) ^ b := Cardinal.power_le_power_right ha
      _ ≤ ((2 : Cardinal.{u}) ^ lam) ^ lam := Cardinal.power_le_power_left
          (Cardinal.aleph0_pos.trans_le h2lam_inf).ne' hb
      _ = (2 : Cardinal.{u}) ^ (lam * lam) := (Cardinal.power_mul).symm
      _ = (2 : Cardinal.{u}) ^ lam := by rw [Cardinal.mul_eq_self hlam]
  exact delta_system_lemma_cardinal hκ_unc hκ_reg hθ_lt hpow hℱ
    (fun A hA => Order.lt_succ_iff.2 (hcard A hA))

end TruthMines.Core.SetTheory.PartitionCalculus
