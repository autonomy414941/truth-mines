/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.DisjointWalrasian
public import TruthMines.AdditiveEFX.SubFavoriteLifting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# General-`n` Single-Copy Scarce-Favorite (`m 0 = 1`) Disjoint Walrasian & High-Surplus `EFX₀`

Whenever type `0` has a single copy (`m 0 = 1 < |N₀|`, so at least two agents rank `0` strictly
first) and one of the remaining two types is below its sub-favorite demand (`m 1 < |A|` where
`A = {i : ι | w i 2 < w i 1}`, or symmetrically `m 2 < |B|`), the Shapley–Shubik maximum-weight
disjoint unit-demand assignment `(S₀, S₁)` of `(1, m 1)` satisfies `D ≤ p₀` and `D ≤ p₁`
unconditionally for **every** finite agent set `ι` (without any `max_worst` restriction), proved
via a 2-swap and 3-way augmenting-reassignment welfare contradiction.

Consequently:
1. `exists_one_zero_disjoint_walrasian_with_catch`: produces an unconditional complete
   `IsTypeCountEFX0 w` allocation `x` of `(1, m 1, m 2)` for arbitrary `m 2 : ℕ`, together with an
   explicit catch-up dichotomy: either every pair `(i, j)` satisfies the sub-favorite lifting bound
   `typeVal (w i) (x j) ≤ typeVal (w i) (x i) + max (w i 1) (w i 2)`, or the unique `e₀`-holder
   `s₀` receives zero copies of type `2` (`x s₀ 2 = 0`) and some agent `iStar ≠ s₀` fails catch-up
   against `e₀` (implying `(m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 < ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0`).
2. `exists_typeCount_efx0_one_zero_scarce_subfav`: unconditional complete `IsTypeCountEFX0 w`
   existence whenever `m 0 = 1 < |N₀|` and `m 1 < |A| ∨ m 2 < |B|`.
3. `exists_typeCount_efx0_one_zero_high_surplus`: lifts the residual `p`-peeled allocation via
   `isTypeCountEFX0_add_subfavRound_mul` whenever all agents satisfy the post-peeling high-surplus
   bound `3 * w i 0 ≤ (m 1 - p * |A|) * w i 1 + (m 2 - p * |B|) * w i 2` on `Fin 4`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section OneZeroScarceSubfav

/-- Auxiliary cardinality witness: if `U : Finset ι` has `U.card ≤ A.card` and contains an element
`u₀ ∈ U` with `u₀ ∉ A`, then there exists `a ∈ A` with `a ∉ U`. -/
private theorem exists_mem_sdiff_of_card_le_of_notMem {ι : Type*} [DecidableEq ι]
    {A U : Finset ι} (hcard : U.card ≤ A.card) {u₀ : ι} (hu₀U : u₀ ∈ U) (hu₀A : u₀ ∉ A) :
    ∃ a ∈ A, a ∉ U := by
  by_contra hnone
  push Not at hnone
  have hsub : A ⊆ U.erase u₀ := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun hEq => hu₀A (hEq ▸ ha), hnone a ha⟩
  have hle : A.card ≤ (U.erase u₀).card := Finset.card_le_card hsub
  have her : (U.erase u₀).card = U.card - 1 := Finset.card_erase_of_mem hu₀U
  have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u₀, hu₀U⟩
  omega

/-- **General-`n` `m 0 = 1, m 1 < |A|` Disjoint Walrasian Theorem with Catch-Up Dichotomy**:
For any finite nonempty agent set `ι`, strict positive valuations `w : ι → Fin 3 → ℤ`, `m 0 = 1`
with `2 ≤ |{i | w i 1 < w i 0 ∧ w i 2 < w i 0}|`, and `m 1 < |{i | w i 2 < w i 1}|`, Shapley–Shubik
disjoint Walrasian water-filling produces a complete `IsTypeCountEFX0 w` allocation `x` of `m`,
and either `x` satisfies the 1-step sub-favorite catch-up bound for all `(i, j)`, or there exists
`iStar : ι` such that
`(m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 < ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0`. -/
theorem exists_one_zero_disjoint_walrasian_with_catch
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : ι => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hm1_lt : m 1 < (Finset.univ.filter (fun i : ι => w i 2 < w i 1)).card) :
    ∃ x : ι → Fin 3 → ℕ,
      IsTypeCountAlloc m x ∧
      IsTypeCountEFX0 w x ∧
      ((∀ i j : ι, typeVal (w i) (x j) ≤ typeVal (w i) (x i) + max (w i 1) (w i 2)) ∨
       (∃ iStar : ι,
          (m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 <
            ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0)) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let N₀ : Finset ι := Finset.univ.filter (fun i : ι => w i 1 < w i 0 ∧ w i 2 < w i 0)
  let A : Finset ι := Finset.univ.filter (fun i : ι => w i 2 < w i 1)
  have hN₀_ge2 : 2 ≤ N₀.card := by dsimp only [N₀] at *; omega
  have hA_le : A.card ≤ Fintype.card ι := Finset.card_le_univ A
  have hcap_A : m 0 + m 1 ≤ A.card := by dsimp only [A] at *; omega
  have hcap : m 0 + m 1 ≤ Fintype.card ι := le_trans hcap_A hA_le
  have hprod_pos : ∀ s : Finset ι, 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  let D : ℤ := ∏ l : ι, w l 2
  have hD_pos : 0 < D := hprod_pos Finset.univ
  let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2
  have hσ_pos : ∀ i : ι, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : ι, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset ι) (fun l => w l 2) (Finset.mem_univ i)
  let α : ι → ℤ := fun i => w i 0 * σ i
  let β : ι → ℤ := fun i => w i 1 * σ i
  have hβ_gt_D : ∀ i ∈ A, D < β i := by
    intro i hi
    have hlt : w i 2 < w i 1 := (Finset.mem_filter.mp hi).2
    have hm := mul_lt_mul_of_pos_right hlt (hσ_pos i)
    rwa [hσD i] at hm
  have hβ_lt_D : ∀ i : ι, i ∉ A → β i < D := by
    intro i hi
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    have hle : w i 1 ≤ w i 2 := by
      by_contra hgt; push Not at hgt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
    have hm := mul_lt_mul_of_pos_right (lt_of_le_of_ne hle hne) (hσ_pos i)
    rwa [hσD i] at hm
  have hα_N₀ : ∀ z ∈ N₀, β z < α z ∧ D < α z := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    refine ⟨mul_lt_mul_of_pos_right h.1 (hσ_pos z), ?_⟩
    have hm := mul_lt_mul_of_pos_right h.2 (hσ_pos z)
    rwa [hσD z] at hm
  rcases exists_shapley_shubik_disjoint_prices α β hcap with
    ⟨S₀, S₁, p₀, p₁, hcard₀, hcard₁, hdisj, hopt, hp₀_le, hp₁_le, hp₀_only, _, hp₀_both,
     hp₁_both, hsurp_nn, hwal⟩
  have hS₀_card1 : S₀.card = 1 := hcard₀.trans hm0
  rcases Finset.card_eq_one.mp hS₀_card1 with ⟨s₀, hS₀_eq⟩
  have hs₀_mem : s₀ ∈ S₀ := by rw [hS₀_eq]; exact Finset.mem_singleton_self s₀
  have hs₀_not_S₁ : s₀ ∉ S₁ := Finset.disjoint_left.mp hdisj hs₀_mem
  have hS₀_ne : S₀.Nonempty := ⟨s₀, hs₀_mem⟩
  have hU_card : (S₀ ∪ S₁).card ≤ A.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard₀, hcard₁]
    exact hcap_A
  -- Fact 1: Every `t ∈ S₁` belongs to `A` (`D < β t`).
  have hS₁_sub_A : ∀ t ∈ S₁, t ∈ A := by
    intro t ht
    by_contra htA
    have htU : t ∈ S₀ ∪ S₁ := Finset.mem_union_right _ ht
    rcases exists_mem_sdiff_of_card_le_of_notMem hU_card htU htA with ⟨a, haA, haU⟩
    have ha0 : a ∉ S₀ := fun h => haU (Finset.mem_union_left _ h)
    have ha1 : a ∉ S₁ := fun h => haU (Finset.mem_union_right _ h)
    let S₁' : Finset ι := insert a (S₁.erase t)
    have ha_er : a ∉ S₁.erase t := fun h => ha1 (Finset.mem_of_mem_erase h)
    have hcard₁' : S₁'.card = m 1 := by
      rw [Finset.card_insert_of_notMem ha_er, Finset.card_erase_of_mem ht]
      have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨t, ht⟩
      omega
    have hdisj' : Disjoint S₀ S₁' := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have hxs : x = s₀ := Finset.mem_singleton.mp (hS₀_eq ▸ hx0)
      subst hxs
      rcases Finset.mem_insert.mp hx1 with hEq | hEr
      · exact ha0 (hEq ▸ hs₀_mem)
      · exact hs₀_not_S₁ (Finset.mem_of_mem_erase hEr)
    have hle := hopt S₀ S₁' hcard₀ hcard₁' hdisj'
    have hsum1 : ∑ x ∈ S₁', β x = β a + ∑ x ∈ S₁.erase t, β x :=
      Finset.sum_insert ha_er
    have hsum2 : ∑ x ∈ S₁, β x = β t + ∑ x ∈ S₁.erase t, β x :=
      (Finset.add_sum_erase S₁ β ht).symm
    rw [hsum1, hsum2] at hle
    linarith [hβ_gt_D a haA, hβ_lt_D t htA]
  -- 2-swap inequality between `s₀` and any `t ∈ S₁`: `α t + β s₀ ≤ α s₀ + β t`.
  have hswap01 : ∀ t ∈ S₁, α t + β s₀ ≤ α s₀ + β t := by
    intro t ht
    let S₀' : Finset ι := {t}
    let S₁' : Finset ι := insert s₀ (S₁.erase t)
    have hs₀_er : s₀ ∉ S₁.erase t := fun h => hs₀_not_S₁ (Finset.mem_of_mem_erase h)
    have hcard₀' : S₀'.card = m 0 := by simp [S₀', hm0]
    have hcard₁' : S₁'.card = m 1 := by
      rw [Finset.card_insert_of_notMem hs₀_er, Finset.card_erase_of_mem ht]
      have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨t, ht⟩
      omega
    have hdisj' : Disjoint S₀' S₁' := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have hxt : x = t := Finset.mem_singleton.mp hx0
      subst hxt
      rcases Finset.mem_insert.mp hx1 with hEq | hEr
      · exact hs₀_not_S₁ (hEq ▸ ht)
      · exact (Finset.mem_erase.mp hEr).1 rfl
    have hle := hopt S₀' S₁' hcard₀' hcard₁' hdisj'
    have h0_sum : ∑ x ∈ S₀, α x = α s₀ := by rw [hS₀_eq]; simp
    have h0'_sum : ∑ x ∈ S₀', α x = α t := by simp [S₀']
    have h1'_sum : ∑ x ∈ S₁', β x = β s₀ + ∑ x ∈ S₁.erase t, β x :=
      Finset.sum_insert hs₀_er
    have h1_sum : ∑ x ∈ S₁, β x = β t + ∑ x ∈ S₁.erase t, β x :=
      (Finset.add_sum_erase S₁ β ht).symm
    rw [h0_sum, h0'_sum, h1'_sum, h1_sum] at hle
    linarith
  -- Fact 2: `S₁.Nonempty → D ≤ p₁`.
  have hp₁_ge : S₁.Nonempty → D ≤ p₁ := by
    intro hS₁_ne
    rcases hp₁_both hS₀_ne hS₁_ne with ⟨t, ht, hEq⟩ | ⟨s, hs, t, ht, hEq⟩
    · exact le_of_lt (hEq ▸ hβ_gt_D t (hS₁_sub_A t ht))
    · have hss₀ : s = s₀ := Finset.mem_singleton.mp (hS₀_eq ▸ hs)
      subst s
      by_cases hs₀A : s₀ ∈ A
      · have hsw := hswap01 t ht
        have hgt := hβ_gt_D s₀ hs₀A
        linarith
      · have hs₀U : s₀ ∈ S₀ ∪ S₁ := Finset.mem_union_left _ hs₀_mem
        rcases exists_mem_sdiff_of_card_le_of_notMem hU_card hs₀U hs₀A with ⟨a, haA, haU⟩
        have ha0 : a ∉ S₀ := fun h => haU (Finset.mem_union_left _ h)
        have ha1 : a ∉ S₁ := fun h => haU (Finset.mem_union_right _ h)
        have hw_at := hwal a t
        have ht0 : t ∉ S₀ := Finset.disjoint_right.mp hdisj ht
        simp only [ha0, ha1, ht0, ht, ↓reduceIte] at hw_at
        linarith [hβ_gt_D a haA]
  -- Fact 3: `S₀.Nonempty → D ≤ p₀`.
  have hp₀_ge : S₀.Nonempty → D ≤ p₀ := by
    intro _
    by_cases hS₁_ne : S₁.Nonempty
    · by_cases hex_out : ∃ z ∈ N₀, z ∉ S₀ ∪ S₁
      · rcases hex_out with ⟨z, hzN₀, hzU⟩
        have hz0 : z ∉ S₀ := fun h => hzU (Finset.mem_union_left _ h)
        have hz1 : z ∉ S₁ := fun h => hzU (Finset.mem_union_right _ h)
        have hw_zs := hwal z s₀
        simp only [hz0, hz1, hs₀_mem, ↓reduceIte] at hw_zs
        linarith [(hα_N₀ z hzN₀).2]
      · push Not at hex_out
        -- First show `s₀ ∈ N₀`:
        have hs₀N₀ : s₀ ∈ N₀ := by
          by_contra hs₀_notN
          have hN₀_sub_S₁ : N₀ ⊆ S₁ := by
            intro z hz
            rcases Finset.mem_union.mp (hex_out z hz) with hz0 | hz1
            · exfalso
              have hzs : z = s₀ := Finset.mem_singleton.mp (hS₀_eq ▸ hz0)
              exact hs₀_notN (hzs ▸ hz)
            · exact hz1
          have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
          rcases hN₀_ne with ⟨z₁, hz₁N₀⟩
          have hz₁S₁ : z₁ ∈ S₁ := hN₀_sub_S₁ hz₁N₀
          have hz₁_gt := hα_N₀ z₁ hz₁N₀
          by_cases h01 : w s₀ 0 < w s₀ 1
          · have hαβ_s₀ : α s₀ < β s₀ := mul_lt_mul_of_pos_right h01 (hσ_pos s₀)
            have hsw := hswap01 z₁ hz₁S₁
            linarith
          · have hne01 : w s₀ 0 ≠ w s₀ 1 := hstrict s₀ (by decide : (0 : Fin 3) ≠ 1)
            have h10 : w s₀ 1 < w s₀ 0 := lt_of_le_of_ne (le_of_not_gt h01) hne01.symm
            have h02_le : w s₀ 0 ≤ w s₀ 2 := by
              by_contra h20; push Not at h20
              exact hs₀_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, h10, h20⟩)
            have hne02 : w s₀ 0 ≠ w s₀ 2 := hstrict s₀ (by decide : (0 : Fin 3) ≠ 2)
            have h02 : w s₀ 0 < w s₀ 2 := lt_of_le_of_ne h02_le hne02
            have h12 : w s₀ 1 < w s₀ 2 := lt_trans h10 h02
            have hs₀_notA : s₀ ∉ A := by
              intro hA
              have := (Finset.mem_filter.mp hA).2
              linarith
            have hα_lt_D : α s₀ < D := by
              have hm := mul_lt_mul_of_pos_right h02 (hσ_pos s₀)
              rwa [hσD s₀] at hm
            have hs₀U : s₀ ∈ S₀ ∪ S₁ := Finset.mem_union_left _ hs₀_mem
            rcases exists_mem_sdiff_of_card_le_of_notMem hU_card hs₀U hs₀_notA with ⟨a, haA, haU⟩
            have ha0 : a ∉ S₀ := fun h => haU (Finset.mem_union_left _ h)
            have ha1 : a ∉ S₁ := fun h => haU (Finset.mem_union_right _ h)
            -- 3-way augmenting reassignment: `S₀' = {z₁}`, `S₁' = insert a (S₁.erase z₁)`
            let S₀' : Finset ι := {z₁}
            let S₁' : Finset ι := insert a (S₁.erase z₁)
            have ha_er : a ∉ S₁.erase z₁ := fun h => ha1 (Finset.mem_of_mem_erase h)
            have hcard₀' : S₀'.card = m 0 := by simp [S₀', hm0]
            have hcard₁' : S₁'.card = m 1 := by
              rw [Finset.card_insert_of_notMem ha_er, Finset.card_erase_of_mem hz₁S₁]
              have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨z₁, hz₁S₁⟩
              omega
            have hdisj' : Disjoint S₀' S₁' := by
              rw [Finset.disjoint_left]
              intro x hx0 hx1
              have hxz : x = z₁ := Finset.mem_singleton.mp hx0
              subst hxz
              rcases Finset.mem_insert.mp hx1 with hEq | hEr
              · exact ha1 (hEq ▸ hz₁S₁)
              · exact (Finset.mem_erase.mp hEr).1 rfl
            have hle := hopt S₀' S₁' hcard₀' hcard₁' hdisj'
            have h0_sum : ∑ x ∈ S₀, α x = α s₀ := by rw [hS₀_eq]; simp
            have h0'_sum : ∑ x ∈ S₀', α x = α z₁ := by simp [S₀']
            have h1'_sum : ∑ x ∈ S₁', β x = β a + ∑ x ∈ S₁.erase z₁, β x :=
              Finset.sum_insert ha_er
            have h1_sum : ∑ x ∈ S₁, β x = β z₁ + ∑ x ∈ S₁.erase z₁, β x :=
              (Finset.add_sum_erase S₁ β hz₁S₁).symm
            rw [h0_sum, h0'_sum, h1'_sum, h1_sum] at hle
            linarith [hβ_gt_D a haA]
        rcases hp₀_both hS₀_ne hS₁_ne with ⟨s, hs, hEq⟩ | ⟨s, hs, t, ht, hEq⟩
        · have hss₀ : s = s₀ := Finset.mem_singleton.mp (hS₀_eq ▸ hs)
          subst hss₀
          exact le_of_lt (hEq ▸ (hα_N₀ s hs₀N₀).2)
        · have hss₀ : s = s₀ := Finset.mem_singleton.mp (hS₀_eq ▸ hs)
          subst hss₀
          have htA := hβ_gt_D t (hS₁_sub_A t ht)
          have hsN := (hα_N₀ s hs₀N₀).1
          linarith
    · -- `S₁ = ∅`
      have hS₁_emp : S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS₁_ne
      rcases hp₀_only hS₀_ne hS₁_ne with ⟨s, hs, hEq⟩
      have hss₀ : s = s₀ := Finset.mem_singleton.mp (hS₀_eq ▸ hs)
      subst hss₀
      have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
      have hex_other : ∃ z ∈ N₀, z ≠ s := by
        by_contra hall
        push Not at hall
        have hsub : N₀ ⊆ {s} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
        have hle1 : N₀.card ≤ ({s} : Finset ι).card := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle1
        omega
      rcases hex_other with ⟨z, hzN₀, hzne⟩
      have hz0 : z ∉ S₀ := by rw [hS₀_eq]; exact Finset.notMem_singleton.mpr hzne
      have hz1 : z ∉ S₁ := by simp [hS₁_emp]
      have hw_zs := hwal z s
      simp only [hz0, hz1, hs₀_mem, ↓reduceIte] at hw_zs
      linarith [(hα_N₀ z hzN₀).2]
  -- Discrete water-filling of `m 2` copies of numéraire `2`:
  let P : ι → ℤ := fun l => if l ∈ S₀ then p₀ else if l ∈ S₁ then p₁ else 0
  rcases exists_discrete_waterfill P hD_pos (m 2) with ⟨c, hc_sum, hc_inv⟩
  let x : ι → Fin 3 → ℕ := fun i k =>
    if k.val = 0 then (if i ∈ S₀ then 1 else 0)
    else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
    else c i
  have hx_alloc : IsTypeCountAlloc m x := by
    intro k
    fin_cases k
    · simpa [x] using (by simp [hcard₀] : (∑ i : ι, if i ∈ S₀ then 1 else 0) = m 0)
    · simpa [x] using (by simp [hcard₁] : (∑ i : ι, if i ∈ S₁ then 1 else 0) = m 1)
    · simpa [x] using hc_sum
  have hx_efx : IsTypeCountEFX0 w x :=
    isTypeCountEFX0_of_unit_demand_walrasian hw_nn hσ_pos hσD hdisj hp₀_ge hp₁_ge hsurp_nn hwal
      hc_inv
  refine ⟨x, hx_alloc, hx_efx, ?_⟩
  by_cases hcatch : ∀ i j : ι, typeVal (w i) (x j) ≤ typeVal (w i) (x i) + max (w i 1) (w i 2)
  · exact Or.inl hcatch
  · push Not at hcatch
    rcases hcatch with ⟨iStar, jStar, hviol⟩
    refine Or.inr ⟨iStar, ?_⟩
    -- First show `jStar = s₀` and `c s₀ = 0`:
    have hjStar_s₀ : jStar = s₀ ∧ c s₀ = 0 := by
      by_cases hcj : 1 ≤ c jStar
      · exfalso
        have hefx := hx_efx iStar jStar 2 (by simpa [x] using hcj)
        linarith [le_max_right (w iStar 1) (w iStar 2)]
      · have hcj0 : c jStar = 0 := by omega
        by_cases hj1 : jStar ∈ S₁
        · exfalso
          have hj0 : jStar ∉ S₀ := Finset.disjoint_right.mp hdisj hj1
          have hefx := hx_efx iStar jStar 1 (by simp [x, hj1])
          linarith [le_max_left (w iStar 1) (w iStar 2)]
        · by_cases hj0 : jStar ∈ S₀
          · have hEq : jStar = s₀ := Finset.mem_singleton.mp (hS₀_eq ▸ hj0)
            exact ⟨hEq, hEq ▸ hcj0⟩
          · exfalso
            have hxj0 : typeVal (w iStar) (x jStar) = 0 := by
              rw [typeVal_fin3]; simp [x, hj0, hj1, hcj0]
            have hnn := typeVal_nonneg (hw_nn iStar) (x iStar)
            linarith [hpos iStar 1, le_max_left (w iStar 1) (w iStar 2)]
    rcases hjStar_s₀ with ⟨hj_eq, hcs₀_0⟩
    subst jStar
    have hiStar_ne : iStar ≠ s₀ := by
      intro hEq; rw [hEq] at hviol
      linarith [hpos s₀ 1, le_max_left (w s₀ 1) (w s₀ 2)]
    have hiStar_not0 : iStar ∉ S₀ := by
      rw [hS₀_eq]; exact Finset.notMem_singleton.mpr hiStar_ne
    have hxs₀_val : typeVal (w iStar) (x s₀) = w iStar 0 := by
      rw [typeVal_fin3]; dsimp only [x]
      simp [hs₀_mem, hs₀_not_S₁, hcs₀_0]
    rw [hxs₀_val] at hviol
    -- Bound every `j ∈ univ.erase s₀`'s contribution `(if j ∈ S₁ then 1 else 0) * w iStar 1 + c j * w iStar 2`:
    have hj_bound : ∀ j ∈ (Finset.univ : Finset ι).erase s₀,
        ((if j ∈ S₁ then (1 : ℤ) else 0) * w iStar 1 + (c j : ℤ) * w iStar 2) < w iStar 0 := by
      intro j hj_er
      have hj_ne : j ≠ s₀ := (Finset.mem_erase.mp hj_er).1
      have hj0 : j ∉ S₀ := by rw [hS₀_eq]; exact Finset.notMem_singleton.mpr hj_ne
      have hxj_val : typeVal (w iStar) (x j) =
          (if j ∈ S₁ then (1 : ℤ) else 0) * w iStar 1 + (c j : ℤ) * w iStar 2 := by
        rw [typeVal_fin3]; dsimp only [x]
        by_cases hj1 : j ∈ S₁ <;> simp [hj0, hj1]
      rw [← hxj_val]
      by_cases hcj : 1 ≤ c j
      · have hefx := hx_efx iStar j 2 (by simpa [x] using hcj)
        linarith [le_max_right (w iStar 1) (w iStar 2)]
      · have hcj0 : c j = 0 := by omega
        by_cases hj1 : j ∈ S₁
        · have hefx := hx_efx iStar j 1 (by simp [x, hj1])
          linarith [le_max_left (w iStar 1) (w iStar 2)]
        · have h0 : typeVal (w iStar) (x j) = 0 := by
            rw [typeVal_fin3]; simp [x, hj0, hj1, hcj0]
          rw [h0]
          exact hpos iStar 0
    have hsum_lt :
        ∑ j ∈ (Finset.univ : Finset ι).erase s₀,
          ((if j ∈ S₁ then (1 : ℤ) else 0) * w iStar 1 + (c j : ℤ) * w iStar 2) <
        ∑ _j ∈ (Finset.univ : Finset ι).erase s₀, w iStar 0 := by
      have her_ne : ((Finset.univ : Finset ι).erase s₀).Nonempty :=
        ⟨iStar, Finset.mem_erase.mpr ⟨hiStar_ne, Finset.mem_univ iStar⟩⟩
      exact Finset.sum_lt_sum_of_nonempty her_ne hj_bound
    have hsum_rhs : (∑ _j ∈ (Finset.univ : Finset ι).erase s₀, w iStar 0) =
        ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ,
        nsmul_eq_mul]
    have hsum_S₁ : (∑ j ∈ (Finset.univ : Finset ι).erase s₀, if j ∈ S₁ then (1 : ℤ) else 0) =
        (m 1 : ℤ) := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset ι)
        (fun j => if j ∈ S₁ then (1 : ℤ) else 0) (Finset.mem_univ s₀)
      simp only [hs₀_not_S₁, ↓reduceIte, zero_add] at hadd
      rw [hadd]
      simp [hcard₁]
    have hsum_c : (∑ j ∈ (Finset.univ : Finset ι).erase s₀, (c j : ℤ)) = (m 2 : ℤ) := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset ι)
        (fun j => (c j : ℤ)) (Finset.mem_univ s₀)
      simp only [hcs₀_0, Nat.cast_zero, zero_add] at hadd
      rw [hadd, ← Nat.cast_sum, hc_sum]
    have hsum_lhs :
        ∑ j ∈ (Finset.univ : Finset ι).erase s₀,
          ((if j ∈ S₁ then (1 : ℤ) else 0) * w iStar 1 + (c j : ℤ) * w iStar 2) =
        (m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum_S₁, hsum_c]
    linarith

/-- **General-`n` Single-Copy Scarce-Favorite (`m 0 = 1`) Complete `EFX₀` Theorem**:
Whenever `m 0 = 1 < |{i : ι | w i 1 < w i 0 ∧ w i 2 < w i 0}|` and either
`m 1 < |{i : ι | w i 2 < w i 1}|` or `m 2 < |{i : ι | w i 1 < w i 2}|`, a complete
`IsTypeCountEFX0 w` allocation of `m` exists unconditionally. -/
theorem exists_typeCount_efx0_one_zero_scarce_subfav
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : ι => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hscarce : m 1 < (Finset.univ.filter (fun i : ι => w i 2 < w i 1)).card ∨
               m 2 < (Finset.univ.filter (fun i : ι => w i 1 < w i 2)).card) :
    ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  rcases hscarce with hm1 | hm2
  · rcases exists_one_zero_disjoint_walrasian_with_catch hpos hstrict hm0 hm0_lt hm1 with
      ⟨x, hx_alloc, hx_efx, _⟩
    exact ⟨x, hx_alloc, hx_efx⟩
  · let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    have hsw_inj : Function.Injective sw := fun a b h => by
      have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    let w' : ι → Fin 3 → ℤ := fun i k => w i (sw k)
    let m' : Fin 3 → ℕ := fun k => m (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hstrict' : IsStrictTypeOrder w' := fun i _ _ hab heq =>
      hstrict i (fun h => hab (hsw_inj h)) heq
    have hm0' : m' 0 = 1 := hm0
    have hN₀_eq : (Finset.univ.filter (fun i : ι => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : ι => w i 1 < w i 0 ∧ w i 2 < w i 0)) := by
      ext i; simp [w', sw, and_comm]
    have hm0_lt' : m' 0 <
        (Finset.univ.filter (fun i : ι => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
      rw [hN₀_eq]; exact hm0_lt
    have hA_eq : (Finset.univ.filter (fun i : ι => w' i 2 < w' i 1)) =
        (Finset.univ.filter (fun i : ι => w i 1 < w i 2)) := by
      ext i; simp [w', sw]
    have hm1_lt' : m' 1 < (Finset.univ.filter (fun i : ι => w' i 2 < w' i 1)).card := by
      rw [hA_eq]; exact hm2
    rcases exists_one_zero_disjoint_walrasian_with_catch hpos' hstrict' hm0' hm0_lt' hm1_lt' with
      ⟨x', hx'_alloc, hx'_efx, _⟩
    let x : ι → Fin 3 → ℕ := fun i k => x' i (sw k)
    have hx_val : ∀ i j : ι, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
      intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', x, sw]; ring
    refine ⟨x, ?_, ?_⟩
    · intro k; have h := hx'_alloc (sw k); fin_cases k <;> simpa [x, m', sw] using h
    · intro i j k hxk
      rw [hx_val i j, hx_val i i]
      have h := hx'_efx i j (sw k) hxk
      simpa [w', hsw_inv k] using h

/-- **General-`n` `m 0 = 1` Sub-Favorite Peeling & High-Surplus Existence Theorem**:
For any finite nonempty agent set `ι`, strict positive valuations `w : ι → Fin 3 → ℤ`, `m 0 = 1 < |N₀|`,
and any peeling depth `p : ℕ` satisfying `p * |A| ≤ m 1`, `p * |B| ≤ m 2`, and
`(m 1 - p * |A| < |A| ∨ m 2 - p * |B| < |B|)`, either a complete `IsTypeCountEFX0 w` allocation of `m`
exists, or `1 ≤ p` and there exists an agent `iStar : ι` with
`((m 1 - p * |A| : ℕ) : ℤ) * w iStar 1 + ((m 2 - p * |B| : ℕ) : ℤ) * w iStar 2 <
  ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0`. -/
theorem exists_typeCount_efx0_one_zero_or_low_surplus
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : ι => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (p : ℕ)
    (hp1 : p * (Finset.univ.filter (fun i : ι => w i 2 < w i 1)).card ≤ m 1)
    (hp2 : p * (Finset.univ.filter (fun i : ι => w i 1 < w i 2)).card ≤ m 2)
    (hrem : m 1 - p * (Finset.univ.filter (fun i : ι => w i 2 < w i 1)).card <
              (Finset.univ.filter (fun i : ι => w i 2 < w i 1)).card ∨
            m 2 - p * (Finset.univ.filter (fun i : ι => w i 1 < w i 2)).card <
              (Finset.univ.filter (fun i : ι => w i 1 < w i 2)).card) :
    (∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x) ∨
    (1 ≤ p ∧ ∃ iStar : ι,
      ((m 1 - p * (Finset.univ.filter (fun i : ι => w i 2 < w i 1)).card : ℕ) : ℤ) * w iStar 1 +
      ((m 2 - p * (Finset.univ.filter (fun i : ι => w i 1 < w i 2)).card : ℕ) : ℤ) * w iStar 2 <
        ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0) := by
  let A : Finset ι := Finset.univ.filter (fun i : ι => w i 2 < w i 1)
  let B : Finset ι := Finset.univ.filter (fun i : ι => w i 1 < w i 2)
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_mul, Nat.sub_zero] at hrem
    exact Or.inl (exists_typeCount_efx0_one_zero_scarce_subfav hpos hstrict hm0 hm0_lt hrem)
  have hp_pos : 1 ≤ p := by omega
  let mR : Fin 3 → ℕ := fun k =>
    if k = 0 then 1 else if k = 1 then m 1 - p * A.card else m 2 - p * B.card
  let f : ι → Fin 3 := fun i => if w i 2 < w i 1 then 1 else 2
  let S12 : Set (Fin 3) := {k : Fin 3 | k = 1 ∨ k = 2}
  have hfS : ∀ j : ι, f j ∈ S12 := by
    intro j; dsimp only [f, S12]; split_ifs <;> simp
  have hfavS : ∀ i : ι, ∀ k ∈ S12, w i k ≤ w i (f i) := by
    intro i k hk
    dsimp only [f]
    rcases hk with rfl | rfl
    · split_ifs with h <;> [exact le_refl _; exact le_of_not_gt h]
    · split_ifs with h <;> [exact le_of_lt h; exact le_refl _]
  have hw_f : ∀ i : ι, w i (f i) = max (w i 1) (w i 2) := by
    intro i; dsimp only [f]
    split_ifs with h
    · exact (max_eq_left (le_of_lt h)).symm
    · exact (max_eq_right (le_of_not_gt h)).symm
  have hf_card1 : (Finset.univ.filter (fun i : ι => f i = 1)).card = A.card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, A]
    by_cases h : w i 2 < w i 1 <;> simp [h]
  have hf_card2 : (Finset.univ.filter (fun i : ι => f i = 2)).card = B.card := by
    congr 1; ext i
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, B]
    by_cases h : w i 2 < w i 1
    · simp [h, not_lt_of_gt h]
    · have hlt : w i 1 < w i 2 := lt_of_le_of_ne (le_of_not_gt h) hne
      simp [h, hlt]
  have hf_card0 : (Finset.univ.filter (fun i : ι => f i = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; dsimp only [f]; split_ifs <;> decide
  have hlift_base : ∀ (y : ι → Fin 3 → ℕ),
      IsTypeCountAlloc mR y →
      IsTypeCountEFX0 w y →
      (∀ i j : ι, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) →
      ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
    intro y hy_alloc hy_efx hy_catch
    refine ⟨fun i k => y i k + if k = f i then p else 0, ?_, ?_⟩
    · have ha := isTypeCountAlloc_add_subfavRound_mul hy_alloc f p
      intro k
      fin_cases k
      · have hk := ha 0
        simpa [mR, hf_card0, hm0] using hk
      · have hk := ha 1
        dsimp only [mR] at hk
        simp only [(by decide : (1 : Fin 3) ≠ 0), ↓reduceIte, hf_card1] at hk
        exact hk.trans (Nat.sub_add_cancel hp1)
      · have hk := ha 2
        dsimp only [mR] at hk
        simp only [(by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte,
          hf_card2] at hk
        exact hk.trans (Nat.sub_add_cancel hp2)
    · refine isTypeCountEFX0_add_subfavRound_mul hfS hfavS hy_efx p (fun _ i j => ?_)
      rw [hw_f i]
      exact hy_catch i j
  rcases hrem with hr1 | hr2
  · rcases exists_one_zero_disjoint_walrasian_with_catch hpos hstrict (m := mR) rfl
      (by simpa [mR, hm0] using hm0_lt) (by simpa [mR, A] using hr1) with
      ⟨y, hy_alloc, hy_efx, hy_dich⟩
    rcases hy_dich with hcatch | ⟨iStar, hlt⟩
    · exact Or.inl (hlift_base y hy_alloc hy_efx hcatch)
    · exact Or.inr ⟨hp_pos, iStar, by simpa [mR, A, B] using hlt⟩
  · let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    have hsw_inj : Function.Injective sw := fun a b h => by
      have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    let w' : ι → Fin 3 → ℤ := fun i k => w i (sw k)
    let mR' : Fin 3 → ℕ := fun k => mR (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hstrict' : IsStrictTypeOrder w' := fun i _ _ hab heq =>
      hstrict i (fun h => hab (hsw_inj h)) heq
    have hN₀_eq : (Finset.univ.filter (fun i : ι => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : ι => w i 1 < w i 0 ∧ w i 2 < w i 0)) := by
      ext i; simp [w', sw, and_comm]
    have hA_eq : (Finset.univ.filter (fun i : ι => w' i 2 < w' i 1)) = B := by
      ext i; simp [w', sw, B]
    rcases exists_one_zero_disjoint_walrasian_with_catch hpos' hstrict' (m := mR') rfl
      (by rw [hN₀_eq]; simpa [mR', sw, mR, hm0] using hm0_lt)
      (by rw [hA_eq]; simpa [mR', sw, mR, B] using hr2) with
      ⟨y', hy'_alloc, hy'_efx, hy'_dich⟩
    rcases hy'_dich with hcatch' | ⟨iStar, hlt'⟩
    · let y : ι → Fin 3 → ℕ := fun i k => y' i (sw k)
      have hy_val : ∀ i j : ι, typeVal (w i) (y j) = typeVal (w' i) (y' j) := by
        intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', y, sw]; ring
      have hy_alloc : IsTypeCountAlloc mR y := by
        intro k; have h := hy'_alloc (sw k); fin_cases k <;> simpa [y, mR', sw] using h
      have hy_efx : IsTypeCountEFX0 w y := by
        intro i j k hyk
        rw [hy_val i j, hy_val i i]
        simpa [w', hsw_inv k] using hy'_efx i j (sw k) hyk
      have hy_catch : ∀ i j : ι, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2) := by
        intro i j
        rw [hy_val i j, hy_val i i]
        have h := hcatch' i j
        dsimp only [w', sw] at h
        rw [max_comm] at h
        exact h
      exact Or.inl (hlift_base y hy_alloc hy_efx hy_catch)
    · refine Or.inr ⟨hp_pos, iStar, ?_⟩
      have hlt2 :
          ((m 2 - p * B.card : ℕ) : ℤ) * w iStar 2 +
            ((m 1 - p * A.card : ℕ) : ℤ) * w iStar 1 <
            ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0 := by
        simpa [mR', mR, sw, w'] using hlt'
      dsimp only [A, B] at hlt2
      linarith

end OneZeroScarceSubfav

end TruthMines.AdditiveEFX
