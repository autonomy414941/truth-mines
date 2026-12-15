/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.TwoGoodTypes

/-!
# Three-Type Coalition Splitting and Four-Agent Scarce-Favorite Reduction

This module builds directly on `TruthMines.AdditiveEFX.TwoGoodTypes` to establish two load-bearing
components for four-agent, three-good-type complete strong `EFX₀` existence across arbitrary
multiplicity vectors `(m₀, m₁, m₂) ∈ ℕ³` (Atashbar, `hexagon:2612.00537v1`; Davidiuk et al.,
*AAAI 2026*, `arXiv:2601.03438`, Open Question 1):

1. **Disjoint 1-Type / 2-Type Coalition Splitting (`exists_typeCount_efx0_coalition_split`)**:
   Partitions `ι = S ⊔ T` into a nonempty dear-good coalition `S` dividing all `m 0` copies of
   type `0` equitably and a nonempty complementary coalition `T = Finset.univ \ S` dividing
   `(m 1, m 2)` via `exists_typeCount_efx0_two_types`. In particular, when `m 0 = 1` and `S = {s}`,
   the `T → S` deletion condition holds unconditionally because removing the sole item of `(1, 0, 0)`
   leaves the zero bundle.
2. **Master Four-Agent Three-Type Scarce-Favorite Reduction
   (`four_agents_three_types_reduces_to_scarce_fav`,
   `complete_efx0_four_agents_three_types_of_scarce_fav`)**:
   Combines `exists_complete_efx0_typed_iff`, `typedPerturb`,
   `exists_typeCount_efx0_three_types_of_common_worst`, `exists_typeCount_efx0_of_exhausted_fav`,
   and `exists_typeCount_efx0_two_types` to reduce arbitrary nonnegative four-agent, three-type
   profiles and arbitrary inventories `m : Fin 3 → ℕ` to strictly positive, strict-type-order
   profiles with no universally worst type on positive inventories satisfying
   `1 ≤ m 0 < |{i : Fin 4 | w i 1 < w i 0 ∧ w i 2 < w i 0}|` (so `m 0 ∈ {1, 2, 3}`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section ThreeTypesReduction

theorem typeVal_fin3 (u : Fin 3 → ℤ) (c : Fin 3 → ℕ) :
    typeVal u c = (c 0 : ℤ) * u 0 + (c 1 : ℤ) * u 1 + (c 2 : ℤ) * u 2 := by
  unfold typeVal
  rw [Fin.sum_univ_three]

/-- Permuting the `t` good types by `e : Fin t ≃ Fin t` preserves `IsTypeCountAlloc` and
`IsTypeCountEFX0`. -/
theorem exists_typeCount_efx0_perm_types {ι : Type*} [Fintype ι] {t : ℕ}
    {w : ι → Fin t → ℤ} {m : Fin t → ℕ} (e : Fin t ≃ Fin t)
    (h : ∃ y : ι → Fin t → ℕ,
      IsTypeCountAlloc (fun k => m (e k)) y ∧ IsTypeCountEFX0 (fun i k => w i (e k)) y) :
    ∃ x : ι → Fin t → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  rcases h with ⟨y, hyalloc, hyefx⟩
  let x : ι → Fin t → ℕ := fun i k => y i (e.symm k)
  have hval : ∀ (i l : ι), typeVal (w i) (x l) = typeVal (fun k => w i (e k)) (y l) := by
    intro i l
    unfold typeVal
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [x]
  refine ⟨x, ?_, ?_⟩
  · intro k
    have hk := hyalloc (e.symm k)
    simpa [x] using hk
  · intro i j k hxk
    have hk := hyefx i j (e.symm k) hxk
    rw [hval i j, hval i i]
    simpa using hk

/-- Whenever at least one of three good types has zero inventory (`m c = 0`), a complete three-type
`IsTypeCountEFX0` allocation exists for every finite nonempty agent set `ι` and nonnegative `w`. -/
theorem exists_typeCount_efx0_three_types_of_zero_stock
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {m : Fin 3 → ℕ} (c : Fin 3) (hmc : m c = 0) :
    ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 c
  apply exists_typeCount_efx0_perm_types e
  have hm0 : m (e 0) = 0 := by
    dsimp [e]
    rw [Equiv.swap_apply_left]
    exact hmc
  let w2 : ι → Fin 2 → ℤ := fun i k => w i (e ⟨k.val + 1, by omega⟩)
  have hw2 : IsNonnegTypeProfile w2 := fun i k => hw i _
  let m2 : Fin 2 → ℕ := fun k => m (e ⟨k.val + 1, by omega⟩)
  rcases exists_typeCount_efx0_two_types hw2 m2 with ⟨y2, hy2_alloc, hy2_efx⟩
  let y : ι → Fin 3 → ℕ := fun i k =>
    if h0 : k.val = 0 then 0 else y2 i ⟨k.val - 1, by omega⟩
  have hy_val : ∀ (i l : ι), typeVal (fun k => w i (e k)) (y l) = typeVal (w2 i) (y2 l) := by
    intro i l
    rw [typeVal_fin3]
    unfold typeVal
    rw [Fin.sum_univ_two]
    dsimp [y, w2]
    ring
  refine ⟨y, ?_, ?_⟩
  · intro k
    fin_cases k
    · simp [y, hm0]
    · simpa [y, m2] using hy2_alloc 0
    · simpa [y, m2] using hy2_alloc 1
  · intro i j k hxk
    rw [hy_val i j, hy_val i i]
    fin_cases k
    · dsimp [y] at hxk
      omega
    · have h1 : 1 ≤ y2 j 0 := by simpa [y] using hxk
      simpa [w2] using hy2_efx i j 0 h1
    · have h2 : 1 ≤ y2 j 1 := by simpa [y] using hxk
      simpa [w2] using hy2_efx i j 1 h2

/-- **Disjoint 1-Type / 2-Type Coalition Splitting Lemma**:
Given a proper nonempty coalition `S : Finset ι` (so `T := Finset.univ \ S` is nonempty), let `yT`
be any two-type `IsTypeCountEFX0` allocation of `(m 1, m 2)` across `T`. If no agent in `T` envies
`⌈m 0 / |S|⌉ - 1` pure copies of type `0` and no agent in `S` `EFX₀`-envies any bundle in `yT`
against `⌊m 0 / |S|⌋` copies of type `0`, then combining equitable pure type-`0` bundles on `S`
with `yT` on `T` yields a complete three-type `IsTypeCountEFX0` allocation. -/
theorem exists_typeCount_efx0_coalition_split
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {m : Fin 3 → ℕ} {S : Finset ι} (hS : S.Nonempty)
    {yT : {j : ι // j ∉ S} → Fin 2 → ℕ}
    (hyT_alloc : IsTypeCountAlloc (fun r : Fin 2 => m ⟨r.val + 1, by omega⟩) yT)
    (hyT_efx : IsTypeCountEFX0 (fun (j : {j : ι // j ∉ S}) (r : Fin 2) =>
      w j.1 ⟨r.val + 1, by omega⟩) yT)
    (hT_no_envy : ∀ (j : {j : ι // j ∉ S}),
      (((m 0 + S.card - 1) / S.card - 1 : ℕ) : ℤ) * w j.1 0 ≤
        typeVal (fun r : Fin 2 => w j.1 ⟨r.val + 1, by omega⟩) (yT j))
    (hS_no_envy : ∀ s ∈ S, ∀ (j : {j : ι // j ∉ S}), ∀ r : Fin 2, 1 ≤ yT j r →
      typeVal (fun r' : Fin 2 => w s ⟨r'.val + 1, by omega⟩) (yT j) -
        w s ⟨r.val + 1, by omega⟩ ≤ ((m 0 / S.card : ℕ) : ℤ) * w s 0) :
    ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  have hd : 0 < S.card := Finset.card_pos.mpr hS
  let q : ℕ := m 0 / S.card
  let rem : ℕ := m 0 % S.card
  have hrem_lt : rem < S.card := Nat.mod_lt (m 0) hd
  rcases Finset.exists_subset_card_eq (le_of_lt hrem_lt) with ⟨Sp, hSp_sub, hSp_card⟩
  let cS : ι → ℕ := fun i => if i ∈ S then q + (if i ∈ Sp then 1 else 0) else 0
  have hcS_sum : ∑ i : ι, cS i = m 0 := by
    have hsub : ∑ i : ι, cS i = ∑ i ∈ S, cS i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)
      simp [cS, hi]
    rw [hsub]
    have hon : ∑ i ∈ S, cS i = ∑ i ∈ S, (q + if i ∈ Sp then 1 else 0) :=
      Finset.sum_congr rfl (fun i hi => by simp [cS, hi])
    rw [hon, Finset.sum_add_distrib, Finset.sum_const]
    have hns : S.card • q = S.card * q := rfl
    rw [hns]
    have hfilt : (∑ i ∈ S, if i ∈ Sp then (1 : ℕ) else 0) = rem := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hSp_sub, hSp_card]
    rw [hfilt]
    have hdiv := Nat.div_add_mod (m 0) S.card
    dsimp [q, rem]
    omega
  have hcS_bds : ∀ s ∈ S, q ≤ cS s ∧ cS s ≤ q + 1 ∧ cS s ≤ (m 0 + S.card - 1) / S.card := by
    intro s hs
    refine ⟨?_, ?_, ?_⟩
    · by_cases hp : s ∈ Sp <;> simp [cS, hs, hp]
    · by_cases hp : s ∈ Sp <;> simp [cS, hs, hp]
    · by_cases hr0 : rem = 0
      · have hSp_emp : Sp = ∅ := Finset.card_eq_zero.mp (hSp_card.trans hr0)
        have hnp : s ∉ Sp := by simp [hSp_emp]
        have hcs : cS s = q := by simp [cS, hs, hnp]
        rw [hcs]
        have hm0_eq : m 0 = S.card * q := by
          have hdiv := Nat.div_add_mod (m 0) S.card
          dsimp [q, rem] at hr0 ⊢
          omega
        have h1 : m 0 + S.card - 1 = (S.card - 1) + q * S.card := by
          rw [mul_comm S.card q] at hm0_eq
          omega
        rw [h1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
      · have hk_ge : S.card * q + 1 ≤ m 0 := by
          have hdiv := Nat.div_add_mod (m 0) S.card
          dsimp [q, rem] at hr0 ⊢
          omega
        have hnum : (q + 1) * S.card ≤ m 0 + S.card - 1 := by
          have : (q + 1) * S.card = S.card * q + S.card := by ring
          omega
        have hceil : q + 1 ≤ (m 0 + S.card - 1) / S.card := by
          calc q + 1 = ((q + 1) * S.card) / S.card := (Nat.mul_div_cancel (q + 1) hd).symm
            _ ≤ (m 0 + S.card - 1) / S.card := Nat.div_le_div_right hnum
        by_cases hp : s ∈ Sp <;> simp [cS, hs, hp] <;> omega
  let x : ι → Fin 3 → ℕ := fun i k =>
    if h0 : k.val = 0 then cS i
    else if hiS : i ∈ S then 0
    else yT ⟨i, hiS⟩ ⟨k.val - 1, by omega⟩
  have hx_val_S : ∀ (i : ι) {s : ι}, s ∈ S → typeVal (w i) (x s) = (cS s : ℤ) * w i 0 := by
    intro i s hs
    rw [typeVal_fin3]
    simp [x, hs]
  have hx_val_T : ∀ (i : ι) {j : ι} (hj : j ∉ S),
      typeVal (w i) (x j) =
        typeVal (fun r : Fin 2 => w i ⟨r.val + 1, by omega⟩) (yT ⟨j, hj⟩) := by
    intro i j hj
    rw [typeVal_fin3]
    unfold typeVal
    rw [Fin.sum_univ_two]
    have hcj0 : cS j = 0 := by simp [cS, hj]
    simp [x, hj, hcj0]
  refine ⟨x, ?_, ?_⟩
  · intro k
    fin_cases k
    · simpa [x] using hcS_sum
    · have hsum1 := hyT_alloc 0
      dsimp [x]
      have hsub : (∑ i : {i // i ∉ S}, yT i 0) =
          ∑ i : ι, if hiS : i ∈ S then 0 else yT ⟨i, hiS⟩ 0 := by
        let T := Finset.univ.filter (fun i : ι => i ∉ S)
        have h1 : (∑ i : ι, if hiS : i ∈ S then 0 else yT ⟨i, hiS⟩ 0) =
            ∑ i ∈ T, (if hiS : i ∈ S then 0 else yT ⟨i, hiS⟩ 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          have hiS : i ∈ S := by simpa [T] using hi
          simp [hiS]
        rw [h1, ← Finset.sum_attach T]
        have hattach : (∑ z ∈ T.attach, (if hiS : (z : ι) ∈ S then 0 else yT ⟨z, hiS⟩ 0)) =
            ∑ z : {i // i ∈ T}, (if hiS : (z : ι) ∈ S then 0 else yT ⟨z, hiS⟩ 0) := rfl
        rw [hattach]
        let eT : {i // i ∉ S} ≃ {i // i ∈ T} :=
          { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
            invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_filter.mp hi).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Equiv.sum_comp eT]
        refine Finset.sum_congr rfl (fun ⟨i, hi⟩ _ => ?_)
        simp [eT, hi]
      simpa [← hsub] using hsum1
    · have hsum2 := hyT_alloc 1
      dsimp [x]
      have hsub : (∑ i : {i // i ∉ S}, yT i 1) =
          ∑ i : ι, if hiS : i ∈ S then 0 else yT ⟨i, hiS⟩ 1 := by
        let T := Finset.univ.filter (fun i : ι => i ∉ S)
        have h1 : (∑ i : ι, if hiS : i ∈ S then 0 else yT ⟨i, hiS⟩ 1) =
            ∑ i ∈ T, (if hiS : i ∈ S then 0 else yT ⟨i, hiS⟩ 1) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          have hiS : i ∈ S := by simpa [T] using hi
          simp [hiS]
        rw [h1, ← Finset.sum_attach T]
        have hattach : (∑ z ∈ T.attach, (if hiS : (z : ι) ∈ S then 0 else yT ⟨z, hiS⟩ 1)) =
            ∑ z : {i // i ∈ T}, (if hiS : (z : ι) ∈ S then 0 else yT ⟨z, hiS⟩ 1) := rfl
        rw [hattach]
        let eT : {i // i ∉ S} ≃ {i // i ∈ T} :=
          { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
            invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_filter.mp hi).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Equiv.sum_comp eT]
        refine Finset.sum_congr rfl (fun ⟨i, hi⟩ _ => ?_)
        simp [eT, hi]
      simpa [← hsub] using hsum2
  · intro i j k hxk
    by_cases hjS : j ∈ S
    · rw [hx_val_S i hjS]
      fin_cases k
      · have hcj_pos : 1 ≤ cS j := by simpa [x] using hxk
        have hcj_b := hcS_bds j hjS
        by_cases hiS : i ∈ S
        · rw [hx_val_S i hiS]
          have hci_b := (hcS_bds i hiS).1
          have hcnt : ((cS j : ℤ) - 1) ≤ (cS i : ℤ) := by omega
          have hm := mul_le_mul_of_nonneg_right hcnt (hw i 0)
          rw [sub_mul, one_mul] at hm
          exact hm
        · rw [hx_val_T i hiS]
          have hcnt : ((cS j : ℤ) - 1) ≤ (((m 0 + S.card - 1) / S.card - 1 : ℕ) : ℤ) := by
            have h3 := hcj_b.2.2
            omega
          have hm := mul_le_mul_of_nonneg_right hcnt (hw i 0)
          rw [sub_mul, one_mul] at hm
          exact le_trans hm (hT_no_envy ⟨i, hiS⟩)
      · dsimp [x] at hxk; simp [hjS] at hxk
      · dsimp [x] at hxk; simp [hjS] at hxk
    · rw [hx_val_T i hjS]
      have hcj0 : cS j = 0 := by simp [cS, hjS]
      fin_cases k
      · dsimp [x] at hxk; simp [hcj0] at hxk
      · have hy1 : 1 ≤ yT ⟨j, hjS⟩ 0 := by simpa [x, hjS] using hxk
        by_cases hiS : i ∈ S
        · rw [hx_val_S i hiS]
          have h1 := hS_no_envy i hiS ⟨j, hjS⟩ 0 hy1
          have hci_ge : (q : ℤ) ≤ (cS i : ℤ) := by exact_mod_cast (hcS_bds i hiS).1
          have hm := mul_le_mul_of_nonneg_right hci_ge (hw i 0)
          exact le_trans h1 hm
        · rw [hx_val_T i hiS]
          exact hyT_efx ⟨i, hiS⟩ ⟨j, hjS⟩ 0 hy1
      · have hy2 : 1 ≤ yT ⟨j, hjS⟩ 1 := by simpa [x, hjS] using hxk
        by_cases hiS : i ∈ S
        · rw [hx_val_S i hiS]
          have h1 := hS_no_envy i hiS ⟨j, hjS⟩ 1 hy2
          have hci_ge : (q : ℤ) ≤ (cS i : ℤ) := by exact_mod_cast (hcS_bds i hiS).1
          have hm := mul_le_mul_of_nonneg_right hci_ge (hw i 0)
          exact le_trans h1 hm
        · rw [hx_val_T i hiS]
          exact hyT_efx ⟨i, hiS⟩ ⟨j, hjS⟩ 1 hy2

/-- Strict `#1` favorite selector `favType3 u : Fin 3` for a three-type valuation vector `u`. -/
def favType3 (u : Fin 3 → ℤ) : Fin 3 :=
  if u 1 ≤ u 0 ∧ u 2 ≤ u 0 then 0
  else if u 0 ≤ u 1 ∧ u 2 ≤ u 1 then 1
  else 2

theorem le_favType3 (u : Fin 3 → ℤ) (k : Fin 3) :
    u k ≤ u (favType3 u) := by
  unfold favType3
  by_cases h0 : u 1 ≤ u 0 ∧ u 2 ≤ u 0
  · simp only [h0, and_self, ↓reduceIte]
    fin_cases k <;> [exact le_refl _; exact h0.1; exact h0.2]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : u 0 ≤ u 1 ∧ u 2 ≤ u 1
    · simp only [h1, and_self, ↓reduceIte]
      fin_cases k <;> [exact h1.1; exact le_refl _; exact h1.2]
    · simp only [h1, ↓reduceIte]
      fin_cases k
      · change u 0 ≤ u 2
        by_contra hgt; push Not at hgt
        by_cases h12 : u 1 ≤ u 2
        · exact h0 ⟨le_of_lt (lt_of_le_of_lt h12 hgt), le_of_lt hgt⟩
        · push Not at h12
          by_cases h01 : u 0 ≤ u 1
          · exact h1 ⟨h01, le_of_lt h12⟩
          · push Not at h01
            exact h0 ⟨le_of_lt h01, le_of_lt hgt⟩
      · change u 1 ≤ u 2
        by_contra hgt; push Not at hgt
        by_cases h01 : u 0 ≤ u 1
        · exact h1 ⟨h01, le_of_lt hgt⟩
        · push Not at h01
          exact h0 ⟨le_of_lt h01, le_of_lt (lt_trans hgt h01)⟩
      · exact le_refl _

/-- **Master Four-Agent Three-Type Scarce-Favorite Reduction Theorem**:
Unconditional complete `EFX₀` existence for four agents and three types of goods across all
nonnegative integer valuations `w : Fin 4 → Fin 3 → ℤ` and all multiplicity vectors `m : Fin 3 → ℕ`
reduces completely to strictly positive, strict-type-order profiles with no universally worst type
on positive inventories satisfying `1 ≤ m 0 < |{i : Fin 4 | w i 1 < w i 0 ∧ w i 2 < w i 0}|`
(hence `m 0 ∈ {1, 2, 3}`). -/
theorem four_agents_three_types_reduces_to_scarce_fav
    (hscarce : ∀ (w : Fin 4 → Fin 3 → ℤ) (m : Fin 3 → ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3, ¬ (∀ i : Fin 4, ∀ k : Fin 3, w i c ≤ w i k)) →
      (∀ k : Fin 3, 1 ≤ m k) →
      m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x)
    {w : Fin 4 → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w) (m : Fin 3 → ℕ) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let wp : Fin 4 → Fin 3 → ℤ := typedPerturb w (∑ k : Fin 3, m k)
  have hpos : IsPosTypeProfile wp := isPosTypeProfile_typedPerturb hw _
  have hstrict : IsStrictTypeOrder wp := isStrictTypeOrder_typedPerturb w _
  have hwp_nn : IsNonnegTypeProfile wp := fun i k => le_of_lt (hpos i k)
  suffices h : ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 wp x by
    rcases h with ⟨x, hxalloc, hxefx⟩
    exact ⟨x, hxalloc, isTypeCountEFX0_of_typedPerturb w hxalloc hxefx⟩
  by_cases hcw : ∃ c : Fin 3, ∀ i : Fin 4, ∀ k : Fin 3, wp i c ≤ wp i k
  · rcases hcw with ⟨c, hc⟩
    exact exists_typeCount_efx0_three_types_of_common_worst hwp_nn c hc m
  · push Not at hcw
    let f : Fin 4 → Fin 3 := fun i => favType3 (wp i)
    have hfav : ∀ i : Fin 4, ∀ k : Fin 3, wp i k ≤ wp i (f i) :=
      fun i k => le_favType3 (wp i) k
    refine exists_typeCount_efx0_of_exhausted_fav hwp_nn f hfav ?_ m
    intro m₀ ⟨a, ha⟩
    by_cases hzero : ∃ c : Fin 3, m₀ c = 0
    · rcases hzero with ⟨c, hc0⟩
      exact exists_typeCount_efx0_three_types_of_zero_stock hwp_nn c hc0
    · push Not at hzero
      have hpos_m₀ : ∀ k : Fin 3, 1 ≤ m₀ k := fun k => Nat.pos_of_ne_zero (hzero k)
      let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 a
      apply exists_typeCount_efx0_perm_types e
      let w' : Fin 4 → Fin 3 → ℤ := fun i k => wp i (e k)
      let m' : Fin 3 → ℕ := fun k => m₀ (e k)
      have hpos' : IsPosTypeProfile w' := fun i k => hpos i (e k)
      have hstrict' : IsStrictTypeOrder w' := fun i k₁ k₂ hne =>
        hstrict i (fun hEq => hne (e.injective hEq))
      have hno_cw' : ∀ c : Fin 3, ¬ (∀ i : Fin 4, ∀ k : Fin 3, w' i c ≤ w' i k) := by
        intro c hall
        rcases hcw (e c) with ⟨i, k, hlt⟩
        exact not_le_of_gt hlt (by simpa [w'] using hall i (e.symm k))
      have hpos_m' : ∀ k : Fin 3, 1 ≤ m' k := fun k => hpos_m₀ (e k)
      have hcard_le : (Finset.univ.filter (fun i : Fin 4 => f i = a)).card ≤
          (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
        refine Finset.card_le_card ?_
        intro i hi
        have hfa : f i = a := (Finset.mem_filter.mp hi).2
        have he0 : e 0 = a := Equiv.swap_apply_left 0 a
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · have hle : wp i (e 1) ≤ wp i (e 0) := by
            rw [he0, ← hfa]
            exact hfav i (e 1)
          have hne : wp i (e 1) ≠ wp i (e 0) :=
            hstrict' i (by decide : (1 : Fin 3) ≠ 0)
          exact lt_of_le_of_ne hle hne
        · have hle : wp i (e 2) ≤ wp i (e 0) := by
            rw [he0, ← hfa]
            exact hfav i (e 2)
          have hne : wp i (e 2) ≠ wp i (e 0) :=
            hstrict' i (by decide : (2 : Fin 3) ≠ 0)
          exact lt_of_le_of_ne hle hne
      have hm'_lt : m' 0 <
          (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
        have hm'0 : m' 0 = m₀ a := by
          dsimp [m', e]
          rw [Equiv.swap_apply_left]
        omega
      exact hscarce w' m' hpos' hstrict' hno_cw' hpos_m' hm'_lt

/-- Bundle-allocation corollary of `four_agents_three_types_reduces_to_scarce_fav`. -/
theorem complete_efx0_four_agents_three_types_of_scarce_fav
    (hscarce : ∀ (w : Fin 4 → Fin 3 → ℤ) (m : Fin 3 → ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3, ¬ (∀ i : Fin 4, ∀ k : Fin 3, w i c ≤ w i k)) →
      (∀ k : Fin 3, 1 ≤ m k) →
      m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x)
    {G : Type*} [Fintype G] [DecidableEq G]
    (τ : G → Fin 3) {w : Fin 4 → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w) :
    ∃ X : Fin 4 → Finset G, IsCompleteAllocation X ∧ IsEFX0 (fun i g => w i (τ g)) X :=
  (exists_complete_efx0_typed_iff τ w).mpr
    (four_agents_three_types_reduces_to_scarce_fav hscarce hw (typeInventory τ))

end ThreeTypesReduction

end TruthMines.AdditiveEFX
