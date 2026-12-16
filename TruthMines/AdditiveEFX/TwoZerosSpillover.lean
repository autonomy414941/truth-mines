/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.TwoZerosPeeling

/-!
# `m₀ = 2` Ordinal Profile Classification, Lifted Equitable Spillover, and No-Pure-Axis Closure

This module establishes three load-bearing components for closing `m 0 = 2` in four-agent
three-type complete `EFX₀` existence:

1. **Four-Agent `m₀ = 2` Ordinal Profile Classification (`two_zeros_profile_dichotomy`)**:
   Under `IsStrictTypeOrder w`, `max_worst ≤ 2`, and `3 ≤ |N₀|`, both `N₀ ∩ A` and `N₀ ∩ B` have
   cardinality in `{1, 2}`, forcing `(|A|, |B|) ∈ {(2, 2), (3, 1), (1, 3)}`. Moreover, whenever
   `(|A|, |B|) = (3, 1)`, `|N₀ ∩ A| = 2`, `B ⊆ N₀`, and the unique agent `a₃ ∈ A \ N₀` satisfies
   `w a₃ 0 < w a₃ 2 < w a₃ 1`.
2. **Lifted 2-vs-2 Equitable Spillover (`isTypeCountEFX0_lifted_spillover`)**:
   Generalizing `liftedFrozenAlloc` on `Fin 4` by pouring `R₂` spillover copies of type `2`
   equitably (`R₂ - R₂ / 2` and `R₂ / 2`) onto the two type-`0` holders `(s₁, s₂)` (`w s₂ 2 ≤ w s₂ 0`)
   while allocating `(0, M₁, c₂)` via a two-agent `IsTypeCountEFX0` split on `{i : Fin 4 // i ∉ ({s₁, s₂} : Finset (Fin 4))}`,
   lifted by `q` sub-favorite rounds, preserves `EFX₀` unconditionally within `{s₁, s₂}` and within
   the active pair for all `(q, R₂) ∈ ℕ²`.
3. **Unconditional No-Pure-Axis `m₀ = 2` Closure (`exists_typeCount_efx0_two_zeros_no_pure_axis`)**:
   Whenever `m 0 = 2`, `2 ≤ m 1`, `2 ≤ m 2`, `max_worst ≤ 2`, and no single sub-favorite type alone
   catches up to type `0` (`∀ i : Fin 4, (m 1 : ℤ) * w i 1 < w i 0 ∧ (m 2 : ℤ) * w i 2 < w i 0`),
   a complete `IsTypeCountEFX0 w` allocation of `m` exists unconditionally.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TwoZerosSpillover

/-- **Four-Agent `m 0 = 2` Ordinal Profile Classification**:
Under strict type order, `max_worst ≤ 2`, and `3 ≤ |N₀|`, the sub-favorite partition
`A = {i | w i 2 < w i 1}`, `B = {i | w i 1 < w i 2}` satisfies `|A| + |B| = 4`,
`1 ≤ |N₀ ∩ A| ≤ 2`, `1 ≤ |N₀ ∩ B| ≤ 2` (so `(|A|, |B|) ∈ {(2, 2), (3, 1), (1, 3)}`), and in the
`(|A|, |B|) = (3, 1)` case every `i ∈ A \ N₀` satisfies `w i 0 < w i 2 ∧ w i 2 < w i 1` while
`B ⊆ N₀`. -/
theorem two_zeros_profile_dichotomy
    {w : Fin 4 → Fin 3 → ℤ}
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hN₀_ge3 : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
    let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
    let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
    A.card + B.card = 4 ∧
    Disjoint A B ∧
    A ∪ B = Finset.univ ∧
    1 ≤ (N₀ ∩ A).card ∧ (N₀ ∩ A).card ≤ 2 ∧
    1 ≤ (N₀ ∩ B).card ∧ (N₀ ∩ B).card ≤ 2 ∧
    ((A.card = 2 ∧ B.card = 2) ∨ (A.card = 3 ∧ B.card = 1) ∨ (A.card = 1 ∧ B.card = 3)) ∧
    (A.card = 3 → B ⊆ N₀ ∧ (N₀ ∩ A).card = 2 ∧ ∀ i ∈ A, i ∉ N₀ → w i 0 < w i 2 ∧ w i 2 < w i 1) := by
  intro N₀ A B
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    linarith [(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2]
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_filter, true_and]
    rcases lt_or_gt_of_ne (hstrict i (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21
    · exact Or.inr h12
    · exact Or.inl h21
  have hsum4 : A.card + B.card = 4 := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    simpa using hc.symm
  have hNA_sub_W2 : N₀ ∩ A ⊆ Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 2 ≤ w i k) := by
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hiN, hiA⟩
    have hN := (Finset.mem_filter.mp hiN).2
    have hA := (Finset.mem_filter.mp hiA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => ?_⟩
    fin_cases k
    · exact le_of_lt hN.2
    · exact le_of_lt hA
    · exact le_refl _
  have hNB_sub_W1 : N₀ ∩ B ⊆ Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 1 ≤ w i k) := by
    intro i hi
    rcases Finset.mem_inter.mp hi with ⟨hiN, hiB⟩
    have hN := (Finset.mem_filter.mp hiN).2
    have hB := (Finset.mem_filter.mp hiB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => ?_⟩
    fin_cases k
    · exact le_of_lt hN.1
    · exact le_refl _
    · exact le_of_lt hB
  have hNA_le2 : (N₀ ∩ A).card ≤ 2 := le_trans (Finset.card_le_card hNA_sub_W2) (hmw 2)
  have hNB_le2 : (N₀ ∩ B).card ≤ 2 := le_trans (Finset.card_le_card hNB_sub_W1) (hmw 1)
  have hN_part : N₀ = (N₀ ∩ A) ∪ (N₀ ∩ B) := by
    rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
  have hN_disj : Disjoint (N₀ ∩ A) (N₀ ∩ B) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hN_card_eq : N₀.card = (N₀ ∩ A).card + (N₀ ∩ B).card := by
    conv_lhs => rw [hN_part]
    exact Finset.card_union_of_disjoint hN_disj
  change 3 ≤ N₀.card at hN₀_ge3
  have hNA_ge1 : 1 ≤ (N₀ ∩ A).card := by omega
  have hNB_ge1 : 1 ≤ (N₀ ∩ B).card := by omega
  have hA_ge1 : 1 ≤ A.card := le_trans hNA_ge1 (Finset.card_le_card Finset.inter_subset_right)
  have hB_ge1 : 1 ≤ B.card := le_trans hNB_ge1 (Finset.card_le_card Finset.inter_subset_right)
  have hcases : (A.card = 2 ∧ B.card = 2) ∨ (A.card = 3 ∧ B.card = 1) ∨ (A.card = 1 ∧ B.card = 3) := by
    omega
  refine ⟨hsum4, hdisj, hunion, hNA_ge1, hNA_le2, hNB_ge1, hNB_le2, hcases, ?_⟩
  intro hA3
  have hB1 : B.card = 1 := by omega
  have hNB_le_B : (N₀ ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hNB_eq1 : (N₀ ∩ B).card = 1 := by omega
  have hNA_eq2 : (N₀ ∩ A).card = 2 := by omega
  have hB_sub_N₀ : B ⊆ N₀ := by
    have hEq : N₀ ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    rw [← hEq]
    exact Finset.inter_subset_left
  refine ⟨hB_sub_N₀, hNA_eq2, ?_⟩
  intro i hiA hi_notN
  have hw21 : w i 2 < w i 1 := (Finset.mem_filter.mp hiA).2
  refine ⟨?_, hw21⟩
  by_contra h20
  push Not at h20
  have hne02 : w i 0 ≠ w i 2 := hstrict i (by decide : (0 : Fin 3) ≠ 2)
  have hw20 : w i 2 < w i 0 := lt_of_le_of_ne h20 hne02.symm
  -- Then `i ∈ W₂` (`w i 2 ≤ w i k` for all `k`), disjoint from `N₀ ∩ A` (`card = 2`), contradicting `hmw 2`!
  have hi_W2 : i ∈ Finset.univ.filter (fun j : Fin 4 => ∀ k : Fin 3, w j 2 ≤ w j k) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => ?_⟩
    fin_cases k
    · exact le_of_lt hw20
    · exact le_of_lt hw21
    · exact le_refl _
  have hi_not_NA : i ∉ N₀ ∩ A := fun hm => hi_notN (Finset.mem_inter.mp hm).1
  have hins_sub : insert i (N₀ ∩ A) ⊆
      Finset.univ.filter (fun j : Fin 4 => ∀ k : Fin 3, w j 2 ≤ w j k) :=
    Finset.insert_subset_iff.mpr ⟨hi_W2, hNA_sub_W2⟩
  have hcard3 : (insert i (N₀ ∩ A)).card = 3 := by
    rw [Finset.card_insert_of_notMem hi_not_NA, hNA_eq2]
  have hle2 := le_trans (Finset.card_le_card hins_sub) (hmw 2)
  omega

/-- Direct `q`-lifted 2-vs-2 equitable type-`2` spillover allocation on `ι`:
`s₁` receives `e_0 + (R₂ - R₂ / 2) • e_2 + q • e_{f s₁}`, `s₂` (`s₂ ≠ s₁`) receives
`e_0 + (R₂ / 2) • e_2 + q • e_{f s₂}`, and every active agent `a ∉ ({s₁, s₂} : Finset ι)`
receives `xA ⟨a, ha⟩ + q • e_{f a}`. -/
def liftedSpilloverAlloc {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : ι) (f : ι → Fin 3) (q R₂ : ℕ)
    (xA : {i : ι // i ∉ ({s₁, s₂} : Finset ι)} → Fin 3 → ℕ) : ι → Fin 3 → ℕ :=
  fun i k =>
    (if hi : i ∈ ({s₁, s₂} : Finset ι) then
      if k = 0 then 1
      else if k = 2 then (if i = s₁ then R₂ - R₂ / 2 else R₂ / 2)
      else 0
    else xA ⟨i, hi⟩ k) + if k = f i then q else 0

/-- Column-sum conservation for `liftedSpilloverAlloc`. -/
theorem isTypeCountAlloc_liftedSpilloverAlloc
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    {f : ι → Fin 3} {q c₂ : ℕ} {m : Fin 3 → ℕ}
    (hm0 : m 0 = 2)
    (hf_ne0 : ∀ i : ι, f i ≠ 0)
    (hq1 : q * (Finset.univ.filter (fun i : ι => f i = 1)).card ≤ m 1)
    (hq2 : q * (Finset.univ.filter (fun i : ι => f i = 2)).card ≤ m 2)
    (hc₂ : c₂ ≤ m 2 - q * (Finset.univ.filter (fun i : ι => f i = 2)).card)
    {xA : {i : ι // i ∉ ({s₁, s₂} : Finset ι)} → Fin 3 → ℕ}
    (hxA_alloc : IsTypeCountAlloc
      (fun k : Fin 3 =>
        if k = 0 then 0
        else if k = 1 then m 1 - q * (Finset.univ.filter (fun i : ι => f i = 1)).card
        else c₂) xA) :
    IsTypeCountAlloc m
      (liftedSpilloverAlloc s₁ s₂ f q
        (m 2 - q * (Finset.univ.filter (fun i : ι => f i = 2)).card - c₂) xA) := by
  let F : Finset ι := {s₁, s₂}
  let M₁ : ℕ := m 1 - q * (Finset.univ.filter (fun i : ι => f i = 1)).card
  let M₂ : ℕ := m 2 - q * (Finset.univ.filter (fun i : ι => f i = 2)).card
  let R₂ : ℕ := M₂ - c₂
  let base : ι → Fin 3 → ℕ := fun i k =>
    if hi : i ∈ F then
      if k = 0 then 1
      else if k = 2 then (if i = s₁ then R₂ - R₂ / 2 else R₂ / 2)
      else 0
    else xA ⟨i, hi⟩ k
  have hbase_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) base := by
    intro k
    dsimp only [base]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ F))]
    have hfiltF : (Finset.univ.filter (· ∈ F)) = F := by ext i; simp
    rw [hfiltF]
    have hsumF : (∑ i ∈ F,
        if hi : i ∈ F then
          if k = 0 then 1
          else if k = 2 then (if i = s₁ then R₂ - R₂ / 2 else R₂ / 2)
          else 0
        else xA ⟨i, hi⟩ k) =
        if k = 0 then 2 else if k = 2 then R₂ else 0 := by
      have hc : ∀ i ∈ F,
          (if hi : i ∈ F then
            if k = 0 then 1
            else if k = 2 then (if i = s₁ then R₂ - R₂ / 2 else R₂ / 2)
            else 0
          else xA ⟨i, hi⟩ k) =
          (if k = 0 then 1
           else if k = 2 then (if i = s₁ then R₂ - R₂ / 2 else R₂ / 2)
           else 0) := fun i hi => by simp [hi]
      rw [Finset.sum_congr rfl hc]
      change (∑ i ∈ ({s₁, s₂} : Finset ι), _) = _
      rw [Finset.sum_pair hne]
      fin_cases k
      · simp
      · simp
      · simp [hne.symm]; omega
    have hsumA : (∑ i ∈ Finset.univ.filter (fun i => i ∉ F),
        if hi : i ∈ F then
          if k = 0 then 1
          else if k = 2 then (if i = s₁ then R₂ - R₂ / 2 else R₂ / 2)
          else 0
        else xA ⟨i, hi⟩ k) =
        ∑ a : {i : ι // i ∉ F}, xA a k := by
      symm
      refine Finset.sum_bij (fun (a : {i : ι // i ∉ F}) _ => a.1) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro a _; simp [a.2]
    rw [hsumF, hsumA, hxA_alloc k]
    fin_cases k
    · simp
    · simp [M₁]
    · simp [M₂, R₂]; omega
  have hl := isTypeCountAlloc_add_subfavRound_mul hbase_alloc f q
  intro k
  have hk := hl k
  fin_cases k
  · have h0 : (Finset.univ.filter (fun i : ι => f i = 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact hf_ne0 i
    simpa [liftedSpilloverAlloc, base, F, R₂, M₂, h0, hm0] using hk
  · dsimp only [liftedSpilloverAlloc, base, F, R₂, M₁, M₂] at hk ⊢
    exact hk.trans (Nat.sub_add_cancel hq1)
  · dsimp only [liftedSpilloverAlloc, base, F, R₂, M₁, M₂] at hk ⊢
    exact hk.trans (Nat.sub_add_cancel hq2)

/-- **General-`n` Direct Lifted 2-vs-2 Equitable Spillover `EFX₀` Theorem**:
Whenever `s₁ ≠ s₂`, `w s₂ 2 ≤ w s₂ 0`, `f : ι → Fin 3` selects each agent's sub-favorite in `{1, 2}`,
and `xA` is a two-type `IsTypeCountEFX0` allocation on `{i : ι // i ∉ ({s₁, s₂} : Finset ι)}`
(`∀ a, xA a 0 = 0`), `liftedSpilloverAlloc s₁ s₂ f q R₂ xA` satisfies `IsTypeCountEFX0 w`
unconditionally within `{s₁, s₂}` and within the active complement, reducing full `IsTypeCountEFX0 w`
solely to active-to-`{s₁, s₂}` non-envy and `{s₁, s₂}`-to-active non-envy. -/
theorem isTypeCountEFX0_lifted_spillover
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {s₁ s₂ : ι} (hne : s₁ ≠ s₂) (hs₂_20 : w s₂ 2 ≤ w s₂ 0)
    {f : ι → Fin 3} {q R₂ : ℕ}
    (hf12 : ∀ i : ι, f i = 1 ∨ f i = 2)
    (hfav : ∀ i : ι, ∀ k : Fin 3, (k = 1 ∨ k = 2) → w i k ≤ w i (f i))
    {xA : {i : ι // i ∉ ({s₁, s₂} : Finset ι)} → Fin 3 → ℕ}
    (hxA_zero : ∀ a : {i : ι // i ∉ ({s₁, s₂} : Finset ι)}, xA a 0 = 0)
    (hxA_efx : IsTypeCountEFX0 (fun a : {i : ι // i ∉ ({s₁, s₂} : Finset ι)} => w a.1) xA)
    (hact_to_S : ∀ (a : {i : ι // i ∉ ({s₁, s₂} : Finset ι)}), ∀ s ∈ ({s₁, s₂} : Finset ι),
      ∀ k : Fin 3, 1 ≤ liftedSpilloverAlloc s₁ s₂ f q R₂ xA s k →
        typeVal (w a.1) (liftedSpilloverAlloc s₁ s₂ f q R₂ xA s) - w a.1 k ≤
          typeVal (w a.1) (xA a) + (q : ℤ) * w a.1 (f a.1))
    (hS_to_act : ∀ s ∈ ({s₁, s₂} : Finset ι),
      ∀ (a : {i : ι // i ∉ ({s₁, s₂} : Finset ι)}), ∀ k : Fin 3,
        (1 ≤ xA a k ∨ (1 ≤ q ∧ k = f a.1)) →
        typeVal (w s) (xA a) + (q : ℤ) * w s (f a.1) - w s k ≤
          w s 0 + ((if s = s₁ then R₂ - R₂ / 2 else R₂ / 2 : ℕ) : ℤ) * w s 2 +
            (q : ℤ) * w s (f s)) :
    IsTypeCountEFX0 w (liftedSpilloverAlloc s₁ s₂ f q R₂ xA) := by
  let F : Finset ι := {s₁, s₂}
  let x := liftedSpilloverAlloc s₁ s₂ f q R₂ xA
  let d : ι → ℕ := fun s => if s = s₁ then R₂ - R₂ / 2 else R₂ / 2
  have hw_f_le : ∀ i j : ι, w i (f j) ≤ w i (f i) := fun i j => hfav i (f j) (hf12 j)
  have hx_val_F : ∀ (u s : ι), s ∈ F →
      typeVal (w u) (x s) = w u 0 + (d s : ℤ) * w u 2 + (q : ℤ) * w u (f s) := by
    intro u s hs
    have hEq : x s = fun k =>
        (if k = 0 then 1 else if k = 2 then d s else 0) + (if k = f s then q else 0) := by
      funext k; simp [x, F, d, liftedSpilloverAlloc, hs]
    rw [hEq, typeVal_add, typeVal_fin3]
    have h2 : typeVal (w u) (fun k : Fin 3 => if k = f s then q else 0) = (q : ℤ) * w u (f s) := by
      unfold typeVal; simp
    rw [h2]; simp
  have hx_val_notF : ∀ (u i : ι) (hi : i ∉ F),
      typeVal (w u) (x i) = typeVal (w u) (xA ⟨i, hi⟩) + (q : ℤ) * w u (f i) := by
    intro u i hi
    have hEq : x i = fun k => xA ⟨i, hi⟩ k + (if k = f i then q else 0) := by
      funext k; simp [x, F, liftedSpilloverAlloc, hi]
    rw [hEq, typeVal_add]
    congr 1; unfold typeVal; simp
  intro i j k hxk
  by_cases hjF : j ∈ F
  · by_cases hiF : i ∈ F
    · -- Spillover-`0` vs Spillover-`0` (`i, j ∈ {s₁, s₂}`): unconditional!
      by_cases hij : i = j
      · subst j
        change typeVal (w i) (x i) - w i k ≤ typeVal (w i) (x i)
        linarith [hw i k]
      have hxj_def : x j k =
          (if k = 0 then 1 else if k = 2 then d j else 0) + (if k = f j then q else 0) := by
        simp [x, F, d, liftedSpilloverAlloc, hjF]
      have hmul_q : (q : ℤ) * w i (f j) ≤ (q : ℤ) * w i (f i) :=
        mul_le_mul_of_nonneg_left (hw_f_le i j) (Nat.cast_nonneg q)
      have hij_cases : (i = s₁ ∧ j = s₂) ∨ (i = s₂ ∧ j = s₁) := by
        rcases Finset.mem_insert.mp hiF with rfl | hi2 <;>
        rcases Finset.mem_insert.mp hjF with rfl | hj2
        · exact False.elim (hij rfl)
        · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hj2⟩
        · exact Or.inr ⟨Finset.mem_singleton.mp hi2, rfl⟩
        · exact False.elim (hij ((Finset.mem_singleton.mp hi2).trans (Finset.mem_singleton.mp hj2).symm))
      change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
      rw [hx_val_F i j hjF, hx_val_F i i hiF]
      have hd_le_12 : (d s₂ : ℤ) ≤ (d s₁ : ℤ) := by dsimp [d]; simp [hne.symm]; omega
      have hd_le_21 : (d s₁ : ℤ) ≤ (d s₂ : ℤ) + 1 := by dsimp [d]; simp [hne.symm]; omega
      fin_cases k <;> dsimp only at hxj_def hxk ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxj_def hxk ⊢
      · -- `k = 0`:
        rcases hij_cases with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
        · rw [hi1, hj2] at hmul_q ⊢
          have hm := mul_le_mul_of_nonneg_right hd_le_12 (hw s₁ 2)
          linarith [hw s₁ 0]
        · rw [hi2, hj1] at hmul_q ⊢
          have hm := mul_le_mul_of_nonneg_right hd_le_21 (hw s₂ 2)
          have hexp : ((d s₂ : ℤ) + 1) * w s₂ 2 = (d s₂ : ℤ) * w s₂ 2 + w s₂ 2 := by ring
          linarith [hs₂_20, hm, hexp]
      · -- `k = 1`: so `f j = 1` and `1 ≤ q`!
        change 1 ≤ x j 1 at hxk
        rw [hxj_def] at hxk
        have hxk1 : 1 ≤ if (1 : Fin 3) = f j then q else 0 := by simpa using hxk
        have hfj1 : f j = 1 ∧ 1 ≤ q := by
          by_cases h : f j = 1
          · exact ⟨h, by simpa [h] using hxk1⟩
          · have hne1 : (1 : Fin 3) ≠ f j := Ne.symm h
            simp [hne1] at hxk1
        rcases hfj1 with ⟨hfj_eq, hq1⟩
        rw [hfj_eq]
        have hq_sub : (q : ℤ) * w i 1 - w i 1 = ((q - 1 : ℕ) : ℤ) * w i 1 := by
          have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          rw [this, sub_mul, one_mul]
        have hq_split : (q : ℤ) * w i (f i) = ((q - 1 : ℕ) : ℤ) * w i (f i) + w i (f i) := by
          have : (q : ℤ) = ((q - 1 : ℕ) : ℤ) + 1 := by omega
          nth_rw 1 [this]; rw [add_mul, one_mul]
        have hm1 : ((q - 1 : ℕ) : ℤ) * w i 1 ≤ ((q - 1 : ℕ) : ℤ) * w i (f i) :=
          mul_le_mul_of_nonneg_left (hfav i 1 (Or.inl rfl)) (Nat.cast_nonneg _)
        have hw2_le_f : w i 2 ≤ w i (f i) := hfav i 2 (Or.inr rfl)
        rcases hij_cases with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
        · rw [hi1] at hq_sub hq_split hm1 hw2_le_f
          rw [hi1, hj2]
          have hm := mul_le_mul_of_nonneg_right hd_le_12 (hw s₁ 2)
          linarith [hw s₁ (f s₁)]
        · rw [hi2] at hq_sub hq_split hm1 hw2_le_f
          rw [hi2, hj1]
          have hm := mul_le_mul_of_nonneg_right hd_le_21 (hw s₂ 2)
          have hstep : ((d s₁ : ℤ) - (d s₂ : ℤ)) * w s₂ 2 ≤ 1 * w s₂ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (hw s₂ 2)
          linarith
      · -- `k = 2`: either `1 ≤ d j` or (`d j = 0`, `f j = 2`, `1 ≤ q`)!
        change 1 ≤ x j 2 at hxk
        rw [hxj_def] at hxk
        have hxk2 : 1 ≤ d j + (if (2 : Fin 3) = f j then q else 0) := by simpa using hxk
        by_cases hdj1 : 1 ≤ d j
        · have hd_cnt : (d j : ℤ) - 1 ≤ (d i : ℤ) := by
            rcases hij_cases with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
            · rw [hi1, hj2]; omega
            · rw [hi2, hj1]; omega
          have hm := mul_le_mul_of_nonneg_right hd_cnt (hw i 2)
          have hexp : ((d j : ℤ) - 1) * w i 2 = (d j : ℤ) * w i 2 - w i 2 := by ring
          linarith
        · have hdj0 : d j = 0 := by omega
          have hfj2 : f j = 2 ∧ 1 ≤ q := by
            by_cases h : f j = 2
            · exact ⟨h, by simpa [hdj0, h] using hxk2⟩
            · have hne2 : (2 : Fin 3) ≠ f j := Ne.symm h
              simp [hdj0, hne2] at hxk2
          rcases hfj2 with ⟨hfj_eq, hq1⟩
          rw [hdj0, hfj_eq]
          simp only [Nat.cast_zero, zero_mul, add_zero]
          have hdi_nn : (0 : ℤ) ≤ (d i : ℤ) * w i 2 :=
            mul_nonneg (Nat.cast_nonneg _) (hw i 2)
          have hq_le : (q : ℤ) * w i 2 - w i 2 ≤ (q : ℤ) * w i (f i) := by
            have : (q : ℤ) * w i 2 ≤ (q : ℤ) * w i (f i) :=
              mul_le_mul_of_nonneg_left (hfav i 2 (Or.inr rfl)) (Nat.cast_nonneg _)
            linarith [hw i 2]
          linarith
    · -- Active `i ∉ F` looking at `j ∈ F`:
      change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
      rw [hx_val_notF i i hiF]
      exact hact_to_S ⟨i, hiF⟩ j hjF k hxk
  · -- `j ∉ F`: active agent `b = ⟨j, hjF⟩`
    let b : {l : ι // l ∉ F} := ⟨j, hjF⟩
    have hxj_def : x j k = xA b k + (if k = f j then q else 0) := by
      simp [x, b, F, liftedSpilloverAlloc, hjF]
    have hor : 1 ≤ xA b k ∨ (1 ≤ q ∧ k = f j) := by
      change 1 ≤ x j k at hxk
      rw [hxj_def] at hxk
      by_cases h1 : 1 ≤ xA b k
      · exact Or.inl h1
      · right
        have h0 : xA b k = 0 := by omega
        rw [h0, zero_add] at hxk
        by_cases hkf : k = f j
        · exact ⟨by simpa [hkf] using hxk, hkf⟩
        · simp [hkf] at hxk
    change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
    rw [hx_val_notF i j hjF]
    by_cases hiF : i ∈ F
    · rw [hx_val_F i i hiF]
      exact hS_to_act i hiF b k hor
    · rw [hx_val_notF i i hiF]
      let a : {l : ι // l ∉ F} := ⟨i, hiF⟩
      have hmul_q : (q : ℤ) * w i (f j) ≤ (q : ℤ) * w i (f i) :=
        mul_le_mul_of_nonneg_left (hw_f_le i j) (Nat.cast_nonneg q)
      rcases hor with hxAk | ⟨hq1, rfl⟩
      · have he := hxA_efx a b k hxAk
        dsimp only [a, b] at he ⊢
        linarith
      · have hq_sub : (q : ℤ) * w i (f j) - w i (f j) = ((q - 1 : ℕ) : ℤ) * w i (f j) := by
          have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
          rw [this, sub_mul, one_mul]
        have hq_split : (q : ℤ) * w i (f i) = w i (f i) + ((q - 1 : ℕ) : ℤ) * w i (f i) := by
          have : (q : ℤ) = 1 + ((q - 1 : ℕ) : ℤ) := by omega
          nth_rw 1 [this]; rw [add_mul, one_mul]
        have hm_sub : ((q - 1 : ℕ) : ℤ) * w i (f j) ≤ ((q - 1 : ℕ) : ℤ) * w i (f i) :=
          mul_le_mul_of_nonneg_left (hw_f_le i j) (Nat.cast_nonneg _)
        by_cases hb1 : 1 ≤ xA b 1
        · have he1 := hxA_efx a b 1 hb1
          have hw1_le : w i 1 ≤ w i (f i) := hfav i 1 (Or.inl rfl)
          dsimp only [a, b] at he1 ⊢
          linarith
        · by_cases hb2 : 1 ≤ xA b 2
          · have he2 := hxA_efx a b 2 hb2
            have hw2_le : w i 2 ≤ w i (f i) := hfav i 2 (Or.inr rfl)
            dsimp only [a, b] at he2 ⊢
            linarith
          · have h0 := hxA_zero b
            have h10 : xA b 1 = 0 := by omega
            have h20 : xA b 2 = 0 := by omega
            have hv0 : typeVal (w i) (xA b) = 0 := by
              rw [typeVal_fin3, h0, h10, h20]; simp
            have hv_a_nn := typeVal_nonneg (hw i) (xA a)
            have hwf_nn := hw i (f i)
            dsimp only [a, b] at hv0 hv_a_nn ⊢
            linarith

/-- Helper extracting the two distinct elements of a cardinality-2 `Finset`. -/
private theorem exists_pair_of_card_two {α : Type*} [DecidableEq α] {S : Finset α}
    (hcard : S.card = 2) :
    ∃ x y : α, x ≠ y ∧ S = {x, y} := by
  rw [Finset.card_eq_two] at hcard
  exact hcard

/-- Oriented core of `exists_typeCount_efx0_two_zeros_no_pure_axis` once `∀ a ∈ A, EA a` holds:
freezing `B` at singletons `e_0` and running `isTypeCountEFX0_two_agent_buyer_opt_homo` on `A`
yields a complete `IsTypeCountEFX0 w` allocation of `m`. -/
private theorem exists_two_zeros_no_pure_axis_of_all_A_envy
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hm0 : m 0 = 2) (hm1 : 2 ≤ m 1) (hm2 : 2 ≤ m 2)
    (hnopure : ∀ i : Fin 4, (m 1 : ℤ) * w i 1 < w i 0 ∧ (m 2 : ℤ) * w i 2 < w i 0)
    {A B : Finset (Fin 4)}
    (hA_mem : ∀ i : Fin 4, i ∈ A ↔ w i 2 < w i 1)
    (hB_mem : ∀ i : Fin 4, i ∈ B ↔ w i 1 < w i 2)
    (hAB_part : ∀ i : Fin 4, i ∈ A ↔ i ∉ B)
    (hA_card : A.card = 2) (hB_card : B.card = 2)
    (hallA : ∀ a ∈ A,
      w a 0 < ((m 1 - m 1 / 2 : ℕ) : ℤ) * w a 1 + ((m 2 / 2 - 1 : ℕ) : ℤ) * w a 2) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x ∧ (∀ i : Fin 4, x i 0 ≤ 1) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let K₁ : ℕ := m 1 / 2
  let K₂ : ℕ := m 2 / 2
  have hK₁_pos : 1 ≤ K₁ := by dsimp [K₁]; omega
  have hK₂_pos : 1 ≤ K₂ := by dsimp [K₂]; omega
  -- Extract `A = {a₀, a₁}` ordered by `w u_lo 1 * w u_hi 2 ≤ w u_hi 1 * w u_lo 2`:
  rcases exists_pair_of_card_two hA_card with ⟨x₀, x₁, hx_ne, hA_eq⟩
  have hx₀A : x₀ ∈ A := by rw [hA_eq]; simp
  have hx₁A : x₁ ∈ A := by rw [hA_eq]; simp
  let u_hi0 : Fin 4 := if w x₁ 1 * w x₀ 2 ≤ w x₀ 1 * w x₁ 2 then x₀ else x₁
  let u_lo0 : Fin 4 := if w x₁ 1 * w x₀ 2 ≤ w x₀ 1 * w x₁ 2 then x₁ else x₀
  have hhi_ne_lo : u_hi0 ≠ u_lo0 := by
    dsimp [u_hi0, u_lo0]; split_ifs <;> [exact hx_ne; exact hx_ne.symm]
  have hhi_A : u_hi0 ∈ A := by dsimp [u_hi0]; split_ifs <;> assumption
  have hlo_A : u_lo0 ∈ A := by dsimp [u_lo0]; split_ifs <;> assumption
  have hratio_A : w u_lo0 1 * w u_hi0 2 ≤ w u_hi0 1 * w u_lo0 2 := by
    dsimp [u_hi0, u_lo0]
    split_ifs with h
    · exact h
    · linarith
  -- Deduce `m 1 = 2 * K₁ + 1`, `2 * w u_lo0 2 < w u_lo0 1`, `2 * K₁ + 2 ≤ K₂`, and bounds on `t_lo`, `r_hi`:
  have hEA_lo := hallA u_lo0 hlo_A
  have hnp_lo1 := (hnopure u_lo0).1
  have hnp_lo2 := (hnopure u_lo0).2
  have hw_lo21 : w u_lo0 2 < w u_lo0 1 := (hA_mem u_lo0).mp hlo_A
  have hm1_odd : m 1 - m 1 / 2 = K₁ + 1 := by
    by_contra hnot
    have heven : m 1 - m 1 / 2 = K₁ := by dsimp [K₁] at *; omega
    rw [heven] at hEA_lo
    have h1 : 2 * (K₁ : ℤ) ≤ (m 1 : ℤ) := by dsimp [K₁]; omega
    have h2 : 2 * ((K₂ - 1 : ℕ) : ℤ) < (m 2 : ℤ) := by dsimp [K₂]; omega
    have hm_a := mul_le_mul_of_nonneg_right h1 (le_of_lt (hpos u_lo0 1))
    have hm_b := mul_lt_mul_of_pos_right h2 (hpos u_lo0 2)
    linarith
  have hm1_eq : m 1 = 2 * K₁ + 1 := by dsimp [K₁] at hm1_odd ⊢; omega
  rw [hm1_odd] at hEA_lo
  change w u_lo0 0 < ((K₁ + 1 : ℕ) : ℤ) * w u_lo0 1 + ((K₂ - 1 : ℕ) : ℤ) * w u_lo0 2 at hEA_lo
  have hK₂_sub_z : ((K₂ - 1 : ℕ) : ℤ) = (K₂ : ℤ) - 1 := by omega
  have hm1_z : (m 1 : ℤ) = 2 * (K₁ : ℤ) + 1 := by exact_mod_cast hm1_eq
  have hm2_ge_2K₂ : 2 * (K₂ : ℤ) ≤ (m 2 : ℤ) := by dsimp [K₂]; omega
  have hm2_2K₂_mul := mul_le_mul_of_nonneg_right hm2_ge_2K₂ (le_of_lt (hpos u_lo0 2))
  -- `2 * w u_lo0 2 < w u_lo0 1`:
  have hw_lo_gt2 : 2 * w u_lo0 2 < w u_lo0 1 := by
    have hEA' : w u_lo0 0 < ((K₁ : ℤ) + 1) * w u_lo0 1 + ((K₂ : ℤ) - 1) * w u_lo0 2 := by
      simpa [hK₂_sub_z] using hEA_lo
    have hnp1' : (2 * (K₁ : ℤ) + 1) * w u_lo0 1 < w u_lo0 0 := by
      simpa [hm1_z] using hnp_lo1
    have hid1 : 2 * (((K₁ : ℤ) + 1) * w u_lo0 1 + ((K₂ : ℤ) - 1) * w u_lo0 2) =
        (2 * (K₁ : ℤ) + 1) * w u_lo0 1 + w u_lo0 1 +
          2 * (K₂ : ℤ) * w u_lo0 2 - 2 * w u_lo0 2 := by ring
    linarith [hEA', hnp1', hm2_2K₂_mul, hnp_lo2, hid1]
  -- `(K₁ : ℤ) * w u_lo0 1 < ((K₂ : ℤ) - 1) * w u_lo0 2`:
  have hK_cross : (K₁ : ℤ) * w u_lo0 1 < ((K₂ : ℤ) - 1) * w u_lo0 2 := by
    have hEA' : w u_lo0 0 < ((K₁ : ℤ) + 1) * w u_lo0 1 + ((K₂ : ℤ) - 1) * w u_lo0 2 := by
      simpa [hK₂_sub_z] using hEA_lo
    have hnp1' : (2 * (K₁ : ℤ) + 1) * w u_lo0 1 < w u_lo0 0 := by
      simpa [hm1_z] using hnp_lo1
    have hid2 : (2 * (K₁ : ℤ) + 1) * w u_lo0 1 =
        (K₁ : ℤ) * w u_lo0 1 + ((K₁ : ℤ) + 1) * w u_lo0 1 := by ring
    linarith [hEA', hnp1', hid2]
  -- `2 * K₁ + 2 ≤ K₂`:
  have hK₂_ge : 2 * K₁ + 2 ≤ K₂ := by
    have hmul_gt : 2 * (K₁ : ℤ) * w u_lo0 2 < ((K₂ : ℤ) - 1) * w u_lo0 2 := by
      have hK1z : (0 : ℤ) < (K₁ : ℤ) := by exact_mod_cast hK₁_pos
      have hm_k := mul_lt_mul_of_pos_left hw_lo_gt2 hK1z
      have hid3 : (K₁ : ℤ) * (2 * w u_lo0 2) = 2 * (K₁ : ℤ) * w u_lo0 2 := by ring
      linarith [hm_k, hid3, hK_cross]
    have hlt_z : 2 * (K₁ : ℤ) < (K₂ : ℤ) - 1 :=
      lt_of_mul_lt_mul_right hmul_gt (le_of_lt (hpos u_lo0 2))
    omega
  -- Set up `{i : Fin 4 // i ∉ B}` (`= A`) and `isTypeCountEFX0_two_agent_buyer_opt_homo`:
  let u_hi : {i : Fin 4 // i ∉ B} := ⟨u_hi0, (hAB_part u_hi0).mp hhi_A⟩
  let u_lo : {i : Fin 4 // i ∉ B} := ⟨u_lo0, (hAB_part u_lo0).mp hlo_A⟩
  have hne_sub : u_hi ≠ u_lo := fun h => hhi_ne_lo (congrArg Subtype.val h)
  have hcov_sub : ∀ a : {i : Fin 4 // i ∉ B}, a = u_hi ∨ a = u_lo := by
    intro a
    have haA : a.1 ∈ A := (hAB_part a.1).mpr a.2
    have hA_pair : A = {u_hi0, u_lo0} := by
      dsimp [u_hi0, u_lo0]
      split_ifs
      · exact hA_eq
      · rw [hA_eq, Finset.pair_comm]
    rw [hA_pair] at haA
    rcases Finset.mem_insert.mp haA with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
  let wA : {i : Fin 4 // i ∉ B} → Fin 3 → ℤ := fun a => w a.1
  have hwA_nn : IsNonnegTypeProfile wA := fun a k => hw_nn a.1 k
  have hbo := isTypeCountEFX0_two_agent_buyer_opt_homo hwA_nn hne_sub hcov_sub
    (le_of_lt ((hA_mem u_hi0).mp hhi_A)) (hpos u_lo0 2) hratio_A (m 1) (m 2)
  let k_hi : ℕ := m 1 - m 1 / 2
  let k_lo : ℕ := m 1 / 2
  let t_lo : ℕ := (((k_hi - k_lo : ℕ) : ℤ) * w u_lo0 1 / w u_lo0 2).toNat
  let r_hi : ℕ := (m 2 - min (m 2) t_lo) / 2
  let b_hi : Fin 3 → ℕ := fun k => if k = 0 then 0 else if k = 1 then k_hi else r_hi
  let b_lo : Fin 3 → ℕ := fun k => if k = 0 then 0 else if k = 1 then k_lo else m 2 - r_hi
  let xA : {i : Fin 4 // i ∉ B} → Fin 3 → ℕ := twoAgentPairAlloc u_hi b_hi b_lo
  have hr_hi_le : r_hi ≤ m 2 := hbo.1
  have hxA_efx : IsTypeCountEFX0 wA xA := hbo.2
  have hxA_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => m k - if k = 0 then B.card else 0) xA := by
    have ha := isTypeCountAlloc_twoAgentPairAlloc hne_sub hcov_sub
      (b₀ := b_hi) (b₁ := b_lo) (M₁ := m 1) (M₂ := m 2)
      rfl rfl (by dsimp [b_hi, b_lo, k_hi, k_lo]; omega)
      (by dsimp [b_hi, b_lo]; omega)
    intro k
    have hk := ha k
    fin_cases k
    · simpa [hm0, hB_card] using hk
    · simpa using hk
    · simpa using hk
  -- Establish `2 ≤ t_lo`, `t_lo ≤ K₂ - 2`, `r_hi ≤ K₂ - 1`, and `K₁ + 1 ≤ r_hi`:
  have hgap1 : k_hi - k_lo = 1 := by dsimp [k_hi, k_lo, K₁] at hm1_odd ⊢; omega
  have ht_lo_def : t_lo = (w u_lo0 1 / w u_lo0 2).toNat := by
    dsimp [t_lo]; rw [hgap1]; simp
  have hdiv_ge2 : 2 ≤ w u_lo0 1 / w u_lo0 2 := by
    have h2 : 2 * w u_lo0 2 ≤ w u_lo0 1 := le_of_lt hw_lo_gt2
    have hd := Int.ediv_le_ediv (hpos u_lo0 2) h2
    rwa [Int.mul_ediv_cancel _ (ne_of_gt (hpos u_lo0 2))] at hd
  have ht_lo_z : (t_lo : ℤ) = w u_lo0 1 / w u_lo0 2 := by
    rw [ht_lo_def]; exact Int.toNat_of_nonneg (by linarith)
  have ht_lo_ge2 : 2 ≤ t_lo := by
    have : (2 : ℤ) ≤ (t_lo : ℤ) := by linarith
    exact_mod_cast this
  have ht_lo_mul_le : (t_lo : ℤ) * w u_lo0 2 ≤ w u_lo0 1 := by
    have hmod_eq := Int.mul_ediv_add_emod (w u_lo0 1) (w u_lo0 2)
    have hmod_nn := Int.emod_nonneg (w u_lo0 1) (ne_of_gt (hpos u_lo0 2))
    rw [ht_lo_z, mul_comm]
    linarith [hmod_eq, hmod_nn]
  have ht_lo_le : t_lo ≤ K₂ - 2 := by
    have h1 : (K₁ : ℤ) * ((t_lo : ℤ) * w u_lo0 2) ≤ (K₁ : ℤ) * w u_lo0 1 :=
      mul_le_mul_of_nonneg_left ht_lo_mul_le (Nat.cast_nonneg _)
    have hid_assoc : (K₁ : ℤ) * ((t_lo : ℤ) * w u_lo0 2) =
        ((K₁ : ℤ) * (t_lo : ℤ)) * w u_lo0 2 := by ring
    have h2 : ((K₁ : ℤ) * (t_lo : ℤ)) * w u_lo0 2 < ((K₂ : ℤ) - 1) * w u_lo0 2 := by
      linarith [h1, hid_assoc, hK_cross]
    have h3 : (K₁ : ℤ) * (t_lo : ℤ) < (K₂ : ℤ) - 1 :=
      lt_of_mul_lt_mul_right h2 (le_of_lt (hpos u_lo0 2))
    have h4 : (1 : ℤ) * (t_lo : ℤ) ≤ (K₁ : ℤ) * (t_lo : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hK₁_pos) (Nat.cast_nonneg _)
    omega
  have hr_hi_upper : r_hi ≤ K₂ - 1 := by
    dsimp [r_hi, K₂] at *; omega
  have hr_hi_lower : K₁ + 1 ≤ r_hi := by
    dsimp [r_hi, K₂] at *; omega
  -- Verify `hfrozen_noenvy` for `extendWithFrozenSingletons B 0 xA`:
  refine ⟨extendWithFrozenSingletons B 0 xA,
    isTypeCountAlloc_extendWithFrozenSingletons (by simp [hm0, hB_card]) hxA_alloc,
    isTypeCountEFX0_extendWithFrozenSingletons hw_nn hxA_efx ?_,
    fun i => by
      dsimp [extendWithFrozenSingletons, xA, twoAgentPairAlloc, b_hi, b_lo]
      split_ifs <;> simp⟩
  intro s hsB a k hxk
  have hws12 : w s 1 < w s 2 := (hB_mem s).mp hsB
  have hnp_s1 := (hnopure s).1
  have hnp_s2 := (hnopure s).2
  -- Bound `(K₁ + 1) * w s 1 + (K₂ - 1) * w s 2 < w s 0` for `s ∈ B`:
  have hB_cross : ((K₁ + 1 : ℕ) : ℤ) * w s 1 + ((K₂ - 1 : ℕ) : ℤ) * w s 2 < w s 0 := by
    have hm_s1 : (2 * (K₁ : ℤ) + 1) * w s 1 < w s 0 := by rw [← hm1_z]; exact hnp_s1
    have hm_s2 : 2 * (K₂ : ℤ) * w s 2 ≤ (m 2 : ℤ) * w s 2 :=
      mul_le_mul_of_nonneg_right hm2_ge_2K₂ (le_of_lt (hpos s 2))
    have hK₁_p1 : ((K₁ + 1 : ℕ) : ℤ) = (K₁ : ℤ) + 1 := by push_cast; rfl
    have hid_B : 2 * (((K₁ + 1 : ℕ) : ℤ) * w s 1 + ((K₂ - 1 : ℕ) : ℤ) * w s 2) =
        (2 * (K₁ : ℤ) + 1) * w s 1 + w s 1 + 2 * (K₂ : ℤ) * w s 2 - 2 * w s 2 := by
      rw [hK₁_p1, hK₂_sub_z]; ring
    linarith [hm_s1, hm_s2, hnp_s2, hws12, hpos s 2, hid_B]
  rcases hcov_sub a with ha_hi | ha_lo
  · rw [ha_hi] at hxk ⊢
    have hx_eq : xA u_hi = b_hi := by simp [xA, twoAgentPairAlloc]
    rw [hx_eq] at hxk ⊢
    have hv : typeVal (w s) b_hi = ((K₁ + 1 : ℕ) : ℤ) * w s 1 + (r_hi : ℤ) * w s 2 := by
      rw [typeVal_fin3]; dsimp [b_hi, k_hi]; rw [hm1_odd]; simp
    rw [hv]
    have hr_le : (r_hi : ℤ) * w s 2 ≤ ((K₂ - 1 : ℕ) : ℤ) * w s 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr_hi_upper) (le_of_lt (hpos s 2))
    linarith [hpos s k]
  · rw [ha_lo] at hxk ⊢
    have hx_eq : xA u_lo = b_lo := by simp [xA, twoAgentPairAlloc, hne_sub.symm]
    rw [hx_eq] at hxk ⊢
    have hv : typeVal (w s) b_lo = (K₁ : ℤ) * w s 1 + ((m 2 - r_hi : ℕ) : ℤ) * w s 2 := by
      rw [typeVal_fin3]; dsimp [b_lo, k_lo, K₁]; simp
    rw [hv]
    have hcnt_lt : (K₁ : ℤ) + ((m 2 - r_hi : ℕ) : ℤ) - 1 < (m 2 : ℤ) := by omega
    have hmul_lt := mul_lt_mul_of_pos_right hcnt_lt (hpos s 2)
    have hK₁_w12 : ((K₁ : ℤ) - 1) * w s 1 ≤ ((K₁ : ℤ) - 1) * w s 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hws12)
        (by have h1 : (1 : ℤ) ≤ (K₁ : ℤ) := by exact_mod_cast hK₁_pos
            linarith)
    have hK₁_w12_full : (K₁ : ℤ) * w s 1 ≤ (K₁ : ℤ) * w s 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hws12) (Nat.cast_nonneg _)
    have hid_k1a : ((K₁ : ℤ) - 1) * w s 1 = (K₁ : ℤ) * w s 1 - w s 1 := by ring
    have hid_k1b : ((K₁ : ℤ) + ((m 2 - r_hi : ℕ) : ℤ) - 1) * w s 2 =
        ((K₁ : ℤ) - 1) * w s 2 + ((m 2 - r_hi : ℕ) : ℤ) * w s 2 := by ring
    have hid_k2 : ((K₁ : ℤ) + ((m 2 - r_hi : ℕ) : ℤ) - 1) * w s 2 =
        (K₁ : ℤ) * w s 2 + ((m 2 - r_hi : ℕ) : ℤ) * w s 2 - w s 2 := by ring
    fin_cases k <;> dsimp only at hxk ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [b_lo] at hxk
    · linarith [hmul_lt, hnp_s2, hK₁_w12, hid_k1a, hid_k1b]
    · linarith [hmul_lt, hnp_s2, hK₁_w12_full, hid_k2]

/-- **Unconditional No-Pure-Axis `m 0 = 2` Complete `EFX₀` Existence Theorem**:
Whenever `m 0 = 2`, `2 ≤ m 1`, `2 ≤ m 2`, `max_worst ≤ 2`, and no single sub-favorite type alone
catches up to type `0` (`∀ i : Fin 4, (m 1 : ℤ) * w i 1 < w i 0 ∧ (m 2 : ℤ) * w i 2 < w i 0`),
a complete `IsTypeCountEFX0 w` allocation of `m` exists unconditionally. -/
theorem exists_typeCount_efx0_two_zeros_no_pure_axis
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 2) (hm1 : 2 ≤ m 1) (hm2 : 2 ≤ m 2)
    (hnopure : ∀ i : Fin 4, (m 1 : ℤ) * w i 1 < w i 0 ∧ (m 2 : ℤ) * w i 2 < w i 0) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x ∧ (∀ i : Fin 4, x i 0 ≤ 1) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  have hN₀_univ : N₀ = Finset.univ := by
    ext i
    simp only [N₀, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 : (1 : ℤ) * w i 1 ≤ (m 1 : ℤ) * w i 1 :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos i 1))
    have h2 : (1 : ℤ) * w i 2 ≤ (m 2 : ℤ) * w i 2 :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos i 2))
    exact ⟨by linarith [(hnopure i).1], by linarith [(hnopure i).2]⟩
  have hN₀_ge3 : 3 ≤ N₀.card := by rw [hN₀_univ]; decide
  have hdich := two_zeros_profile_dichotomy hstrict hmw hN₀_ge3
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
  have hNA_eq : N₀ ∩ A = A := by rw [hN₀_univ, Finset.univ_inter]
  have hNB_eq : N₀ ∩ B = B := by rw [hN₀_univ, Finset.univ_inter]
  have hA_card : A.card = 2 := by
    have h1 : A.card ≤ 2 := hNA_eq ▸ hdich.2.2.2.2.1
    have h2 : B.card ≤ 2 := hNB_eq ▸ hdich.2.2.2.2.2.2.1
    have h3 : A.card + B.card = 4 := hdich.1
    omega
  have hB_card : B.card = 2 := by
    have h3 : A.card + B.card = 4 := hdich.1
    omega
  have hA_mem : ∀ i : Fin 4, i ∈ A ↔ w i 2 < w i 1 := fun i => by simp [A]
  have hB_mem : ∀ i : Fin 4, i ∈ B ↔ w i 1 < w i 2 := fun i => by simp [B]
  have hAB_part : ∀ i : Fin 4, i ∈ A ↔ i ∉ B := by
    intro i
    constructor
    · intro hiA hiB
      exact Finset.disjoint_left.mp hdich.2.1 hiA hiB
    · intro hi_notB
      have hu : i ∈ A ∪ B := by rw [hdich.2.2.1]; exact Finset.mem_univ i
      rcases Finset.mem_union.mp hu with hiA | hiB
      · exact hiA
      · exact False.elim (hi_notB hiB)
  let cM₁ : ℕ := m 1 - m 1 / 2
  let K₁ : ℕ := m 1 / 2
  let cM₂ : ℕ := m 2 - m 2 / 2
  let K₂ : ℕ := m 2 / 2
  have hK₁_pos : 1 ≤ K₁ := by dsimp [K₁]; omega
  have hK₂_pos : 1 ≤ K₂ := by dsimp [K₂]; omega
  -- Check if there exist `s_A ∈ A` and `s_B ∈ B` with neither `EA s_A` nor `EB s_B`:
  by_cases hexA : ∃ s_A ∈ A,
      ((cM₁ : ℤ) * w s_A 1 + ((K₂ - 1 : ℕ) : ℤ) * w s_A 2 ≤ w s_A 0)
  · by_cases hexB : ∃ s_B ∈ B,
        (((K₁ - 1 : ℕ) : ℤ) * w s_B 1 + (cM₂ : ℤ) * w s_B 2 ≤ w s_B 0)
    · -- Direct `equitable_hetero` on `Fin 4 \ {s_A, s_B}`!
      rcases hexA with ⟨s_A, hs_A, hnoEA⟩
      rcases hexB with ⟨s_B, hs_B, hnoEB⟩
      have hsAB_ne : s_A ≠ s_B := fun hEq => by
        rw [hEq] at hs_A
        exact ((hAB_part s_B).mp hs_A) hs_B
      rcases exists_pair_of_card_two hA_card with ⟨a₀, a₁, ha_ne, hA_pair⟩
      rcases exists_pair_of_card_two hB_card with ⟨b₀, b₁, hb_ne, hB_pair⟩
      let u_A0 : Fin 4 := if s_A = a₀ then a₁ else a₀
      let u_B0 : Fin 4 := if s_B = b₀ then b₁ else b₀
      have hu_A0_mem : u_A0 ∈ A ∧ u_A0 ≠ s_A := by
        dsimp [u_A0]
        split_ifs with h
        · subst h; refine ⟨by rw [hA_pair]; simp, ha_ne.symm⟩
        · have hs1 : s_A = a₁ := by
            rw [hA_pair] at hs_A
            rcases Finset.mem_insert.mp hs_A with rfl | h2
            · exact False.elim (h rfl)
            · exact Finset.mem_singleton.mp h2
          subst hs1; refine ⟨by rw [hA_pair]; simp, ha_ne⟩
      have hu_B0_mem : u_B0 ∈ B ∧ u_B0 ≠ s_B := by
        dsimp [u_B0]
        split_ifs with h
        · subst h; refine ⟨by rw [hB_pair]; simp, hb_ne.symm⟩
        · have hs1 : s_B = b₁ := by
            rw [hB_pair] at hs_B
            rcases Finset.mem_insert.mp hs_B with rfl | h2
            · exact False.elim (h rfl)
            · exact Finset.mem_singleton.mp h2
          subst hs1; refine ⟨by rw [hB_pair]; simp, hb_ne⟩
      let F : Finset (Fin 4) := {s_A, s_B}
      have hF_card : F.card = 2 := Finset.card_pair hsAB_ne
      have huA_notF : u_A0 ∉ F := by
        simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hu_A0_mem.2, fun hEq => ?_⟩
        rw [hEq] at hu_A0_mem
        exact ((hAB_part s_B).mp hu_A0_mem.1) hs_B
      have huB_notF : u_B0 ∉ F := by
        simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun hEq => ?_, hu_B0_mem.2⟩
        rw [hEq] at hu_B0_mem
        exact ((hAB_part s_A).mp hs_A) hu_B0_mem.1
      let u_A : {i : Fin 4 // i ∉ F} := ⟨u_A0, huA_notF⟩
      let u_B : {i : Fin 4 // i ∉ F} := ⟨u_B0, huB_notF⟩
      have huAB_ne : u_A ≠ u_B := fun h => by
        have hv : u_A0 = u_B0 := congrArg Subtype.val h
        rw [hv] at hu_A0_mem
        exact ((hAB_part u_B0).mp hu_A0_mem.1) hu_B0_mem.1
      have hcov_F : ∀ a : {i : Fin 4 // i ∉ F}, a = u_A ∨ a = u_B := by
        intro a
        by_cases haA : a.1 ∈ A
        · left; apply Subtype.ext
          have ha_ne_s : a.1 ≠ s_A := fun h => a.2 (by simp [F, h])
          change a.1 = u_A0
          dsimp only [u_A0]
          have hs_cases : s_A = a₀ ∨ s_A = a₁ := by
            have hm := hs_A; rw [hA_pair] at hm; simpa using hm
          have ha_cases : a.1 = a₀ ∨ a.1 = a₁ := by
            have hm := haA; rw [hA_pair] at hm; simpa using hm
          rcases hs_cases with hs0 | hs1
          · simp only [hs0, ↓reduceIte]
            rcases ha_cases with ha0 | ha1
            · exact False.elim (ha_ne_s (ha0.trans hs0.symm))
            · exact ha1
          · have hne0 : s_A ≠ a₀ := by rw [hs1]; exact ha_ne.symm
            simp only [hne0, ↓reduceIte]
            rcases ha_cases with ha0 | ha1
            · exact ha0
            · exact False.elim (ha_ne_s (ha1.trans hs1.symm))
        · right; apply Subtype.ext
          have haB : a.1 ∈ B := by
            by_contra hnot; exact haA ((hAB_part a.1).mpr hnot)
          have ha_ne_s : a.1 ≠ s_B := fun h => a.2 (by simp [F, h])
          change a.1 = u_B0
          dsimp only [u_B0]
          have hs_cases : s_B = b₀ ∨ s_B = b₁ := by
            have hm := hs_B; rw [hB_pair] at hm; simpa using hm
          have ha_cases : a.1 = b₀ ∨ a.1 = b₁ := by
            have hm := haB; rw [hB_pair] at hm; simpa using hm
          rcases hs_cases with hs0 | hs1
          · simp only [hs0, ↓reduceIte]
            rcases ha_cases with ha0 | ha1
            · exact False.elim (ha_ne_s (ha0.trans hs0.symm))
            · exact ha1
          · have hne0 : s_B ≠ b₀ := by rw [hs1]; exact hb_ne.symm
            simp only [hne0, ↓reduceIte]
            rcases ha_cases with ha0 | ha1
            · exact ha0
            · exact False.elim (ha_ne_s (ha1.trans hs1.symm))
      let b_A : Fin 3 → ℕ := fun k => if k = 0 then 0 else if k = 1 then cM₁ else K₂
      let b_B : Fin 3 → ℕ := fun k => if k = 0 then 0 else if k = 1 then K₁ else cM₂
      let xA : {i : Fin 4 // i ∉ F} → Fin 3 → ℕ := twoAgentPairAlloc u_A b_A b_B
      have hxA_efx : IsTypeCountEFX0 (fun a : {i : Fin 4 // i ∉ F} => w a.1) xA :=
        isTypeCountEFX0_two_agent_equitable_hetero (fun a k => hw_nn a.1 k) huAB_ne hcov_F
          (le_of_lt ((hA_mem u_A0).mp hu_A0_mem.1))
          (le_of_lt ((hB_mem u_B0).mp hu_B0_mem.1)) (m 1) (m 2)
      have hxA_alloc : IsTypeCountAlloc
          (fun k : Fin 3 => m k - if k = 0 then F.card else 0) xA := by
        have ha := isTypeCountAlloc_twoAgentPairAlloc huAB_ne hcov_F
          (b₀ := b_A) (b₁ := b_B) (M₁ := m 1) (M₂ := m 2)
          rfl rfl (by dsimp [b_A, b_B, cM₁, K₁]; omega) (by dsimp [b_A, b_B, cM₂, K₂]; omega)
        intro k; have hk := ha k; fin_cases k <;> simpa [hm0, hF_card] using hk
      refine ⟨extendWithFrozenSingletons F 0 xA,
        isTypeCountAlloc_extendWithFrozenSingletons (by simp [hm0, hF_card]) hxA_alloc,
        isTypeCountEFX0_extendWithFrozenSingletons hw_nn hxA_efx ?_,
        fun i => by
          dsimp [extendWithFrozenSingletons, xA, twoAgentPairAlloc, b_A, b_B]
          split_ifs <;> simp⟩
      intro s hsF a k hxk
      have hhalf : (K₁ : ℤ) * w s 1 + (K₂ : ℤ) * w s 2 < w s 0 := by
        have h1 : 2 * (K₁ : ℤ) ≤ (m 1 : ℤ) := by dsimp [K₁]; omega
        have h2 : 2 * (K₂ : ℤ) ≤ (m 2 : ℤ) := by dsimp [K₂]; omega
        have hm_1 := mul_le_mul_of_nonneg_right h1 (le_of_lt (hpos s 1))
        have hm_2 := mul_le_mul_of_nonneg_right h2 (le_of_lt (hpos s 2))
        linarith [(hnopure s).1, (hnopure s).2]
      have hcM₁_le : (cM₁ : ℤ) - 1 ≤ (K₁ : ℤ) := by dsimp [cM₁, K₁]; omega
      have hcM₂_le : (cM₂ : ℤ) - 1 ≤ (K₂ : ℤ) := by dsimp [cM₂, K₂]; omega
      have hcM₁_upper : (cM₁ : ℤ) ≤ (K₁ : ℤ) + 1 := by dsimp [cM₁, K₁]; omega
      have hcM₂_upper : (cM₂ : ℤ) ≤ (K₂ : ℤ) + 1 := by dsimp [cM₂, K₂]; omega
      have hK₁_sub : ((K₁ - 1 : ℕ) : ℤ) = (K₁ : ℤ) - 1 := by omega
      have hK₂_sub : ((K₂ - 1 : ℕ) : ℤ) = (K₂ : ℤ) - 1 := by omega
      rcases hcov_F a with haA | haB
      · rw [haA] at hxk ⊢
        have hx_eq : xA u_A = b_A := by simp [xA, twoAgentPairAlloc]
        rw [hx_eq] at hxk ⊢
        have hv : typeVal (w s) b_A = (cM₁ : ℤ) * w s 1 + (K₂ : ℤ) * w s 2 := by
          rw [typeVal_fin3]; simp [b_A]
        rw [hv]
        fin_cases k <;> dsimp only at hxk ⊢ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
        · simp [b_A] at hxk
        · have hm := mul_le_mul_of_nonneg_right hcM₁_le (le_of_lt (hpos s 1))
          linarith
        · rcases Finset.mem_insert.mp hsF with rfl | hs2
          · rw [hK₂_sub] at hnoEA
            have hid : ((K₂ : ℤ) - 1) * w s 2 = (K₂ : ℤ) * w s 2 - w s 2 := by ring
            linarith [hnoEA, hid]
          · have hsEq := Finset.mem_singleton.mp hs2; subst hsEq
            have hw12 : w s 1 < w s 2 := (hB_mem s).mp hs_B
            have hm := mul_le_mul_of_nonneg_right hcM₁_upper (le_of_lt (hpos s 1))
            have hid : ((K₁ : ℤ) + 1) * w s 1 = (K₁ : ℤ) * w s 1 + w s 1 := by ring
            linarith [hhalf, hw12, hm, hid]
      · rw [haB] at hxk ⊢
        have hx_eq : xA u_B = b_B := by simp [xA, twoAgentPairAlloc, huAB_ne.symm]
        rw [hx_eq] at hxk ⊢
        have hv : typeVal (w s) b_B = (K₁ : ℤ) * w s 1 + (cM₂ : ℤ) * w s 2 := by
          rw [typeVal_fin3]; simp [b_B]
        rw [hv]
        fin_cases k <;> dsimp only at hxk ⊢ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
        · simp [b_B] at hxk
        · rcases Finset.mem_insert.mp hsF with rfl | hs2
          · have hw21 : w s 2 < w s 1 := (hA_mem s).mp hs_A
            have hm := mul_le_mul_of_nonneg_right hcM₂_upper (le_of_lt (hpos s 2))
            have hid : ((K₂ : ℤ) + 1) * w s 2 = (K₂ : ℤ) * w s 2 + w s 2 := by ring
            linarith [hhalf, hw21, hm, hid]
          · have hsEq := Finset.mem_singleton.mp hs2; subst hsEq
            rw [hK₁_sub] at hnoEB
            have hid : ((K₁ : ℤ) - 1) * w s 1 = (K₁ : ℤ) * w s 1 - w s 1 := by ring
            linarith [hnoEB, hid]
        · have hm := mul_le_mul_of_nonneg_right hcM₂_le (le_of_lt (hpos s 2))
          linarith
    · -- `∀ s_B ∈ B, EB s_B`: reduce to `exists_two_zeros_no_pure_axis_of_all_A_envy` via `1 ↔ 2` swap!
      push Not at hexB
      let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
      have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
      let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
      let m' : Fin 3 → ℕ := fun k => m (sw k)
      have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
      have hnopure' : ∀ i : Fin 4, (m' 1 : ℤ) * w' i 1 < w' i 0 ∧ (m' 2 : ℤ) * w' i 2 < w' i 0 :=
        fun i => ⟨(hnopure i).2, (hnopure i).1⟩
      have hB_mem' : ∀ i : Fin 4, i ∈ B ↔ w' i 2 < w' i 1 := fun i => by simp [B, w', sw]
      have hA_mem' : ∀ i : Fin 4, i ∈ A ↔ w' i 1 < w' i 2 := fun i => by simp [A, w', sw]
      have hBA_part' : ∀ i : Fin 4, i ∈ B ↔ i ∉ A := fun i => by
        rw [hAB_part i]; tauto
      have hallB' : ∀ b ∈ B,
          w' b 0 < ((m' 1 - m' 1 / 2 : ℕ) : ℤ) * w' b 1 + ((m' 2 / 2 - 1 : ℕ) : ℤ) * w' b 2 := by
        intro b hb
        have h := hexB b hb
        dsimp [w', m', sw, cM₂, K₁] at h ⊢
        linarith
      rcases exists_two_zeros_no_pure_axis_of_all_A_envy (m := m') hpos'
        (by simpa [m', sw] using hm0) hm2 hm1 hnopure'
        hB_mem' hA_mem' hBA_part' hB_card hA_card hallB' with ⟨x', hx'_alloc, hx'_efx, hx'_le1⟩
      let x : Fin 4 → Fin 3 → ℕ := fun i k => x' i (sw k)
      have hx_val : ∀ i j : Fin 4, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
        intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', x, sw]; ring
      refine ⟨x, ?_, ?_, fun i => by simpa [x, sw] using hx'_le1 i⟩
      · intro k; have h := hx'_alloc (sw k); fin_cases k <;> simpa [x, m', sw] using h
      · intro i j k hxk
        rw [hx_val i j, hx_val i i]
        simpa [w', hsw_inv k] using hx'_efx i j (sw k) hxk
  · -- `∀ s_A ∈ A, EA s_A`: apply `exists_two_zeros_no_pure_axis_of_all_A_envy` directly!
    push Not at hexA
    exact exists_two_zeros_no_pure_axis_of_all_A_envy hpos hm0 hm1 hm2 hnopure
      hA_mem hB_mem hAB_part hA_card hB_card hexA

end TwoZerosSpillover

end TruthMines.AdditiveEFX
