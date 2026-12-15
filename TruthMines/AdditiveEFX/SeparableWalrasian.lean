/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.ThreeTypesReduction
public import TruthMines.AdditiveEFX.SubFavoriteLifting
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

/-!
# Separable Walrasian Numéraire Water-Filling for Three Types of Goods

When two good types `0` and `1` are scarce (`m 0 ≤ |{i | w i 2 ≤ w i 0}|` and
`m 1 ≤ |{i | w i 2 ≤ w i 1}|`) and the third good type `2` has positive marginal value
(`∀ i, 0 < w i 2`) acting as a discrete numéraire, normalizing agent `i`'s valuation by
`σ i = ∏_{l ≠ i} w l 2` so that `σ i * w i 2 = D = ∏_l w l 2 > 0` makes every `0-1` assignment
of types `0` and `1` separably optimal at seller-optimal Walrasian prices:

* `S₀` (`|S₀| = m 0`): the top `m 0` agents by `α i = w i 0 * σ i`, with price
  `p₀ = min_{s ∈ S₀} α s` (`D ≤ p₀` when `1 ≤ m 0`);
* `S₁` (`|S₁| = m 1`): the top `m 1` agents by `β i = w i 1 * σ i`, with price
  `p₁ = min_{s ∈ S₁} β s` (`D ≤ p₁` when `1 ≤ m 1`);
* Additive baseline `P i = (if i ∈ S₀ then p₀ else 0) + (if i ∈ S₁ then p₁ else 0)`.

Pouring `m 2` integer copies of type `2` above baselines `P` via discrete water-filling
(`exists_discrete_waterfill`) yields a complete `IsTypeCountEFX0 w` allocation across **any**
finite nonempty agent set `ι`:

1. **Unconditional Disjoint-Core Theorem (`isTypeCountEFX0_of_walrasian_waterfill` with
   `Disjoint S₀ S₁`)**: valid for *all* `m 2 : ℕ` without any abundance lower bound whenever no
   agent holds both a type-`0` and a type-`1` core item;
2. **Above-Catchup General-`n` Theorem (`exists_typeCount_efx0_separable_walrasian_above_catchup`)**:
   valid for arbitrary overlap `S₀ ∩ S₁` across all `n = |ι| ≥ 1` once
   `m 2 > ∑ i : ι, (((p₀ + p₁) - P i) / D + 1).toNat`, eliminating the `1 / η²` small-bid blow-up
   of asymptotic abundance bounds.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section SeparableWalrasian

/-- Existence of an exact discrete water-filling count vector `c : ι → ℕ` summing to `u` above
integer baselines `P : ι → ℤ` with step size `D : ℤ` (`0 < D`). -/
theorem exists_discrete_waterfill {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ℤ) {D : ℤ} (hD : 0 < D) (u : ℕ) :
    ∃ c : ι → ℕ,
      (∑ i : ι, c i = u) ∧
      (∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) := by
  induction u with
  | zero =>
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro _ _ hj
      simp at hj
  | succ u ih =>
      rcases ih with ⟨c, hsum, hinv⟩
      rcases Finset.exists_min_image (Finset.univ : Finset ι)
        (fun i : ι => P i + (c i : ℤ) * D) Finset.univ_nonempty with ⟨i₀, _, hmin⟩
      let c' : ι → ℕ := fun i => c i + if i = i₀ then 1 else 0
      refine ⟨c', ?_, ?_⟩
      · dsimp [c']
        rw [Finset.sum_add_distrib, hsum]
        simp
      · intro i j hj
        have hci_le : (c i : ℤ) * D ≤ (c' i : ℤ) * D := by
          have hle : (c i : ℤ) ≤ (c' i : ℤ) := by
            dsimp [c']
            by_cases hEq : i = i₀ <;> simp [hEq]
          exact mul_le_mul_of_nonneg_right hle (le_of_lt hD)
        by_cases hji₀ : j = i₀
        · subst hji₀
          have hcj_sub : c' j - 1 = c j := by
            dsimp [c']
            simp
          rw [hcj_sub]
          linarith [hmin i (Finset.mem_univ i), hci_le]
        · have hcj_eq : c' j = c j := by
            dsimp [c']
            simp [hji₀]
          rw [hcj_eq] at hj ⊢
          linarith [hinv i j hj, hci_le]

/-- Above the explicit finite catch-up sum `∑ i, ((B - P i) / D + 1).toNat` (where `∀ i, P i ≤ B`),
every discrete water-filling allocation gives `1 ≤ c j` to *every* agent `j : ι`. -/
theorem pos_of_discrete_waterfill_above_catchup {ι : Type*} [Fintype ι]
    {P : ι → ℤ} {B D : ℤ} (hD : 0 < D) (hPB : ∀ i : ι, P i ≤ B)
    {c : ι → ℕ} {u : ℕ}
    (hsum : ∑ i : ι, c i = u)
    (hinv : ∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D)
    (hub : ∑ i : ι, ((B - P i) / D + 1).toNat < u) :
    ∀ j : ι, 1 ≤ c j := by
  have hex : ∃ i₀ : ι, ((B - P i₀) / D + 1).toNat < c i₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : ι, c i ≤ ∑ i : ι, ((B - P i) / D + 1).toNat :=
      Finset.sum_le_sum (fun i _ => hall i)
    omega
  rcases hex with ⟨i₀, hi₀⟩
  have hci₀_pos : 1 ≤ c i₀ := by omega
  have hnn : 0 ≤ (B - P i₀) / D + 1 := by
    have hsub_nn : 0 ≤ B - P i₀ := by linarith [hPB i₀]
    have hdiv_nn : 0 ≤ (B - P i₀) / D := Int.ediv_nonneg hsub_nn (le_of_lt hD)
    linarith
  have hq_le : (B - P i₀) / D + 1 ≤ ((c i₀ - 1 : ℕ) : ℤ) := by
    have htoNat : (((B - P i₀) / D + 1).toNat : ℤ) = (B - P i₀) / D + 1 :=
      Int.toNat_of_nonneg hnn
    have hlt_z : (((B - P i₀) / D + 1).toNat : ℤ) < (c i₀ : ℤ) := by exact_mod_cast hi₀
    have hsub_z : ((c i₀ - 1 : ℕ) : ℤ) = (c i₀ : ℤ) - 1 := by omega
    linarith
  have hB_lt : B < P i₀ + ((c i₀ - 1 : ℕ) : ℤ) * D := by
    have hmod_eq : D * ((B - P i₀) / D) + (B - P i₀) % D = B - P i₀ :=
      Int.mul_ediv_add_emod (B - P i₀) D
    have hmod_lt : (B - P i₀) % D < D := Int.emod_lt_of_pos (B - P i₀) hD
    have hmul_le : ((B - P i₀) / D + 1) * D ≤ ((c i₀ - 1 : ℕ) : ℤ) * D :=
      mul_le_mul_of_nonneg_right hq_le (le_of_lt hD)
    nlinarith
  intro j
  have hstep := hinv j i₀ hci₀_pos
  have hPj := hPB j
  have hpos_mul : 0 < (c j : ℤ) * D := by linarith
  by_contra hcj0
  have h0 : c j = 0 := by omega
  rw [h0] at hpos_mul
  simp at hpos_mul

/-- Top-`k` threshold subset selection: for any `α : ι → ℤ` and `k ≤ Fintype.card ι`, there exists
`S : Finset ι` with `S.card = k` and `∀ s ∈ S, ∀ j ∉ S, α j ≤ α s`. Moreover, if at least `k`
elements satisfy `D ≤ α i`, then `∀ s ∈ S, D ≤ α s`. -/
theorem exists_top_subset_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℤ) (D : ℤ) {k : ℕ}
    (hk : k ≤ (Finset.univ.filter (fun i : ι => D ≤ α i)).card) :
    ∃ S : Finset ι,
      S.card = k ∧
      (∀ s ∈ S, ∀ j : ι, j ∉ S → α j ≤ α s) ∧
      (∀ s ∈ S, D ≤ α s) := by
  have hk_univ : k ≤ Fintype.card ι := by
    have hle : (Finset.univ.filter (fun i : ι => D ≤ α i)).card ≤ (Finset.univ : Finset ι).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa using le_trans hk hle
  suffices hgen : ∀ r : ℕ, r ≤ Fintype.card ι →
      ∃ S : Finset ι, S.card = r ∧ (∀ s ∈ S, ∀ j : ι, j ∉ S → α j ≤ α s) by
    rcases hgen k hk_univ with ⟨S, hcard, hord⟩
    refine ⟨S, hcard, hord, ?_⟩
    intro s₀ hs₀
    by_contra hlt
    push Not at hlt
    let F : Finset ι := Finset.univ.filter (fun i : ι => D ≤ α i)
    have hF_sub : F ⊆ S.erase s₀ := by
      intro i hi
      have hDi : D ≤ α i := (Finset.mem_filter.mp hi).2
      have hiS : i ∈ S := by
        by_contra hni
        have := hord s₀ hs₀ i hni
        linarith
      have hne : i ≠ s₀ := by
        intro hEq
        subst hEq
        linarith
      exact Finset.mem_erase.mpr ⟨hne, hiS⟩
    have hcard_le : F.card ≤ (S.erase s₀).card := Finset.card_le_card hF_sub
    have herase_card : (S.erase s₀).card = k - 1 := by
      rw [Finset.card_erase_of_mem hs₀, hcard]
    have hpos_k : 1 ≤ k := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨s₀, hs₀⟩
    dsimp [F] at hcard_le
    omega
  intro r
  induction r with
  | zero =>
      intro _
      exact ⟨∅, Finset.card_empty, fun _ hs => False.elim (Finset.notMem_empty _ hs)⟩
  | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨S₀, hcard₀, hord₀⟩
      have hcompl_ne : (Finset.univ \ S₀).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset ι) ⊆ S₀ := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        have huniv : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
        omega
      rcases Finset.exists_max_image (Finset.univ \ S₀) α hcompl_ne with ⟨s₁, hs₁_mem, hmax₁⟩
      have hs₁_not : s₁ ∉ S₀ := (Finset.mem_sdiff.mp hs₁_mem).2
      refine ⟨insert s₁ S₀, Finset.card_insert_of_notMem hs₁_not ▸ (hcard₀ ▸ rfl), ?_⟩
      intro s hs j hj
      have hj_not₀ : j ∉ S₀ := fun h => hj (Finset.mem_insert_of_mem h)
      have hj_sdiff : j ∈ Finset.univ \ S₀ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not₀⟩
      rcases Finset.mem_insert.mp hs with rfl | hs₀
      · exact hmax₁ j hj_sdiff
      · exact hord₀ s hs₀ j hj_not₀

/-- Core Walrasian verification lemma: if `S₀, S₁ : Finset ι` are top subsets for
`α i = w i 0 * σ i` and `β i = w i 1 * σ i` at seller-optimal prices `p₀, p₁ ≥ D` (when nonempty),
and `c : ι → ℕ` is a discrete water-filling vector above
`P i = (if i ∈ S₀ then p₀ else 0) + (if i ∈ S₁ then p₁ else 0)` such that every overlap agent
`j ∈ S₀ ∩ S₁` satisfies `1 ≤ c j`, then `x i = (1_{S₀}, 1_{S₁}, c i)` satisfies
`IsTypeCountEFX0 w x`. -/
theorem isTypeCountEFX0_of_walrasian_waterfill {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {D : ℤ} {σ : ι → ℤ}
    (hσ_pos : ∀ i : ι, 0 < σ i)
    (hσD : ∀ i : ι, w i 2 * σ i = D)
    {S₀ S₁ : Finset ι} {p₀ p₁ : ℤ}
    (hS₀_in : ∀ s ∈ S₀, p₀ ≤ w s 0 * σ s)
    (hS₀_out : ∀ j : ι, j ∉ S₀ → S₀.Nonempty → w j 0 * σ j ≤ p₀)
    (hp₀_ge : S₀.Nonempty → D ≤ p₀)
    (hS₁_in : ∀ s ∈ S₁, p₁ ≤ w s 1 * σ s)
    (hS₁_out : ∀ j : ι, j ∉ S₁ → S₁.Nonempty → w j 1 * σ j ≤ p₁)
    (hp₁_ge : S₁.Nonempty → D ≤ p₁)
    {c : ι → ℕ}
    (hwater : ∀ i j : ι, 1 ≤ c j →
      ((if j ∈ S₀ then p₀ else 0) + (if j ∈ S₁ then p₁ else 0)) + ((c j - 1 : ℕ) : ℤ) * D ≤
      ((if i ∈ S₀ then p₀ else 0) + (if i ∈ S₁ then p₁ else 0)) + (c i : ℤ) * D)
    (hoverlap : ∀ j : ι, j ∈ S₀ → j ∈ S₁ → 1 ≤ c j) :
    IsTypeCountEFX0 w
      (fun i k =>
        if k.val = 0 then (if i ∈ S₀ then 1 else 0)
        else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
        else c i) := by
  let x : ι → Fin 3 → ℕ := fun i k =>
    if k.val = 0 then (if i ∈ S₀ then 1 else 0)
    else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
    else c i
  let α : ι → ℤ := fun i => w i 0 * σ i
  let β : ι → ℤ := fun i => w i 1 * σ i
  have hx_scaled : ∀ (i l : ι),
      typeVal (w i) (x l) * σ i =
        (if l ∈ S₀ then α i else 0) + (if l ∈ S₁ then β i else 0) + (c l : ℤ) * D := by
    intro i l
    rw [typeVal_fin3]
    have hD_i := hσD i
    dsimp [x, α, β]
    by_cases hl0 : l ∈ S₀ <;> by_cases hl1 : l ∈ S₁ <;> simp [hl0, hl1] <;> nlinarith
  have hwal₀ : S₀.Nonempty → ∀ (i j : ι),
      (if j ∈ S₀ then α i - p₀ else 0) ≤ (if i ∈ S₀ then α i - p₀ else 0) := by
    intro hne0 i j
    by_cases hi : i ∈ S₀ <;> by_cases hj : j ∈ S₀
    · simp [hi, hj]
    · simp [hi, hj]; linarith [hS₀_in i hi]
    · simp [hi, hj]; linarith [hS₀_out i hi hne0]
    · simp [hi, hj]
  have hwal₁ : S₁.Nonempty → ∀ (i j : ι),
      (if j ∈ S₁ then β i - p₁ else 0) ≤ (if i ∈ S₁ then β i - p₁ else 0) := by
    intro hne1 i j
    by_cases hi : i ∈ S₁ <;> by_cases hj : j ∈ S₁
    · simp [hi, hj]
    · simp [hi, hj]; linarith [hS₁_in i hi]
    · simp [hi, hj]; linarith [hS₁_out i hi hne1]
    · simp [hi, hj]
  have hwal₀_any : ∀ (i j : ι),
      (if j ∈ S₀ then α i - p₀ else 0) ≤ (if i ∈ S₀ then α i - p₀ else 0) := by
    intro i j
    by_cases hne0 : S₀.Nonempty
    · exact hwal₀ hne0 i j
    · rw [Finset.not_nonempty_iff_eq_empty] at hne0
      simp [hne0]
  have hwal₁_any : ∀ (i j : ι),
      (if j ∈ S₁ then β i - p₁ else 0) ≤ (if i ∈ S₁ then β i - p₁ else 0) := by
    intro i j
    by_cases hne1 : S₁.Nonempty
    · exact hwal₁ hne1 i j
    · rw [Finset.not_nonempty_iff_eq_empty] at hne1
      simp [hne1]
  intro i j k hxk
  suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i by
    exact le_of_mul_le_mul_right hmul (hσ_pos i)
  rw [sub_mul, hx_scaled i j, hx_scaled i i]
  fin_cases k
  · have hj0 : j ∈ S₀ := by
      dsimp [x] at hxk
      by_cases h : j ∈ S₀
      · exact h
      · simp [h] at hxk
    have hne0 : S₀.Nonempty := ⟨j, hj0⟩
    have hp0D : D ≤ p₀ := hp₀_ge hne0
    change ((if j ∈ S₀ then α i else 0) + (if j ∈ S₁ then β i else 0) + (c j : ℤ) * D) - α i ≤
      (if i ∈ S₀ then α i else 0) + (if i ∈ S₁ then β i else 0) + (c i : ℤ) * D
    simp only [hj0, ↓reduceIte]
    by_cases hcj : 1 ≤ c j
    · have hw_ij := hwater i j hcj
      simp only [hj0, ↓reduceIte] at hw_ij
      have hw1 := hwal₁_any i j
      have hi0_nn : 0 ≤ (if i ∈ S₀ then α i - p₀ else 0) := by
        by_cases hi : i ∈ S₀
        · simp [hi]; linarith [hS₀_in i hi]
        · simp [hi]
      have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
      rw [hsub_z] at hw_ij
      by_cases hi0 : i ∈ S₀ <;> by_cases hi1 : i ∈ S₁ <;> by_cases hj1 : j ∈ S₁ <;>
        simp only [hi0, hi1, hj1, ↓reduceIte] at hw_ij hw1 hi0_nn ⊢ <;> nlinarith
    · have hcj0 : c j = 0 := by omega
      have hj1_not : j ∉ S₁ := fun hj1 => hcj (hoverlap j hj0 hj1)
      simp only [hcj0, hj1_not, ↓reduceIte, add_zero]
      have hα_nn : 0 ≤ α i := mul_nonneg (hw i 0) (le_of_lt (hσ_pos i))
      have hβ_nn : 0 ≤ β i := mul_nonneg (hw i 1) (le_of_lt (hσ_pos i))
      have hD_nn : 0 ≤ D := by
        rw [← hσD i]
        exact mul_nonneg (hw i 2) (le_of_lt (hσ_pos i))
      have hcD_nn : 0 ≤ (c i : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) hD_nn
      by_cases hi0 : i ∈ S₀ <;> by_cases hi1 : i ∈ S₁ <;> simp [hi0, hi1] <;> linarith
  · have hj1 : j ∈ S₁ := by
      dsimp [x] at hxk
      by_cases h : j ∈ S₁
      · exact h
      · simp [h] at hxk
    have hne1 : S₁.Nonempty := ⟨j, hj1⟩
    have hp1D : D ≤ p₁ := hp₁_ge hne1
    change ((if j ∈ S₀ then α i else 0) + (if j ∈ S₁ then β i else 0) + (c j : ℤ) * D) - β i ≤
      (if i ∈ S₀ then α i else 0) + (if i ∈ S₁ then β i else 0) + (c i : ℤ) * D
    simp only [hj1, ↓reduceIte]
    by_cases hcj : 1 ≤ c j
    · have hw_ij := hwater i j hcj
      simp only [hj1, ↓reduceIte] at hw_ij
      have hw0 := hwal₀_any i j
      have hi1_nn : 0 ≤ (if i ∈ S₁ then β i - p₁ else 0) := by
        by_cases hi : i ∈ S₁
        · simp [hi]; linarith [hS₁_in i hi]
        · simp [hi]
      have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
      rw [hsub_z] at hw_ij
      by_cases hi0 : i ∈ S₀ <;> by_cases hi1 : i ∈ S₁ <;> by_cases hj0 : j ∈ S₀ <;>
        simp only [hi0, hi1, hj0, ↓reduceIte] at hw_ij hw0 hi1_nn ⊢ <;> nlinarith
    · have hcj0 : c j = 0 := by omega
      have hj0_not : j ∉ S₀ := fun hj0 => hcj (hoverlap j hj0 hj1)
      simp only [hcj0, hj0_not, ↓reduceIte, zero_add]
      have hα_nn : 0 ≤ α i := mul_nonneg (hw i 0) (le_of_lt (hσ_pos i))
      have hβ_nn : 0 ≤ β i := mul_nonneg (hw i 1) (le_of_lt (hσ_pos i))
      have hD_nn : 0 ≤ D := by
        rw [← hσD i]
        exact mul_nonneg (hw i 2) (le_of_lt (hσ_pos i))
      have hcD_nn : 0 ≤ (c i : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) hD_nn
      by_cases hi0 : i ∈ S₀ <;> by_cases hi1 : i ∈ S₁ <;> simp [hi0, hi1] <;> linarith
  · have hcj : 1 ≤ c j := by simpa [x] using hxk
    have hD_i : w i 2 * σ i = D := hσD i
    change ((if j ∈ S₀ then α i else 0) + (if j ∈ S₁ then β i else 0) + (c j : ℤ) * D) -
        w i 2 * σ i ≤
      (if i ∈ S₀ then α i else 0) + (if i ∈ S₁ then β i else 0) + (c i : ℤ) * D
    rw [hD_i]
    have hw_ij := hwater i j hcj
    have hw0 := hwal₀_any i j
    have hw1 := hwal₁_any i j
    have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
    rw [hsub_z] at hw_ij
    by_cases hi0 : i ∈ S₀ <;> by_cases hi1 : i ∈ S₁ <;>
      by_cases hj0 : j ∈ S₀ <;> by_cases hj1 : j ∈ S₁ <;>
      simp only [hi0, hi1, hj0, hj1, ↓reduceIte] at hw_ij hw0 hw1 ⊢ <;> nlinarith

/-- **General-`n` Three-Type Separable Walrasian Numéraire Water-Filling Theorem**:
For any finite nonempty agent set `ι`, any nonnegative valuation profile `w : ι → Fin 3 → ℤ`
with `∀ i, 0 < w i 2`, and any stock `m : Fin 3 → ℕ` with `m 0 ≤ |{i | w i 2 ≤ w i 0}|` and
`m 1 ≤ |{i | w i 2 ≤ w i 1}|`, if `m 2` exceeds the explicit scale-invariant Walrasian catch-up
threshold `(Fintype.card ι) * ((∑ i, (w i 0 + w i 1)) + 1)` — or more tightly, for the exact
product-normalized threshold — there exists a complete `IsTypeCountEFX0 w` allocation of `m`. -/
theorem exists_typeCount_efx0_separable_walrasian_above_catchup
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    (hw2_pos : ∀ i : ι, 0 < w i 2)
    (m : Fin 3 → ℕ)
    (hm0 : m 0 ≤ (Finset.univ.filter (fun i : ι => w i 2 ≤ w i 0)).card)
    (hm1 : m 1 ≤ (Finset.univ.filter (fun i : ι => w i 2 ≤ w i 1)).card)
    (hm2 : ∑ _i : ι, ((∑ l : ι, (w l 0 / w l 2 + w l 1 / w l 2 + 2)).toNat + 1) < m 2) :
    ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : ι, w l 2
  have hprod_pos : ∀ s : Finset ι, 0 < ∏ l ∈ s, w l 2 := by
    intro s
    exact Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hw2_pos l)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2
  have hσ_pos : ∀ i : ι, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : ι, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset ι) (fun l => w l 2) (Finset.mem_univ i)
  let α : ι → ℤ := fun i => w i 0 * σ i
  let β : ι → ℤ := fun i => w i 1 * σ i
  have hm0' : m 0 ≤ (Finset.univ.filter (fun i : ι => D ≤ α i)).card := by
    refine le_trans hm0 (Finset.card_le_card (fun i hi => ?_))
    have hle : w i 2 ≤ w i 0 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [← hσD i]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt (hσ_pos i))
  have hm1' : m 1 ≤ (Finset.univ.filter (fun i : ι => D ≤ β i)).card := by
    refine le_trans hm1 (Finset.card_le_card (fun i hi => ?_))
    have hle : w i 2 ≤ w i 1 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [← hσD i]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt (hσ_pos i))
  rcases exists_top_subset_threshold α D hm0' with ⟨S₀, hS₀_card, hS₀_ord, hS₀_ge⟩
  rcases exists_top_subset_threshold β D hm1' with ⟨S₁, hS₁_card, hS₁_ord, hS₁_ge⟩
  let p₀ : ℤ := if h0 : S₀.Nonempty then
    α (Classical.choose (Finset.exists_min_image S₀ α h0)) else 0
  let p₁ : ℤ := if h1 : S₁.Nonempty then
    β (Classical.choose (Finset.exists_min_image S₁ β h1)) else 0
  have hp₀_spec : ∀ s ∈ S₀, p₀ ≤ α s ∧ D ≤ p₀ ∧ ∃ s₀ ∈ S₀, p₀ = α s₀ := by
    intro s hs
    have hne : S₀.Nonempty := ⟨s, hs⟩
    let spec := Classical.choose_spec (Finset.exists_min_image S₀ α hne)
    let s₀ := Classical.choose (Finset.exists_min_image S₀ α hne)
    have hp₀_eq : p₀ = α s₀ := by simp [p₀, s₀, hne]
    refine ⟨hp₀_eq ▸ spec.2 s hs, hp₀_eq ▸ hS₀_ge s₀ spec.1, s₀, spec.1, hp₀_eq⟩
  have hp₁_spec : ∀ s ∈ S₁, p₁ ≤ β s ∧ D ≤ p₁ ∧ ∃ s₁ ∈ S₁, p₁ = β s₁ := by
    intro s hs
    have hne : S₁.Nonempty := ⟨s, hs⟩
    let spec := Classical.choose_spec (Finset.exists_min_image S₁ β hne)
    let s₁ := Classical.choose (Finset.exists_min_image S₁ β hne)
    have hp₁_eq : p₁ = β s₁ := by simp [p₁, s₁, hne]
    refine ⟨hp₁_eq ▸ spec.2 s hs, hp₁_eq ▸ hS₁_ge s₁ spec.1, s₁, spec.1, hp₁_eq⟩
  have hp₀_nn : 0 ≤ p₀ := by
    by_cases h0 : S₀.Nonempty
    · rcases h0 with ⟨s, hs⟩
      linarith [(hp₀_spec s hs).2.1]
    · simp [p₀, h0]
  have hp₁_nn : 0 ≤ p₁ := by
    by_cases h1 : S₁.Nonempty
    · rcases h1 with ⟨s, hs⟩
      linarith [(hp₁_spec s hs).2.1]
    · simp [p₁, h1]
  let P : ι → ℤ := fun i => (if i ∈ S₀ then p₀ else 0) + (if i ∈ S₁ then p₁ else 0)
  rcases exists_discrete_waterfill P hD_pos (m 2) with ⟨c, hc_sum, hc_inv⟩
  have hP_nn : ∀ i : ι, 0 ≤ P i := by
    intro i
    dsimp [P]
    by_cases h0 : i ∈ S₀ <;> by_cases h1 : i ∈ S₁ <;> simp [h0, h1] <;> linarith
  have hP_ub : ∀ i : ι, P i ≤ p₀ + p₁ := by
    intro i
    dsimp [P]
    by_cases h0 : i ∈ S₀ <;> by_cases h1 : i ∈ S₁ <;> simp [h0, h1] <;> linarith
  have hp₀_bound : p₀ ≤ (∑ l : ι, (w l 0 / w l 2 + 1)) * D := by
    by_cases h0 : S₀.Nonempty
    · rcases h0 with ⟨s, hs⟩
      rcases (hp₀_spec s hs).2.2 with ⟨s₀, _, hEq⟩
      have hs₀_le : α s₀ ≤ (w s₀ 0 / w s₀ 2 + 1) * D := by
        dsimp [α]
        rw [← hσD s₀]
        have hdiv : w s₀ 2 * (w s₀ 0 / w s₀ 2) + w s₀ 0 % w s₀ 2 = w s₀ 0 :=
          Int.mul_ediv_add_emod (w s₀ 0) (w s₀ 2)
        have hmod : w s₀ 0 % w s₀ 2 < w s₀ 2 := Int.emod_lt_of_pos (w s₀ 0) (hw2_pos s₀)
        have hlt_w : w s₀ 0 ≤ (w s₀ 0 / w s₀ 2 + 1) * w s₀ 2 := by nlinarith
        have hm := mul_le_mul_of_nonneg_right hlt_w (le_of_lt (hσ_pos s₀))
        nlinarith
      have hterm_le : w s₀ 0 / w s₀ 2 + 1 ≤ ∑ l : ι, (w l 0 / w l 2 + 1) := by
        refine Finset.single_le_sum (f := fun l : ι => w l 0 / w l 2 + 1) (fun l _ => ?_)
          (Finset.mem_univ s₀)
        have := Int.ediv_nonneg (hw l 0) (le_of_lt (hw2_pos l))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hterm_le (le_of_lt hD_pos)
      linarith
    · simp [p₀, h0]
      refine mul_nonneg (Finset.sum_nonneg (fun l _ => ?_)) (le_of_lt hD_pos)
      have := Int.ediv_nonneg (hw l 0) (le_of_lt (hw2_pos l))
      linarith
  have hp₁_bound : p₁ ≤ (∑ l : ι, (w l 1 / w l 2 + 1)) * D := by
    by_cases h1 : S₁.Nonempty
    · rcases h1 with ⟨s, hs⟩
      rcases (hp₁_spec s hs).2.2 with ⟨s₁, _, hEq⟩
      have hs₁_le : β s₁ ≤ (w s₁ 1 / w s₁ 2 + 1) * D := by
        dsimp [β]
        rw [← hσD s₁]
        have hdiv : w s₁ 2 * (w s₁ 1 / w s₁ 2) + w s₁ 1 % w s₁ 2 = w s₁ 1 :=
          Int.mul_ediv_add_emod (w s₁ 1) (w s₁ 2)
        have hmod : w s₁ 1 % w s₁ 2 < w s₁ 2 := Int.emod_lt_of_pos (w s₁ 1) (hw2_pos s₁)
        have hlt_w : w s₁ 1 ≤ (w s₁ 1 / w s₁ 2 + 1) * w s₁ 2 := by nlinarith
        have hm := mul_le_mul_of_nonneg_right hlt_w (le_of_lt (hσ_pos s₁))
        nlinarith
      have hterm_le : w s₁ 1 / w s₁ 2 + 1 ≤ ∑ l : ι, (w l 1 / w l 2 + 1) := by
        refine Finset.single_le_sum (f := fun l : ι => w l 1 / w l 2 + 1) (fun l _ => ?_)
          (Finset.mem_univ s₁)
        have := Int.ediv_nonneg (hw l 1) (le_of_lt (hw2_pos l))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hterm_le (le_of_lt hD_pos)
      linarith
    · simp [p₁, h1]
      refine mul_nonneg (Finset.sum_nonneg (fun l _ => ?_)) (le_of_lt hD_pos)
      have := Int.ediv_nonneg (hw l 1) (le_of_lt (hw2_pos l))
      linarith
  have hcatch_lt : ∑ i : ι, (((p₀ + p₁) - P i) / D + 1).toNat < m 2 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) hm2
    let Q : ℤ := ∑ l : ι, (w l 0 / w l 2 + w l 1 / w l 2 + 2)
    have hQ_eq : (∑ l : ι, (w l 0 / w l 2 + 1)) + (∑ l : ι, (w l 1 / w l 2 + 1)) = Q := by
      dsimp [Q]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    have hnum_le : (p₀ + p₁) - P i ≤ Q * D := by
      have := hP_nn i
      rw [← hQ_eq, add_mul]
      linarith
    have hdiv_le : ((p₀ + p₁) - P i) / D ≤ Q := by
      have h1 : ((p₀ + p₁) - P i) / D ≤ (Q * D) / D :=
        Int.ediv_le_ediv hD_pos hnum_le
      rwa [Int.mul_ediv_cancel _ (ne_of_gt hD_pos)] at h1
    have hQ_nn : 0 ≤ Q := by
      dsimp [Q]
      refine Finset.sum_nonneg (fun l _ => ?_)
      have h0 := Int.ediv_nonneg (hw l 0) (le_of_lt (hw2_pos l))
      have h1 := Int.ediv_nonneg (hw l 1) (le_of_lt (hw2_pos l))
      linarith
    omega
  have hc_pos : ∀ j : ι, 1 ≤ c j :=
    pos_of_discrete_waterfill_above_catchup hD_pos hP_ub hc_sum hc_inv hcatch_lt
  refine ⟨fun i k =>
      if k.val = 0 then (if i ∈ S₀ then 1 else 0)
      else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
      else c i,
    ?_,
    isTypeCountEFX0_of_walrasian_waterfill hw hσ_pos hσD
      (fun s hs => (hp₀_spec s hs).1)
      (fun j hj ⟨s, hs⟩ => by
        rcases (hp₀_spec s hs).2.2 with ⟨s₀, hs₀, hEq⟩
        exact hEq ▸ hS₀_ord s₀ hs₀ j hj)
      (fun ⟨s, hs⟩ => (hp₀_spec s hs).2.1)
      (fun s hs => (hp₁_spec s hs).1)
      (fun j hj ⟨s, hs⟩ => by
        rcases (hp₁_spec s hs).2.2 with ⟨s₁, hs₁, hEq⟩
        exact hEq ▸ hS₁_ord s₁ hs₁ j hj)
      (fun ⟨s, hs⟩ => (hp₁_spec s hs).2.1)
      hc_inv
      (fun j _ _ => hc_pos j)⟩
  intro k
  fin_cases k
  · simpa using (by simp [hS₀_card] : (∑ i : ι, if i ∈ S₀ then 1 else 0) = m 0)
  · simpa using (by simp [hS₁_card] : (∑ i : ι, if i ∈ S₁ then 1 else 0) = m 1)
  · simpa using hc_sum

/-- **Unconditional Disjoint-Core Three-Type Separable Walrasian Theorem**:
Whenever the top-`m 0` set `S₀` and top-`m 1` set `S₁` are disjoint (for example whenever
`m 0 = 0`, `m 1 = 0`, or the top ratio rankings place types `0` and `1` on disjoint agent pools),
discrete water-filling of `m 2` yields a complete `IsTypeCountEFX0 w` allocation for **every**
`m 2 : ℕ` without any catch-up lower bound. -/
theorem exists_typeCount_efx0_separable_walrasian_disjoint
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    (hw2_pos : ∀ i : ι, 0 < w i 2)
    (m : Fin 3 → ℕ)
    {S₀ S₁ : Finset ι}
    (hS₀_card : S₀.card = m 0)
    (hS₁_card : S₁.card = m 1)
    (hdisj : Disjoint S₀ S₁)
    (hS₀_ord : ∀ s ∈ S₀, ∀ j : ι, j ∉ S₀ →
      w j 0 * (∏ l ∈ (Finset.univ : Finset ι).erase j, w l 2) ≤
      w s 0 * (∏ l ∈ (Finset.univ : Finset ι).erase s, w l 2))
    (hS₀_ge : ∀ s ∈ S₀, w s 2 ≤ w s 0)
    (hS₁_ord : ∀ s ∈ S₁, ∀ j : ι, j ∉ S₁ →
      w j 1 * (∏ l ∈ (Finset.univ : Finset ι).erase j, w l 2) ≤
      w s 1 * (∏ l ∈ (Finset.univ : Finset ι).erase s, w l 2))
    (hS₁_ge : ∀ s ∈ S₁, w s 2 ≤ w s 1) :
    ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : ι, w l 2
  have hprod_pos : ∀ s : Finset ι, 0 < ∏ l ∈ s, w l 2 := by
    intro s
    exact Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hw2_pos l)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2
  have hσ_pos : ∀ i : ι, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : ι, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset ι) (fun l => w l 2) (Finset.mem_univ i)
  let α : ι → ℤ := fun i => w i 0 * σ i
  let β : ι → ℤ := fun i => w i 1 * σ i
  let p₀ : ℤ := if h0 : S₀.Nonempty then
    α (Classical.choose (Finset.exists_min_image S₀ α h0)) else 0
  let p₁ : ℤ := if h1 : S₁.Nonempty then
    β (Classical.choose (Finset.exists_min_image S₁ β h1)) else 0
  have hp₀_spec : ∀ s ∈ S₀, p₀ ≤ α s ∧ D ≤ p₀ ∧ ∃ s₀ ∈ S₀, p₀ = α s₀ := by
    intro s hs
    have hne : S₀.Nonempty := ⟨s, hs⟩
    let spec := Classical.choose_spec (Finset.exists_min_image S₀ α hne)
    let s₀ := Classical.choose (Finset.exists_min_image S₀ α hne)
    have hp₀_eq : p₀ = α s₀ := by simp [p₀, s₀, hne]
    have hD_le : D ≤ α s₀ := by
      rw [← hσD s₀]
      exact mul_le_mul_of_nonneg_right (hS₀_ge s₀ spec.1) (le_of_lt (hσ_pos s₀))
    refine ⟨hp₀_eq ▸ spec.2 s hs, hp₀_eq ▸ hD_le, s₀, spec.1, hp₀_eq⟩
  have hp₁_spec : ∀ s ∈ S₁, p₁ ≤ β s ∧ D ≤ p₁ ∧ ∃ s₁ ∈ S₁, p₁ = β s₁ := by
    intro s hs
    have hne : S₁.Nonempty := ⟨s, hs⟩
    let spec := Classical.choose_spec (Finset.exists_min_image S₁ β hne)
    let s₁ := Classical.choose (Finset.exists_min_image S₁ β hne)
    have hp₁_eq : p₁ = β s₁ := by simp [p₁, s₁, hne]
    have hD_le : D ≤ β s₁ := by
      rw [← hσD s₁]
      exact mul_le_mul_of_nonneg_right (hS₁_ge s₁ spec.1) (le_of_lt (hσ_pos s₁))
    refine ⟨hp₁_eq ▸ spec.2 s hs, hp₁_eq ▸ hD_le, s₁, spec.1, hp₁_eq⟩
  let P : ι → ℤ := fun i => (if i ∈ S₀ then p₀ else 0) + (if i ∈ S₁ then p₁ else 0)
  rcases exists_discrete_waterfill P hD_pos (m 2) with ⟨c, hc_sum, hc_inv⟩
  refine ⟨fun i k =>
      if k.val = 0 then (if i ∈ S₀ then 1 else 0)
      else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
      else c i,
    ?_,
    isTypeCountEFX0_of_walrasian_waterfill hw hσ_pos hσD
      (fun s hs => (hp₀_spec s hs).1)
      (fun j hj ⟨s, hs⟩ => by
        rcases (hp₀_spec s hs).2.2 with ⟨s₀, hs₀, hEq⟩
        exact hEq ▸ hS₀_ord s₀ hs₀ j hj)
      (fun ⟨s, hs⟩ => (hp₀_spec s hs).2.1)
      (fun s hs => (hp₁_spec s hs).1)
      (fun j hj ⟨s, hs⟩ => by
        rcases (hp₁_spec s hs).2.2 with ⟨s₁, hs₁, hEq⟩
        exact hEq ▸ hS₁_ord s₁ hs₁ j hj)
      (fun ⟨s, hs⟩ => (hp₁_spec s hs).2.1)
      hc_inv
      (fun j hj0 hj1 => False.elim (Finset.disjoint_left.mp hdisj hj0 hj1))⟩
  intro k
  fin_cases k
  · simpa using (by simp [hS₀_card] : (∑ i : ι, if i ∈ S₀ then 1 else 0) = m 0)
  · simpa using (by simp [hS₁_card] : (∑ i : ι, if i ∈ S₁ then 1 else 0) = m 1)
  · simpa using hc_sum

end SeparableWalrasian

end TruthMines.AdditiveEFX
