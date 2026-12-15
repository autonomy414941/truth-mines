/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SeparableWalrasian
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Shapley–Shubik Unit-Demand Disjoint Walrasian Equilibrium and Residual Capacity Bounds

When the top-`m 0` ratio set for type `0` and the top-`m 1` ratio set for type `1` overlap
(`S₀ ∩ S₁ ≠ ∅`) while `m 2` lies below the multi-item Walrasian catch-up threshold, assigning
both types `0` and `1` to an overlapping agent can violate `EFX₀` (for example on `m = (1, 1, N)`
with rows `(N + 4, N + 3, 1)`, `(N + 2, N + 1, 1)`, `(1, 3, 2)`, `(2, 1, 3)` for `N ≥ 5`).

This module resolves disjoint-core allocation via closed-form Shapley–Shubik unit-demand Walrasian
equilibrium prices on maximum-weight disjoint assignments `(S₀, S₁)` (`S₀ ∩ S₁ = ∅`,
`m 0 + m 1 ≤ n`):

1. **Closed-Form Two-Type Unit-Demand Walrasian Equilibrium (`exists_shapley_shubik_disjoint_prices`)**:
   Maximizing `∑ s ∈ S₀, α s + ∑ t ∈ S₁, β t` over disjoint subsets `S₀, S₁` of sizes `m 0, m 1`
   (`m 0 + m 1 ≤ |ι|`) and setting seller-optimal prices `p₀ = min(A₀, B₁ + U)`,
   `p₁ = min(B₁, A₀ - L)` yields an exact unit-demand Walrasian equilibrium with nonnegative net
   buyer surpluses `0 ≤ v₀(i, i) - P i`.
2. **Disjoint Unit-Demand Walrasian Water-Filling (`exists_typeCount_efx0_disjoint_walrasian`)**:
   Pouring any number `m 2 : ℕ` of copies of numéraire type `2` above `P i` via discrete
   water-filling yields a complete `IsTypeCountEFX0 w` allocation whenever `D ≤ p₀` (if `m 0 ≥ 1`)
   and `D ≤ p₁` (if `m 1 ≥ 1`).
3. **Four-Agent `max_worst ≤ 2` Disjoint Residual Capacity Bound (`scarce_fav_disjoint_capacity_le_four`)**:
   For four agents with strict preferences, `1 ≤ m 0 < |N₀|`, `u₁ < |{i | w i 2 < w i 1}|`, and at
   most two agents ranking any single type `#3` worst, `m 0 + u₁ ≤ 4` always holds.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section DisjointWalrasian

/-- Helper: if `S₀, S₁` are disjoint, `s ∈ S₀`, and `e ∉ S₀ ∪ S₁`, then `(insert e (S₀.erase s), S₁)`
has cardinalities `(S₀.card, S₁.card)` and remains disjoint. -/
private theorem swap_empty_left_mem {ι : Type*} [DecidableEq ι]
    {S₀ S₁ : Finset ι} (hdisj : Disjoint S₀ S₁)
    {s e : ι} (hs : s ∈ S₀) (he0 : e ∉ S₀) (he1 : e ∉ S₁) :
    (insert e (S₀.erase s)).card = S₀.card ∧
      Disjoint (insert e (S₀.erase s)) S₁ ∧
      ∀ f : ι → ℤ, (∑ x ∈ insert e (S₀.erase s), f x) = (∑ x ∈ S₀, f x) - f s + f e := by
  have he_not_er : e ∉ S₀.erase s := fun h => he0 (Finset.mem_of_mem_erase h)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem he_not_er, Finset.card_erase_of_mem hs]
    have hpos : 1 ≤ S₀.card := Finset.one_le_card.mpr ⟨s, hs⟩
    omega
  · rw [Finset.disjoint_insert_left]
    exact ⟨he1, Disjoint.mono_left (Finset.erase_subset s S₀) hdisj⟩
  · intro f
    rw [Finset.sum_insert he_not_er]
    have hadd := Finset.add_sum_erase S₀ f hs
    linarith

/-- Helper: swapping `s ∈ S₀` and `t ∈ S₁` across disjoint sets `(S₀, S₁)` preserves both
cardinalities and disjointness. -/
private theorem swap_across_mem {ι : Type*} [DecidableEq ι]
    {S₀ S₁ : Finset ι} (hdisj : Disjoint S₀ S₁)
    {s t : ι} (hs : s ∈ S₀) (ht : t ∈ S₁) :
    (insert t (S₀.erase s)).card = S₀.card ∧
      (insert s (S₁.erase t)).card = S₁.card ∧
      Disjoint (insert t (S₀.erase s)) (insert s (S₁.erase t)) ∧
      (∀ f : ι → ℤ, (∑ x ∈ insert t (S₀.erase s), f x) = (∑ x ∈ S₀, f x) - f s + f t) ∧
      (∀ g : ι → ℤ, (∑ x ∈ insert s (S₁.erase t), g x) = (∑ x ∈ S₁, g x) - g t + g s) := by
  have ht_not0 : t ∉ S₀ := Finset.disjoint_right.mp hdisj ht
  have hs_not1 : s ∉ S₁ := Finset.disjoint_left.mp hdisj hs
  have ht_not_er : t ∉ S₀.erase s := fun h => ht_not0 (Finset.mem_of_mem_erase h)
  have hs_not_er : s ∉ S₁.erase t := fun h => hs_not1 (Finset.mem_of_mem_erase h)
  have hst : s ≠ t := fun hEq => hs_not1 (hEq ▸ ht)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem ht_not_er, Finset.card_erase_of_mem hs]
    have hpos : 1 ≤ S₀.card := Finset.one_le_card.mpr ⟨s, hs⟩
    omega
  · rw [Finset.card_insert_of_notMem hs_not_er, Finset.card_erase_of_mem ht]
    have hpos : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨t, ht⟩
    omega
  · rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_insert.mp hx0 with rfl | hx0'
    · rcases Finset.mem_insert.mp hx1 with hEq | hx1'
      · exact hst hEq.symm
      · exact (Finset.mem_erase.mp hx1').1 rfl
    · have hx_ne_s : x ≠ s := (Finset.mem_erase.mp hx0').1
      have hx_in0 : x ∈ S₀ := (Finset.mem_erase.mp hx0').2
      rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · exact hx_ne_s rfl
      · exact Finset.disjoint_left.mp hdisj hx_in0 (Finset.mem_of_mem_erase hx1')
  · intro f
    rw [Finset.sum_insert ht_not_er]
    have hadd := Finset.add_sum_erase S₀ f hs
    linarith
  · intro g
    rw [Finset.sum_insert hs_not_er]
    have hadd := Finset.add_sum_erase S₁ g ht
    linarith

/-- **Unit-Demand Disjoint Walrasian Water-Filling Verification Lemma**:
Given disjoint sets `S₀, S₁ : Finset ι` and item prices `p₀, p₁ : ℤ` (`D ≤ p₀` if `S₀.Nonempty`,
`D ≤ p₁` if `S₁.Nonempty`) such that every agent `i : ι` has nonnegative buyer surplus
`0 ≤ v₀ i i - P i` and satisfies the Walrasian demand inequality
`∀ j, v₀ i j - P j ≤ v₀ i i - P i` (where `v₀ i l = if l ∈ S₀ then α i else if l ∈ S₁ then β i else 0`
and `P l = if l ∈ S₀ then p₀ else if l ∈ S₁ then p₁ else 0`), any discrete water-filling vector
`c : ι → ℕ` above `P` yields `IsTypeCountEFX0 w (1_{S₀}, 1_{S₁}, c)`. -/
theorem isTypeCountEFX0_of_unit_demand_walrasian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {D : ℤ} {σ : ι → ℤ}
    (hσ_pos : ∀ i : ι, 0 < σ i)
    (hσD : ∀ i : ι, w i 2 * σ i = D)
    {S₀ S₁ : Finset ι} (hdisj : Disjoint S₀ S₁)
    {p₀ p₁ : ℤ}
    (hp₀_ge : S₀.Nonempty → D ≤ p₀)
    (hp₁_ge : S₁.Nonempty → D ≤ p₁)
    (hsurp_nn : ∀ i : ι,
      (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0) ≤
      (if i ∈ S₀ then w i 0 * σ i else if i ∈ S₁ then w i 1 * σ i else 0))
    (hwal : ∀ i j : ι,
      (if j ∈ S₀ then w i 0 * σ i else if j ∈ S₁ then w i 1 * σ i else 0) -
        (if j ∈ S₀ then p₀ else if j ∈ S₁ then p₁ else 0) ≤
      (if i ∈ S₀ then w i 0 * σ i else if i ∈ S₁ then w i 1 * σ i else 0) -
        (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0))
    {c : ι → ℕ}
    (hwater : ∀ i j : ι, 1 ≤ c j →
      (if j ∈ S₀ then p₀ else if j ∈ S₁ then p₁ else 0) + ((c j - 1 : ℕ) : ℤ) * D ≤
      (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0) + (c i : ℤ) * D) :
    IsTypeCountEFX0 w
      (fun i k =>
        if k.val = 0 then (if i ∈ S₀ then 1 else 0)
        else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
        else c i) := by
  let x : ι → Fin 3 → ℕ := fun i k =>
    if k.val = 0 then (if i ∈ S₀ then 1 else 0)
    else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
    else c i
  let v₀ : ι → ι → ℤ := fun i l =>
    if l ∈ S₀ then w i 0 * σ i else if l ∈ S₁ then w i 1 * σ i else 0
  let P : ι → ℤ := fun l => if l ∈ S₀ then p₀ else if l ∈ S₁ then p₁ else 0
  have hx_scaled : ∀ (i l : ι), typeVal (w i) (x l) * σ i = v₀ i l + (c l : ℤ) * D := by
    intro i l
    rw [typeVal_fin3]
    have hD_i := hσD i
    dsimp [x, v₀]
    by_cases hl0 : l ∈ S₀
    · have hl1 : l ∉ S₁ := Finset.disjoint_left.mp hdisj hl0
      simp [hl0, hl1]; nlinarith
    · by_cases hl1 : l ∈ S₁ <;> simp [hl0, hl1] <;> nlinarith
  intro i j k hxk
  have hD_nn : 0 ≤ D := by
    rw [← hσD i]
    exact mul_nonneg (hw i 2) (le_of_lt (hσ_pos i))
  have hv₀_nn : 0 ≤ v₀ i i := by
    dsimp [v₀]
    by_cases hi0 : i ∈ S₀
    · simp [hi0]; exact mul_nonneg (hw i 0) (le_of_lt (hσ_pos i))
    · by_cases hi1 : i ∈ S₁
      · simp [hi0, hi1]; exact mul_nonneg (hw i 1) (le_of_lt (hσ_pos i))
      · simp [hi0, hi1]
  have hsurp_i : P i ≤ v₀ i i := hsurp_nn i
  suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i by
    exact le_of_mul_le_mul_right hmul (hσ_pos i)
  rw [sub_mul, hx_scaled i j, hx_scaled i i]
  fin_cases k
  · have hj0 : j ∈ S₀ := by
      dsimp [x] at hxk; by_cases h : j ∈ S₀; exact h; simp [h] at hxk
    have hv₀_j : v₀ i j = w i 0 * σ i := by simp [v₀, hj0]
    have hP_j : P j = p₀ := by simp [P, hj0]
    change (v₀ i j + (c j : ℤ) * D) - w i 0 * σ i ≤ v₀ i i + (c i : ℤ) * D
    rw [hv₀_j]
    by_cases hcj : 1 ≤ c j
    · have hw_ij : P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D := hwater i j hcj
      have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
      have hp0D : D ≤ p₀ := hp₀_ge ⟨j, hj0⟩
      rw [hP_j, hsub_z] at hw_ij
      nlinarith
    · have hcj0 : c j = 0 := by omega
      simp only [hcj0, Nat.cast_zero, zero_mul, add_zero, sub_self]
      have hcD : 0 ≤ (c i : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) hD_nn
      linarith
  · have hj1 : j ∈ S₁ := by
      dsimp [x] at hxk; by_cases h : j ∈ S₁; exact h; simp [h] at hxk
    have hj0_not : j ∉ S₀ := Finset.disjoint_right.mp hdisj hj1
    have hv₀_j : v₀ i j = w i 1 * σ i := by simp [v₀, hj0_not, hj1]
    have hP_j : P j = p₁ := by simp [P, hj0_not, hj1]
    change (v₀ i j + (c j : ℤ) * D) - w i 1 * σ i ≤ v₀ i i + (c i : ℤ) * D
    rw [hv₀_j]
    by_cases hcj : 1 ≤ c j
    · have hw_ij : P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D := hwater i j hcj
      have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
      have hp1D : D ≤ p₁ := hp₁_ge ⟨j, hj1⟩
      rw [hP_j, hsub_z] at hw_ij
      nlinarith
    · have hcj0 : c j = 0 := by omega
      simp only [hcj0, Nat.cast_zero, zero_mul, add_zero, sub_self]
      have hcD : 0 ≤ (c i : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) hD_nn
      linarith
  · have hcj : 1 ≤ c j := by simpa [x] using hxk
    have hw_ij : P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D := hwater i j hcj
    have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
    have hwal_ij : v₀ i j - P j ≤ v₀ i i - P i := hwal i j
    have hD_i := hσD i
    rw [hsub_z] at hw_ij
    change (v₀ i j + (c j : ℤ) * D) - w i 2 * σ i ≤ v₀ i i + (c i : ℤ) * D
    rw [hD_i]
    nlinarith

/-- **Closed-Form Two-Type Shapley–Shubik Unit-Demand Walrasian Equilibrium**:
For any finite agent set `ι`, per-agent valuations `α, β : ι → ℤ`, and quantities `m₀, m₁ : ℕ` with
`m₀ + m₁ ≤ Fintype.card ι`, maximizing `∑ s ∈ S₀, α s + ∑ t ∈ S₁, β t` over disjoint subsets
`(S₀, S₁)` of cardinalities `(m₀, m₁)` and setting seller-optimal closed-form prices
`p₀ = min(A₀, B₁ + U)`, `p₁ = min(B₁, A₀ - L)` yields a unit-demand Walrasian equilibrium with
nonnegative buyer surpluses. -/
theorem exists_shapley_shubik_disjoint_prices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ι → ℤ) {m₀ m₁ : ℕ} (hcap : m₀ + m₁ ≤ Fintype.card ι) :
    ∃ (S₀ S₁ : Finset ι) (p₀ p₁ : ℤ),
      S₀.card = m₀ ∧
      S₁.card = m₁ ∧
      Disjoint S₀ S₁ ∧
      (∀ (S₀' S₁' : Finset ι), S₀'.card = m₀ → S₁'.card = m₁ → Disjoint S₀' S₁' →
        (∑ s ∈ S₀', α s) + (∑ t ∈ S₁', β t) ≤ (∑ s ∈ S₀, α s) + (∑ t ∈ S₁, β t)) ∧
      (S₀.Nonempty → ∀ s ∈ S₀, p₀ ≤ α s) ∧
      (S₁.Nonempty → ∀ t ∈ S₁, p₁ ≤ β t) ∧
      (S₀.Nonempty → ¬ S₁.Nonempty → ∃ s ∈ S₀, p₀ = α s) ∧
      (¬ S₀.Nonempty → S₁.Nonempty → ∃ t ∈ S₁, p₁ = β t) ∧
      (S₀.Nonempty → S₁.Nonempty →
        (∃ s ∈ S₀, p₀ = α s) ∨ (∃ s ∈ S₀, ∃ t ∈ S₁, p₀ = β t + (α s - β s))) ∧
      (S₀.Nonempty → S₁.Nonempty →
        (∃ t ∈ S₁, p₁ = β t) ∨ (∃ s ∈ S₀, ∃ t ∈ S₁, p₁ = α s - (α t - β t))) ∧
      (∀ i : ι,
        (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0) ≤
        (if i ∈ S₀ then α i else if i ∈ S₁ then β i else 0)) ∧
      (∀ i j : ι,
        (if j ∈ S₀ then α i else if j ∈ S₁ then β i else 0) -
          (if j ∈ S₀ then p₀ else if j ∈ S₁ then p₁ else 0) ≤
        (if i ∈ S₀ then α i else if i ∈ S₁ then β i else 0) -
          (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0)) := by
  let Pairs : Finset (Finset ι × Finset ι) :=
    ((Finset.univ.powersetCard m₀) ×ˢ (Finset.univ.powersetCard m₁)).filter
      (fun q => Disjoint q.1 q.2)
  have hPairs_ne : Pairs.Nonempty := by
    have hm₀_le : m₀ ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
    rcases Finset.exists_subset_card_eq hm₀_le with ⟨S₀_init, _, hcard₀⟩
    have hm₁_le : m₁ ≤ ((Finset.univ : Finset ι) \ S₀_init).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀_init), Finset.card_univ, hcard₀]
      omega
    rcases Finset.exists_subset_card_eq hm₁_le with ⟨S₁_init, hsub₁, hcard₁⟩
    have hdisj_init : Disjoint S₀_init S₁_init :=
      Disjoint.mono_right hsub₁ disjoint_sdiff_self_right
    refine ⟨(S₀_init, S₁_init), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hdisj_init⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard₀⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard₁⟩
  let W : Finset ι × Finset ι → ℤ := fun q => (∑ s ∈ q.1, α s) + (∑ t ∈ q.2, β t)
  rcases Finset.exists_max_image Pairs W hPairs_ne with ⟨⟨S₀, S₁⟩, hmem, hmax⟩
  have hmem_p := (Finset.mem_filter.mp hmem).1
  have hdisj : Disjoint S₀ S₁ := (Finset.mem_filter.mp hmem).2
  have hcard₀ : S₀.card = m₀ :=
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem_p).1).2
  have hcard₁ : S₁.card = m₁ :=
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem_p).2).2
  have hopt : ∀ (S₀' S₁' : Finset ι), S₀'.card = m₀ → S₁'.card = m₁ → Disjoint S₀' S₁' →
      (∑ s ∈ S₀', α s) + (∑ t ∈ S₁', β t) ≤ (∑ s ∈ S₀, α s) + (∑ t ∈ S₁, β t) := by
    intro S₀' S₁' hc₀ hc₁ hd
    have hm' : (S₀', S₁') ∈ Pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc₀⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc₁⟩⟩, hd⟩
    exact hmax (S₀', S₁') hm'
  -- Optimality swap inequalities from `(S₀, S₁)` maximizing `W`:
  have hsw_e0 : ∀ {s e : ι}, s ∈ S₀ → e ∉ S₀ → e ∉ S₁ → α e ≤ α s := by
    intro s e hs he0 he1
    rcases swap_empty_left_mem hdisj hs he0 he1 with ⟨hc, hd, hsum⟩
    have hle := hopt (insert e (S₀.erase s)) S₁ (hc.trans hcard₀) hcard₁ hd
    rw [hsum α] at hle; linarith
  have hsw_e1 : ∀ {t e : ι}, t ∈ S₁ → e ∉ S₀ → e ∉ S₁ → β e ≤ β t := by
    intro t e ht he0 he1
    rcases swap_empty_left_mem hdisj.symm ht he1 he0 with ⟨hc, hd, hsum⟩
    have hle := hopt S₀ (insert e (S₁.erase t)) hcard₀ (hc.trans hcard₁) hd.symm
    rw [hsum β] at hle; linarith
  have hsw_01 : ∀ {s t : ι}, s ∈ S₀ → t ∈ S₁ → α t + β s ≤ α s + β t := by
    intro s t hs ht
    rcases swap_across_mem hdisj hs ht with ⟨hc0, hc1, hd, hs0, hs1⟩
    have hle := hopt (insert t (S₀.erase s)) (insert s (S₁.erase t))
      (hc0.trans hcard₀) (hc1.trans hcard₁) hd
    rw [hs0 α, hs1 β] at hle; linarith
  have hsw_e01 : ∀ {s t e : ι}, s ∈ S₀ → t ∈ S₁ → e ∉ S₀ → e ∉ S₁ → α e + β s ≤ α s + β t := by
    intro s t e hs ht he0 he1
    -- `insert e (S₀.erase s)` and `insert s (S₁.erase t)` are disjoint of sizes `m₀, m₁`!
    rcases swap_empty_left_mem hdisj hs he0 he1 with ⟨hc0, hd0, hs0⟩
    have hs_not1 : s ∉ S₁ := Finset.disjoint_left.mp hdisj hs
    have he_ne_s : e ≠ s := fun h => he0 (h ▸ hs)
    have hs_not_ins0 : s ∉ insert e (S₀.erase s) := by
      simp [he_ne_s.symm]
    rcases swap_empty_left_mem hd0.symm ht hs_not1 hs_not_ins0 with ⟨hc1, hd1, hs1⟩
    have hle := hopt (insert e (S₀.erase s)) (insert s (S₁.erase t))
      (hc0.trans hcard₀) (hc1.trans hcard₁) hd1.symm
    rw [hs0 α, hs1 β] at hle; linarith
  have hsw_e10 : ∀ {s t e : ι}, s ∈ S₀ → t ∈ S₁ → e ∉ S₀ → e ∉ S₁ → α t + β e ≤ α s + β t := by
    intro s t e hs ht he0 he1
    rcases swap_empty_left_mem hdisj.symm ht he1 he0 with ⟨hc1, hd1, hs1⟩
    have ht_not0 : t ∉ S₀ := Finset.disjoint_right.mp hdisj ht
    have he_ne_t : e ≠ t := fun h => he1 (h ▸ ht)
    have ht_not_ins1 : t ∉ insert e (S₁.erase t) := by
      simp [he_ne_t.symm]
    rcases swap_empty_left_mem hd1.symm hs ht_not0 ht_not_ins1 with ⟨hc0, hd0, hs0⟩
    have hle := hopt (insert t (S₀.erase s)) (insert e (S₁.erase t))
      (hc0.trans hcard₀) (hc1.trans hcard₁) hd0
    rw [hs0 α, hs1 β] at hle; linarith
  by_cases h0 : S₀.Nonempty <;> by_cases h1 : S₁.Nonempty
  · -- Main case: both `S₀` and `S₁` are nonempty
    rcases Finset.exists_min_image S₀ α h0 with ⟨sA, hsA_mem, hsA_min⟩
    rcases Finset.exists_min_image S₁ β h1 with ⟨tB, htB_mem, htB_min⟩
    rcases Finset.exists_min_image S₀ (fun s => α s - β s) h0 with ⟨sU, hsU_mem, hsU_min⟩
    rcases Finset.exists_max_image S₁ (fun t => α t - β t) h1 with ⟨tL, htL_mem, htL_max⟩
    let A₀ : ℤ := α sA
    let B₁ : ℤ := β tB
    let U : ℤ := α sU - β sU
    let L : ℤ := α tL - β tL
    have hLU : L ≤ U := by
      have := hsw_01 hsU_mem htL_mem
      dsimp [L, U]; linarith
    let p₀ : ℤ := min A₀ (B₁ + U)
    let p₁ : ℤ := min B₁ (A₀ - L)
    have hp₀_le_A : p₀ ≤ A₀ := min_le_left _ _
    have hp₁_le_B : p₁ ≤ B₁ := min_le_left _ _
    have hp₀_ge_e : ∀ e : ι, e ∉ S₀ → e ∉ S₁ → α e ≤ p₀ := by
      intro e he0 he1
      refine le_min (hsw_e0 hsA_mem he0 he1) ?_
      have := hsw_e01 hsU_mem htB_mem he0 he1
      dsimp [B₁, U]; linarith
    have hp₁_ge_e : ∀ e : ι, e ∉ S₀ → e ∉ S₁ → β e ≤ p₁ := by
      intro e he0 he1
      refine le_min (hsw_e1 htB_mem he0 he1) ?_
      have := hsw_e10 hsA_mem htL_mem he0 he1
      dsimp [A₀, L]; linarith
    have hdiff_lb : L ≤ p₀ - p₁ := by
      -- `p₁ ≤ B₁` and `p₁ ≤ A₀ - L`, while `p₀ = A₀` or `p₀ = B₁ + U ≥ B₁ + L`!
      rcases min_cases A₀ (B₁ + U) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · have : p₁ ≤ A₀ - L := min_le_right _ _
        linarith
      · linarith
    have hdiff_ub : p₀ - p₁ ≤ U := by
      rcases min_cases B₁ (A₀ - L) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · have : p₀ ≤ B₁ + U := min_le_right _ _
        linarith
      · linarith
    refine ⟨S₀, S₁, p₀, p₁, hcard₀, hcard₁, hdisj, hopt,
      fun _ s hs => le_trans hp₀_le_A (hsA_min s hs),
      fun _ t ht => le_trans hp₁_le_B (htB_min t ht),
      fun _ h1' => False.elim (h1' h1),
      fun h0' _ => False.elim (h0' h0),
      fun _ _ => ?_,
      fun _ _ => ?_,
      ?_, ?_⟩
    · rcases min_cases A₀ (B₁ + U) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact Or.inl ⟨sA, hsA_mem, hEq⟩
      · exact Or.inr ⟨sU, hsU_mem, tB, htB_mem, hEq⟩
    · rcases min_cases B₁ (A₀ - L) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact Or.inl ⟨tB, htB_mem, hEq⟩
      · exact Or.inr ⟨sA, hsA_mem, tL, htL_mem, hEq⟩
    · intro i
      by_cases hi0 : i ∈ S₀
      · simp [hi0]; exact le_trans hp₀_le_A (hsA_min i hi0)
      · by_cases hi1 : i ∈ S₁
        · simp [hi0, hi1]; exact le_trans hp₁_le_B (htB_min i hi1)
        · simp [hi0, hi1]
    · intro i j
      by_cases hi0 : i ∈ S₀
      · have hi1 : i ∉ S₁ := Finset.disjoint_left.mp hdisj hi0
        have hiU : U ≤ α i - β i := hsU_min i hi0
        have hiA : A₀ ≤ α i := hsA_min i hi0
        by_cases hj0 : j ∈ S₀
        · simp [hi0, hj0]
        · by_cases hj1 : j ∈ S₁
          · simp [hi0, hj0, hj1]; linarith
          · simp [hi0, hj0, hj1]; linarith
      · by_cases hi1 : i ∈ S₁
        · have hiL : α i - β i ≤ L := htL_max i hi1
          have hiB : B₁ ≤ β i := htB_min i hi1
          by_cases hj0 : j ∈ S₀
          · simp [hi0, hi1, hj0]; linarith
          · by_cases hj1 : j ∈ S₁
            · simp [hi0, hi1, hj0, hj1]
            · simp [hi0, hi1, hj0, hj1]; linarith
        · have hpe0 := hp₀_ge_e i hi0 hi1
          have hpe1 := hp₁_ge_e i hi0 hi1
          by_cases hj0 : j ∈ S₀
          · simp [hi0, hi1, hj0]; linarith
          · by_cases hj1 : j ∈ S₁
            · simp [hi0, hi1, hj0, hj1]; linarith
            · simp [hi0, hi1, hj0, hj1]
  · -- `S₀.Nonempty` and `S₁ = ∅`
    have hS₁_eq : S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
    rcases Finset.exists_min_image S₀ α h0 with ⟨sA, hsA_mem, hsA_min⟩
    let p₀ : ℤ := α sA
    refine ⟨S₀, S₁, p₀, 0, hcard₀, hcard₁, hdisj, hopt,
      fun _ s hs => hsA_min s hs,
      fun h1' => False.elim (h1 h1'),
      fun _ _ => ⟨sA, hsA_mem, rfl⟩,
      fun h0' => False.elim (h0' h0),
      fun _ h1' => False.elim (h1 h1'),
      fun _ h1' => False.elim (h1 h1'),
      ?_, ?_⟩
    · intro i
      by_cases hi0 : i ∈ S₀
      · simp [hi0]; exact hsA_min i hi0
      · simp [hi0, hS₁_eq]
    · intro i j
      by_cases hi0 : i ∈ S₀ <;> by_cases hj0 : j ∈ S₀
      · simp [hi0, hj0]
      · simp [hi0, hj0, hS₁_eq]; linarith [hsA_min i hi0]
      · have hi1 : i ∉ S₁ := by simp [hS₁_eq]
        simp [hi0, hj0, hS₁_eq]; linarith [hsw_e0 hsA_mem hi0 hi1]
      · simp [hi0, hj0, hS₁_eq]
  · -- `S₀ = ∅` and `S₁.Nonempty`
    have hS₀_eq : S₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    rcases Finset.exists_min_image S₁ β h1 with ⟨tB, htB_mem, htB_min⟩
    let p₁ : ℤ := β tB
    refine ⟨S₀, S₁, 0, p₁, hcard₀, hcard₁, hdisj, hopt,
      fun h0' => False.elim (h0 h0'),
      fun _ t ht => htB_min t ht,
      fun h0' => False.elim (h0 h0'),
      fun _ _ => ⟨tB, htB_mem, rfl⟩,
      fun h0' => False.elim (h0 h0'),
      fun h0' => False.elim (h0 h0'),
      ?_, ?_⟩
    · intro i
      by_cases hi1 : i ∈ S₁
      · simp [hS₀_eq, hi1]; exact htB_min i hi1
      · simp [hS₀_eq, hi1]
    · intro i j
      by_cases hi1 : i ∈ S₁ <;> by_cases hj1 : j ∈ S₁
      · simp [hS₀_eq, hi1, hj1]
      · simp [hS₀_eq, hi1, hj1]; linarith [htB_min i hi1]
      · have hi0 : i ∉ S₀ := by simp [hS₀_eq]
        simp [hS₀_eq, hi1, hj1]; linarith [hsw_e1 htB_mem hi0 hi1]
      · simp [hS₀_eq, hi1, hj1]
  · -- Both `S₀ = ∅` and `S₁ = ∅`
    have hS₀_eq : S₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    have hS₁_eq : S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
    refine ⟨S₀, S₁, 0, 0, hcard₀, hcard₁, hdisj, hopt,
      fun h0' => False.elim (h0 h0'),
      fun h1' => False.elim (h1 h1'),
      fun h0' => False.elim (h0 h0'),
      fun _ h1' => False.elim (h1 h1'),
      fun h0' => False.elim (h0 h0'),
      fun h0' => False.elim (h0 h0'),
      fun i => by simp [hS₀_eq, hS₁_eq],
      fun i j => by simp [hS₀_eq, hS₁_eq]⟩

/-- **General-`n` Three-Type Disjoint Unit-Demand Walrasian Water-Filling Theorem**:
For any finite nonempty agent set `ι`, nonnegative profile `w : ι → Fin 3 → ℤ` with
`∀ i, 0 < w i 2`, and stock `m : Fin 3 → ℕ` with `m 0 + m 1 ≤ Fintype.card ι`, if the
Shapley–Shubik seller-optimal prices `(p₀, p₁)` on a maximum-weight disjoint assignment `(S₀, S₁)`
satisfy `S₀.Nonempty → D ≤ p₀` and `S₁.Nonempty → D ≤ p₁` (where `D = ∏ l, w l 2`), then discrete
water-filling of `m 2` yields a complete `IsTypeCountEFX0 w` allocation for every `m 2 : ℕ`. -/
theorem exists_typeCount_efx0_disjoint_walrasian
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    (hw2_pos : ∀ i : ι, 0 < w i 2)
    (m : Fin 3 → ℕ)
    {S₀ S₁ : Finset ι} {p₀ p₁ : ℤ}
    (hcard₀ : S₀.card = m 0) (hcard₁ : S₁.card = m 1) (hdisj : Disjoint S₀ S₁)
    (hp₀_ge : S₀.Nonempty → (∏ l : ι, w l 2) ≤ p₀)
    (hp₁_ge : S₁.Nonempty → (∏ l : ι, w l 2) ≤ p₁)
    (hsurp_nn : ∀ i : ι,
      (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0) ≤
      (if i ∈ S₀ then w i 0 * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2)
       else if i ∈ S₁ then w i 1 * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2) else 0))
    (hwal : ∀ i j : ι,
      (if j ∈ S₀ then w i 0 * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2)
       else if j ∈ S₁ then w i 1 * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2) else 0) -
        (if j ∈ S₀ then p₀ else if j ∈ S₁ then p₁ else 0) ≤
      (if i ∈ S₀ then w i 0 * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2)
       else if i ∈ S₁ then w i 1 * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l 2) else 0) -
        (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0)) :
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
  let P : ι → ℤ := fun l => if l ∈ S₀ then p₀ else if l ∈ S₁ then p₁ else 0
  rcases exists_discrete_waterfill P hD_pos (m 2) with ⟨c, hc_sum, hc_inv⟩
  refine ⟨fun i k =>
      if k.val = 0 then (if i ∈ S₀ then 1 else 0)
      else if k.val = 1 then (if i ∈ S₁ then 1 else 0)
      else c i,
    ?_,
    isTypeCountEFX0_of_unit_demand_walrasian hw hσ_pos hσD hdisj hp₀_ge hp₁_ge hsurp_nn hwal hc_inv⟩
  intro k
  fin_cases k
  · simpa using (by simp [hcard₀] : (∑ i : ι, if i ∈ S₀ then 1 else 0) = m 0)
  · simpa using (by simp [hcard₁] : (∑ i : ι, if i ∈ S₁ then 1 else 0) = m 1)
  · simpa using hc_sum

/-- **Four-Agent `max_worst ≤ 2` Disjoint Residual Capacity Bound**:
For four agents (`Fin 4`), if `m₀ < |N₀|`, `u₁ < |{i : Fin 4 | w i 2 < w i 1}|`, and at most two
agents rank any single type `c : Fin 3` last
(`∀ c, |{i : Fin 4 | ∀ k, w i c ≤ w i k}| ≤ 2`), then `m₀ + u₁ ≤ 4`. -/
theorem scarce_fav_disjoint_capacity_le_four
    {w : Fin 4 → Fin 3 → ℤ}
    (hworst_le : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    {m₀ u₁ : ℕ}
    (hm₀ : m₀ < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hu₁ : u₁ < (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card) :
    m₀ + u₁ ≤ 4 := by
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  let C₁ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let W₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 0 ≤ w i k)
  let W₁ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 1 ≤ w i k)
  let W₂ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 2 ≤ w i k)
  have hN₀_le : N₀.card ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
  have hC₁_le : C₁.card ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
  have hW₀_le2 : W₀.card ≤ 2 := hworst_le 0
  have hW₁_le2 : W₁.card ≤ 2 := hworst_le 1
  have hW₂_le2 : W₂.card ≤ 2 := hworst_le 2
  -- Every agent `i : Fin 4` lies in `W₀ ∪ W₁ ∪ W₂`:
  have hcov : (Finset.univ : Finset (Fin 4)) ⊆ W₀ ∪ (W₁ ∪ W₂) := by
    intro i _
    by_cases h01 : w i 0 ≤ w i 1 <;> by_cases h02 : w i 0 ≤ w i 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => by
        fin_cases k <;> [exact le_refl _; exact h01; exact h02]⟩)
    · push Not at h02
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => by
          fin_cases k <;> [exact le_of_lt h02; exact le_trans (le_of_lt h02) h01; exact le_refl _]⟩))
    · push Not at h01
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => by
          fin_cases k <;> [exact le_of_lt h01; exact le_refl _; exact le_trans (le_of_lt h01) h02]⟩))
    · push Not at h01 h02
      by_cases h12 : w i 1 ≤ w i 2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => by
            fin_cases k <;> [exact le_of_lt h01; exact le_refl _; exact h12]⟩))
      · push Not at h12
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => by
            fin_cases k <;> [exact le_of_lt h02; exact le_of_lt h12; exact le_refl _]⟩))
  have hW_sum : 4 ≤ W₀.card + W₁.card + W₂.card := by
    have h4 : 4 ≤ (W₀ ∪ (W₁ ∪ W₂)).card := by
      have := Finset.card_le_card hcov; simpa using this
    have hu1 := Finset.card_union_le W₀ (W₁ ∪ W₂)
    have hu2 := Finset.card_union_le W₁ W₂
    omega
  -- `N₀` and `W₀` are disjoint (`N₀.card + W₀.card ≤ 4`):
  have hdisj_NW₀ : Disjoint N₀ W₀ := by
    rw [Finset.disjoint_left]
    intro i hiN hiW
    have hlt := (Finset.mem_filter.mp hiN).2.1
    have hle := (Finset.mem_filter.mp hiW).2 1
    linarith
  have hNW₀_le : N₀.card + W₀.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj_NW₀]
    exact le_trans (Finset.card_le_univ _) (by simp)
  -- `C₁` and `W₁` are disjoint (`C₁.card + W₁.card ≤ 4`):
  have hdisj_CW₁ : Disjoint C₁ W₁ := by
    rw [Finset.disjoint_left]
    intro i hiC hiW
    have hlt := (Finset.mem_filter.mp hiC).2
    have hle := (Finset.mem_filter.mp hiW).2 2
    linarith
  have hCW₁_le : C₁.card + W₁.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj_CW₁]
    exact le_trans (Finset.card_le_univ _) (by simp)
  change m₀ < N₀.card at hm₀
  change u₁ < C₁.card at hu₁
  omega

/-- Concrete resolution of the reviewer's overlapping-ratio family `m = (1, 1, N)` (`1 ≤ N`,
including `N ≥ 5`) with valuation rows `(N + 4, N + 3, 1)`, `(N + 2, N + 1, 1)`, `(1, 3, 2)`,
`(2, 1, 3)`: whereas separate top-ratio sets `S₀ = S₁ = {0}` collide on agent `0` below catch-up,
unit-demand disjoint Walrasian water-filling (`S₀ = {0}`, `S₁ = {1}`, `p₀ = 6 * N + 12`,
`p₁ = 6 * N + 6`, `D = 6`) yields a complete `IsTypeCountEFX0` allocation for every `N ≥ 1`. -/
theorem exists_typeCount_efx0_reviewer_overlap_family {N : ℕ} (hN : 1 ≤ N) :
    let w : Fin 4 → Fin 3 → ℤ := fun i k =>
      match i.val, k.val with
      | 0, 0 => (N : ℤ) + 4 | 0, 1 => (N : ℤ) + 3 | 0, _ => 1
      | 1, 0 => (N : ℤ) + 2 | 1, 1 => (N : ℤ) + 1 | 1, _ => 1
      | 2, 0 => 1           | 2, 1 => 3           | 2, _ => 2
      | _, 0 => 2           | _, 1 => 1           | _, _ => 3
    let m : Fin 3 → ℕ := fun k => match k.val with | 0 => 1 | 1 => 1 | _ => N
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  intro w m
  have hw : IsNonnegTypeProfile w := by
    intro i k; fin_cases i <;> fin_cases k <;> simp [w] <;> omega
  have hw2_pos : ∀ i : Fin 4, 0 < w i 2 := by
    intro i; fin_cases i <;> simp [w]
  have hD : (∏ l : Fin 4, w l 2) = 6 := by
    rw [Fin.prod_univ_four]; simp [w]
  have hσ_eq : ∀ i : Fin 4,
      w i 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) = 6 := fun i =>
    (Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2)
      (Finset.mem_univ i)).trans hD
  have hσ0 : (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase (0 : Fin 4), w l 2) = 6 := by
    have h := hσ_eq 0; change 1 * _ = 6 at h; omega
  have hσ1 : (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase (1 : Fin 4), w l 2) = 6 := by
    have h := hσ_eq 1; change 1 * _ = 6 at h; omega
  have hσ2 : (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4), w l 2) = 3 := by
    have h := hσ_eq 2; change 2 * _ = 6 at h; omega
  have hσ3 : (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4), w l 2) = 2 := by
    have h := hσ_eq 3; change 3 * _ = 6 at h; omega
  refine exists_typeCount_efx0_disjoint_walrasian hw hw2_pos m
    (S₀ := {0}) (S₁ := {1}) (p₀ := 6 * (N : ℤ) + 12) (p₁ := 6 * (N : ℤ) + 6)
    rfl rfl (by decide)
    (fun _ => by rw [hD]; omega)
    (fun _ => by rw [hD]; omega)
    ?_ ?_
  · intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hσ0]; simp [w]; omega
    · rw [hσ1]; simp [w]; omega
    · simp
    · simp
  · intro i j
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hσ0]; fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w] <;> try omega
    · rw [hσ1]; fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w] <;> try omega
    · rw [hσ2]; fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w] <;> try omega
    · rw [hσ3]; fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w] <;> try omega

end DisjointWalrasian

end TruthMines.AdditiveEFX
