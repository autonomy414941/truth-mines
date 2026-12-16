/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SubfavSymmetryWaterfill
public import TruthMines.AdditiveEFX.TypeEnvyCycle

/-!
# Complete `EFX₀` Existence at `m₀ = 1` for Skewed Sub-Favorite Coalitions (`|A| ∈ {1, 3}`)

Proves unconditional `IsTypeCountEFX0` existence on `(1, M₁, M₂)` for four agents (`Fin 4`) and
three types of goods (`Fin 3`) whenever `1 < |N₀|`, `max_worst ≤ 2`, and `|A| ∈ {1, 3}` (where
`A = {i : Fin 4 | w i 2 < w i 1}`), across all `(M₁, M₂) ∈ ℕ²`.

For `|A| = 3` (`A = {0, 1, 2}`, `B = {3}` after `β`-sorting), starting from the two-type
Walrasian water-filling allocation of `(1, M₁, 0)` at `q = 0`, we induct on `q = 0, …, M₂` while
preserving the `(type 0, type 1)` bundle-projection invariant `InvA3`:
1. Normalize by maximizing total valuation over Pareto-dominating permutations (`TypeEnvyCycle`).
2. Extract a globally unenvied source `s` in the backward weak-preference reachability closure of
   agent `3 ∈ B`, and either place `+ e₂` directly on a source or rotate `+ e₂` along a
   weak-preference chain to agent `3`.
3. Transfer `|A| = 1` (`|B| = 3`) immediately from `|A| = 3` via `1 ↔ 2` good-type symmetry.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section OneZeroSkewed

/-- Inductive `(type 0, type 1)` projection invariant for `|A| = 3` `+ e₂` extension:
`x` is `IsTypeCountEFX0 w` and has a unique `e₀`-holder `z` with `x z 1 ≤ d_low`, while the three
`e₀`-free bundles have type-`1` counts in `{d_low, d_low + 1}`. -/
private def InvA3 (w : Fin 4 → Fin 3 → ℤ) (x : Fin 4 → Fin 3 → ℕ) : Prop :=
  IsTypeCountEFX0 w x ∧
  ∃ (z : Fin 4) (d_low : ℕ),
    x z 0 = 1 ∧
    (∀ u : Fin 4, u ≠ z → x u 0 = 0) ∧
    x z 1 ≤ d_low ∧
    (∀ u : Fin 4, u ≠ z → x u 1 = d_low ∨ x u 1 = d_low + 1)

private lemma invA3_comp_perm {w : Fin 4 → Fin 3 → ℤ} {x : Fin 4 → Fin 3 → ℕ}
    (hinv : InvA3 w x) (σ : Equiv.Perm (Fin 4))
    (hle : ∀ i : Fin 4, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i))) :
    InvA3 w (fun i => x (σ i)) := by
  rcases hinv with ⟨hefx, z, d_low, hz0, hu0, hd0, hdu⟩
  refine ⟨hefx.comp_perm_of_le σ hle, σ.symm z, d_low, by simp [hz0], ?_, by simp [hd0], ?_⟩
  · intro u hu
    exact hu0 (σ u) (fun h => hu (σ.injective (by simpa using h)))
  · intro u hu
    exact hdu (σ u) (fun h => hu (σ.injective (by simpa using h)))

/-- Base case `M₂ = 0`: two-type Walrasian water-filling of `(1, M₁, 0)` establishes `InvA3`. -/
private lemma invA3_base {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w) (M₁ : ℕ) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 0) x ∧
      InvA3 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let D₁ : ℤ := ∏ l : Fin 4, w l 1
  let σ₁ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  let α₁ : Fin 4 → ℤ := fun i => w i 0 * σ₁ i
  have hD₁_pos : 0 < D₁ :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hσ₁_pos : ∀ i : Fin 4, 0 < σ₁ i := fun i =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  rcases Finset.exists_max_image Finset.univ α₁ ⟨0, Finset.mem_univ 0⟩ with ⟨s₀, _, hs₀_max⟩
  let y : Fin 4 → Fin 3 → ℕ := fun i k => if i = s₀ ∧ k = 0 then 1 else 0
  let P : Fin 4 → ℤ := fun i => if i = s₀ then α₁ s₀ else 0
  have hy_val : ∀ i j : Fin 4, typeVal (w i) (y j) * σ₁ i = if j = s₀ then α₁ i else 0 := by
    intro i j; rw [typeVal_fin3]
    by_cases hj : j = s₀ <;> simp [y, hj, α₁]
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ₁ i := by
    intro i; rw [hy_val i i]; by_cases hi : i = s₀ <;> simp [P, hi]
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ₁ i - P j ≤ typeVal (w i) (y i) * σ₁ i - P i := by
    intro i j; rw [hy_val i j, hy_val i i]
    by_cases hi : i = s₀ <;> by_cases hj : j = s₀ <;> simp [P, hi, hj]
    exact hs₀_max i (Finset.mem_univ i)
  rcases exists_explicit_walrasian_waterfill (w := w) 2 (b := 1)
    (fun i => hpos i 1) y P M₁ hsurp hwal with
    ⟨c₁, hc₁_sum, hx_alloc_y, hc₁_water, _, hnum_efx, _⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 1 then c₁ i else 0
  have hα_pos : 0 < α₁ s₀ := mul_pos (hpos s₀ 0) (hσ₁_pos s₀)
  have hcs0_le : ∀ u : Fin 4, u ≠ s₀ → c₁ s₀ ≤ c₁ u := by
    intro u hu
    by_cases hc0 : c₁ s₀ = 0
    · omega
    · have hc_pos : 1 ≤ c₁ s₀ := by omega
      have hw_step := hc₁_water u s₀ hc_pos
      simp only [P, hu, ↓reduceIte, zero_add] at hw_step
      have hlt : ((c₁ s₀ - 1 : ℕ) : ℤ) * D₁ < (c₁ u : ℤ) * D₁ := by linarith
      have hlt' : ((c₁ s₀ - 1 : ℕ) : ℤ) < (c₁ u : ℤ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD₁_pos)
      omega
  have hcu_diff : ∀ u v : Fin 4, u ≠ s₀ → v ≠ s₀ → c₁ u ≤ c₁ v + 1 := by
    intro u v hu hv
    by_cases hcu : c₁ u = 0
    · omega
    · have hc_pos : 1 ≤ c₁ u := by omega
      have hw_step := hc₁_water v u hc_pos
      simp only [P, hu, hv, ↓reduceIte, zero_add] at hw_step
      have hle' : ((c₁ u - 1 : ℕ) : ℤ) ≤ (c₁ v : ℤ) :=
        le_of_mul_le_mul_right hw_step hD₁_pos
      omega
  let S_rem : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase s₀
  have hS_ne : S_rem.Nonempty := by
    refine ⟨if s₀ = 0 then 1 else 0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    by_cases h0 : s₀ = 0
    · simp [h0]
    · simp [h0, Ne.symm h0]
  rcases Finset.exists_min_image S_rem c₁ hS_ne with ⟨u_min, hu_min_mem, hu_min_le⟩
  let d_low : ℕ := c₁ u_min
  have hu_min_ne : u_min ≠ s₀ := (Finset.mem_erase.mp hu_min_mem).1
  refine ⟨x, ?_, ?_⟩
  · intro k
    have hk := hx_alloc_y k
    change (∑ i : Fin 4, x i k) = _
    rw [hk]
    fin_cases k <;> simp [y]
  · refine ⟨?_, s₀, d_low, by simp [x, y], ?_, ?_, ?_⟩
    · intro i j k hxk
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl
      · have hj : j = s₀ := by
          by_contra hne
          simp [x, y, hne] at hxk
        subst j
        by_cases hi : i = s₀
        · subst i; linarith [hpos s₀ 0]
        · have hle_c : (c₁ s₀ : ℤ) ≤ (c₁ i : ℤ) := by exact_mod_cast hcs0_le i hi
          have hm := mul_le_mul_of_nonneg_right hle_c (le_of_lt (hpos i 1))
          rw [typeVal_fin3, typeVal_fin3]
          simp [x, y, hi]
          linarith
      · exact hnum_efx i j (by simpa [x, y] using hxk)
      · exfalso; simp [x, y] at hxk
    · intro u hu; simp [x, y, hu]
    · have h1 : x s₀ 1 = c₁ s₀ := by simp [x, y]
      rw [h1]
      exact hcs0_le u_min hu_min_ne
    · intro u hu
      have h1 : x u 1 = c₁ u := by simp [x, y, hu]
      rw [h1]
      have hge : d_low ≤ c₁ u := hu_min_le u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
      have hle : c₁ u ≤ d_low + 1 := hcu_diff u u_min hu hu_min_ne
      omega

/-- Direct `+ e₂` addition on an unenvied source `s` preserves `IsTypeCountAlloc` and `InvA3`
whenever no other agent `i ≠ s` envies `y s + e₂` up to removing a type-`0` or type-`1` good. -/
private lemma invA3_add_direct
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {m : Fin 3 → ℕ} {y : Fin 4 → Fin 3 → ℕ}
    (halloc : IsTypeCountAlloc m y) (hinv : InvA3 w y)
    {s : Fin 4} (hunenv : ∀ i : Fin 4, typeVal (w i) (y s) ≤ typeVal (w i) (y i))
    (hk01 : ∀ i : Fin 4, i ≠ s → ∀ k : Fin 3, k ≠ 2 → 1 ≤ y s k →
      (typeVal (w i) (y s) + w i 2) - w i k ≤ typeVal (w i) (y i)) :
    ∃ x' : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => m k + if k = 2 then 1 else 0) x' ∧
      InvA3 w x' := by
  let x' : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if i = s ∧ k = 2 then 1 else 0
  have hx'_other : ∀ {j : Fin 4}, j ≠ s → x' j = y j := by
    intro j hjs; funext k; simp [x', hjs]
  have hx'_s_val : ∀ i : Fin 4, typeVal (w i) (x' s) = typeVal (w i) (y s) + w i 2 := by
    intro i
    change typeVal (w i) (fun k => y s k + if s = s ∧ k = 2 then 1 else 0) = _
    rw [typeVal_add]; congr 1; unfold typeVal; simp
  have hx'_ge : ∀ i : Fin 4, typeVal (w i) (y i) ≤ typeVal (w i) (x' i) := by
    intro i
    by_cases his : i = s
    · subst his; rw [hx'_s_val]; linarith [hpos i 2]
    · rw [hx'_other his]
  rcases hinv with ⟨hefx, z, d_low, hz0, hu0, hd0, hdu⟩
  refine ⟨x', ?_, ?_⟩
  · intro k
    change (∑ i : Fin 4, (y i k + if i = s ∧ k = 2 then 1 else 0)) = _
    rw [Finset.sum_add_distrib, halloc k]
    by_cases hk2 : k = 2
    · subst hk2; simp
    · simp [hk2]
  · refine ⟨?_, z, d_low, by simp [x', hz0], fun u hu => by simp [x', hu0 u hu],
      by simpa [x'] using hd0, fun u hu => by simpa [x'] using hdu u hu⟩
    intro i j k hxk
    by_cases hjs : j = s
    · subst hjs
      by_cases hij : i = j
      · subst hij; linarith [hpos i k]
      · rw [hx'_s_val i]
        by_cases hk2 : k = 2
        · subst hk2; linarith [hunenv i, hx'_ge i]
        · have hys_k : 1 ≤ y j k := by
            change 1 ≤ y j k + (if j = j ∧ k = 2 then 1 else 0) at hxk
            simpa [hk2] using hxk
          exact le_trans (hk01 i hij k hk2 hys_k) (hx'_ge i)
    · change 1 ≤ x' j k at hxk
      rw [hx'_other hjs] at hxk ⊢
      exact le_trans (hefx i j k hxk) (hx'_ge i)

/-- Chain rotation placing `y s + e₂` at agent `3` via `τ : Equiv.Perm (Fin 4)` with `τ 3 = s`
preserves `IsTypeCountAlloc` and `InvA3` whenever every `i ≠ 3` weakly improves under `τ`, agent `3`
weakly prefers `y s + e₂` to `y 3`, and no `i ≠ 3` envies `y s + e₂` compared to `y (τ i)`. -/
private lemma invA3_rotate_to_three
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {m : Fin 3 → ℕ} {y : Fin 4 → Fin 3 → ℕ}
    (halloc : IsTypeCountAlloc m y) (hinv : InvA3 w y)
    (τ : Equiv.Perm (Fin 4)) {s : Fin 4} (hτ3 : τ 3 = s)
    (hpareto : ∀ i : Fin 4, i ≠ 3 → typeVal (w i) (y i) ≤ typeVal (w i) (y (τ i)))
    (hpareto3 : typeVal (w 3) (y 3) ≤ typeVal (w 3) (y s) + w 3 2)
    (hunenv : ∀ i : Fin 4, typeVal (w i) (y s) ≤ typeVal (w i) (y i))
    (hk01 : ∀ i : Fin 4, i ≠ 3 → ∀ k : Fin 3, k ≠ 2 → 1 ≤ y s k →
      (typeVal (w i) (y s) + w i 2) - w i k ≤ typeVal (w i) (y (τ i))) :
    ∃ x' : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => m k + if k = 2 then 1 else 0) x' ∧
      InvA3 w x' := by
  let x' : Fin 4 → Fin 3 → ℕ := fun i k => y (τ i) k + if i = 3 ∧ k = 2 then 1 else 0
  have hx'_other : ∀ {j : Fin 4}, j ≠ 3 → x' j = y (τ j) := by
    intro j hj3; funext k; simp [x', hj3]
  have hx'_3_val : ∀ i : Fin 4, typeVal (w i) (x' 3) = typeVal (w i) (y s) + w i 2 := by
    intro i
    change typeVal (w i) (fun k => y (τ 3) k + if (3 : Fin 4) = 3 ∧ k = 2 then 1 else 0) = _
    rw [hτ3, typeVal_add]; congr 1; unfold typeVal; simp
  have hx'_ge : ∀ i : Fin 4, typeVal (w i) (y i) ≤ typeVal (w i) (x' i) := by
    intro i
    by_cases hi3 : i = 3
    · subst hi3; rw [hx'_3_val]; exact hpareto3
    · rw [hx'_other hi3]; exact hpareto i hi3
  rcases hinv with ⟨hefx, z, d_low, hz0, hu0, hd0, hdu⟩
  refine ⟨x', ?_, ?_⟩
  · intro k
    change (∑ i : Fin 4, (y (τ i) k + if i = 3 ∧ k = 2 then 1 else 0)) = _
    rw [Finset.sum_add_distrib, (halloc.comp_perm τ) k]
    by_cases hk2 : k = 2
    · subst hk2; simp
    · simp [hk2]
  · refine ⟨?_, τ.symm z, d_low, by simp [x', hz0], ?_, by simpa [x'] using hd0, ?_⟩
    · intro i j k hxk
      by_cases hj3 : j = 3
      · subst hj3
        by_cases hi3 : i = 3
        · subst hi3; linarith [hpos 3 k]
        · rw [hx'_3_val i, hx'_other hi3]
          by_cases hk2 : k = 2
          · subst hk2; linarith [hunenv i, hpareto i hi3]
          · have hys_k : 1 ≤ y s k := by
              change 1 ≤ y (τ 3) k + (if (3 : Fin 4) = 3 ∧ k = 2 then 1 else 0) at hxk
              rw [hτ3] at hxk
              simpa [hk2] using hxk
            exact hk01 i hi3 k hk2 hys_k
      · change 1 ≤ x' j k at hxk
        rw [hx'_other hj3] at hxk ⊢
        exact le_trans (hefx i (τ j) k hxk) (hx'_ge i)
    · intro u hu
      have hne : τ u ≠ z := fun h => hu (τ.injective (by simpa using h))
      simp [x', hu0 (τ u) hne]
    · intro u hu
      have hne : τ u ≠ z := fun h => hu (τ.injective (by simpa using h))
      simpa [x'] using hdu (τ u) hne

/-- Welfare-maximal Pareto normalization on `Fin 4`, guaranteeing no strict envy cycle and hence
an unenvied agent inside every nonempty subset closed under incoming strict envy, as well as an
intra-`{0, 1, 2}` unenvied element. -/
private lemma exists_pareto_welfare_max_fin4
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ} {x : Fin 4 → Fin 3 → ℕ}
    (halloc : IsTypeCountAlloc m x) (hinv : InvA3 w x) :
    ∃ y : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc m y ∧
      InvA3 w y ∧
      (∀ τ : Equiv.Perm (Fin 4),
        (∀ i : Fin 4, typeVal (w i) (y i) ≤ typeVal (w i) (y (τ i))) →
        (∑ i : Fin 4, typeVal (w i) (y (τ i))) ≤ ∑ i : Fin 4, typeVal (w i) (y i)) ∧
      (∀ S : Finset (Fin 4), S.Nonempty →
        (∀ u ∈ S, ∀ v : Fin 4, typeVal (w v) (y v) < typeVal (w v) (y u) → v ∈ S) →
        ∃ s ∈ S, ∀ i : Fin 4, typeVal (w i) (y s) ≤ typeVal (w i) (y i)) ∧
      (∃ sA ∈ ({0, 1, 2} : Finset (Fin 4)),
        ∀ u ∈ ({0, 1, 2} : Finset (Fin 4)), typeVal (w u) (y sA) ≤ typeVal (w u) (y u)) := by
  let P : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter (fun σ => ∀ i : Fin 4, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i)))
  have hP_ne : P.Nonempty :=
    ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => le_refl _⟩⟩
  let W : Equiv.Perm (Fin 4) → ℤ := fun σ => ∑ i : Fin 4, typeVal (w i) (x (σ i))
  rcases Finset.exists_max_image P W hP_ne with ⟨σ, hσP, hσmax⟩
  have hσ_le : ∀ i : Fin 4, typeVal (w i) (x i) ≤ typeVal (w i) (x (σ i)) :=
    (Finset.mem_filter.mp hσP).2
  let y : Fin 4 → Fin 3 → ℕ := fun i => x (σ i)
  have hy_max : ∀ τ : Equiv.Perm (Fin 4),
      (∀ i : Fin 4, typeVal (w i) (y i) ≤ typeVal (w i) (y (τ i))) →
      (∑ i : Fin 4, typeVal (w i) (y (τ i))) ≤ ∑ i : Fin 4, typeVal (w i) (y i) := by
    intro τ hτ
    let σ' : Equiv.Perm (Fin 4) := τ.trans σ
    have hσ'P : σ' ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => le_trans (hσ_le i) (hτ i)⟩
    exact hσmax σ' hσ'P
  -- General no-strict-envy-endomorphism lemma on any nonempty `S : Finset (Fin 4)`:
  have hno_endo : ∀ (S : Finset (Fin 4)), S.Nonempty →
      ¬∃ f : Fin 4 → Fin 4, ∀ u ∈ S, f u ∈ S ∧ typeVal (w (f u)) (y (f u)) < typeVal (w (f u)) (y u) := by
    intro S ⟨i₀, hi₀S⟩ ⟨f, hf⟩
    have hfS_iter : ∀ n : ℕ, f^[n] i₀ ∈ S := by
      intro n; induction n with
      | zero => exact hi₀S
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
    have hex_per : ∃ L : ℕ, 1 ≤ L ∧ ∃ u ∈ S, f^[L] u = u := by
      have hnot_inj : ¬Function.Injective (fun k : Fin 5 => f^[k.val] i₀) := by
        intro hinj; have hle := Fintype.card_le_of_injective _ hinj; simp at hle
      unfold Function.Injective at hnot_inj; push Not at hnot_inj
      rcases hnot_inj with ⟨a, b, hEq, hab⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · refine ⟨b.val - a.val, by omega, f^[a.val] i₀, hfS_iter a.val, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hEq]
      · refine ⟨a.val - b.val, by omega, f^[b.val] i₀, hfS_iter b.val, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hEq]
    let L : ℕ := Nat.find hex_per
    have hL_spec := Nat.find_spec hex_per
    have hL_pos : 1 ≤ L := hL_spec.1
    rcases hL_spec.2 with ⟨u, huS, hu⟩
    have hu_iter_S : ∀ k : ℕ, f^[k] u ∈ S := by
      intro k; induction k with
      | zero => exact huS
      | succ k ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
    have hiter_inj : ∀ {p q : ℕ}, p < L → q < L → f^[p] u = f^[q] u → p = q := by
      intro p q hp hq hpq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hper' : f^[L - q + p] u = u := by
          rw [Function.iterate_add_apply, hpq, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (le_of_lt hq), hu]
        exact Nat.find_min hex_per (by omega : L - q + p < L) ⟨by omega, u, huS, hper'⟩
      · have hper' : f^[L - p + q] u = u := by
          rw [Function.iterate_add_apply, ← hpq, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (le_of_lt hp), hu]
        exact Nat.find_min hex_per (by omega : L - p + q < L) ⟨by omega, u, huS, hper'⟩
    let C : Finset (Fin 4) := (Finset.range L).image (fun k => f^[k] u)
    have hC_sub_S : C ⊆ S := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩; exact hu_iter_S k
    have hf_maps : ∀ z ∈ C, f z ∈ C := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk_r, rfl⟩
      have hk : k < L := Finset.mem_range.mp hk_r
      by_cases hk1 : k + 1 < L
      · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk1,
          Function.iterate_succ_apply' f k u⟩
      · have hkeq : k + 1 = L := by omega
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        calc f^[0] u = u := rfl
          _ = f^[L] u := hu.symm
          _ = f^[k + 1] u := by rw [hkeq]
          _ = f (f^[k] u) := Function.iterate_succ_apply' f k u
    have hf_inj_C : ∀ {z₁ z₂ : Fin 4}, z₁ ∈ C → z₂ ∈ C → f z₁ = f z₂ → z₁ = z₂ := by
      intro z₁ z₂ hz₁ hz₂ hfz
      rcases Finset.mem_image.mp hz₁ with ⟨p, hp_r, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨q, hq_r, rfl⟩
      have hp : p < L := Finset.mem_range.mp hp_r
      have hq : q < L := Finset.mem_range.mp hq_r
      have hp1 : f^[p + 1] u = f (f^[p] u) := Function.iterate_succ_apply' f p u
      have hq1 : f^[q + 1] u = f (f^[q] u) := Function.iterate_succ_apply' f q u
      by_cases hpL : p + 1 < L <;> by_cases hqL : q + 1 < L
      · have heq := hiter_inj hpL hqL (by rw [hp1, hq1, hfz])
        have hpq : p = q := by omega
        rw [hpq]
      · have hqe : q + 1 = L := by omega
        have h0 : f^[p + 1] u = f^[0] u := by rw [hp1, hfz, ← hq1, hqe, hu]; rfl
        have heq := hiter_inj hpL (by omega) h0; omega
      · have hpe : p + 1 = L := by omega
        have h0 : f^[0] u = f^[q + 1] u := by
          calc f^[0] u = u := rfl
            _ = f^[L] u := hu.symm
            _ = f^[p + 1] u := by rw [hpe]
            _ = f (f^[p] u) := hp1
            _ = f (f^[q] u) := hfz
            _ = f^[q + 1] u := hq1.symm
        have heq := hiter_inj (by omega) hqL h0; omega
      · have hpq : p = q := by omega
        rw [hpq]
    let φ : Fin 4 → Fin 4 := fun z => if z ∈ C then f z else z
    have hφ_inj : Function.Injective φ := by
      intro z₁ z₂ hz
      by_cases h₁ : z₁ ∈ C <;> by_cases h₂ : z₂ ∈ C
      · simp only [φ, h₁, h₂, ↓reduceIte] at hz; exact hf_inj_C h₁ h₂ hz
      · simp only [φ, h₁, h₂, ↓reduceIte] at hz; exact False.elim (h₂ (hz ▸ hf_maps z₁ h₁))
      · simp only [φ, h₁, h₂, ↓reduceIte] at hz; exact False.elim (h₁ (hz.symm ▸ hf_maps z₂ h₂))
      · simp only [φ, h₁, h₂, ↓reduceIte] at hz; exact hz
    let eφ : Equiv.Perm (Fin 4) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
    let τ : Equiv.Perm (Fin 4) := eφ.symm
    have hτ_le : ∀ a : Fin 4, typeVal (w a) (y a) ≤ typeVal (w a) (y (τ a)) := by
      intro a
      have heφ : φ (τ a) = a := eφ.apply_symm_apply a
      by_cases haC : τ a ∈ C
      · simp only [φ, haC, ↓reduceIte] at heφ
        have hlt := (hf (τ a) (hC_sub_S haC)).2
        rw [heφ] at hlt; exact le_of_lt hlt
      · simp only [φ, haC, ↓reduceIte] at heφ; rw [heφ]
    have huC : u ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hτ_fu : τ (f u) = u := by
      apply eφ.injective
      exact (eφ.apply_symm_apply (f u)).trans (by simp [eφ, φ, huC])
    have hτ_strict : typeVal (w (f u)) (y (f u)) < typeVal (w (f u)) (y (τ (f u))) := by
      rw [hτ_fu]; exact (hf u huS).2
    have hW_lt : (∑ i : Fin 4, typeVal (w i) (y i)) < ∑ i : Fin 4, typeVal (w i) (y (τ i)) :=
      Finset.sum_lt_sum (fun i _ => hτ_le i) ⟨f u, Finset.mem_univ _, hτ_strict⟩
    exact not_lt_of_ge (hy_max τ hτ_le) hW_lt
  refine ⟨y, halloc.comp_perm σ, invA3_comp_perm hinv σ hσ_le, hy_max, ?_, ?_⟩
  · intro S hSne hSclosed
    by_contra hnone; push Not at hnone
    have hex : ∀ u : Fin 4, ∃ v : Fin 4,
        u ∈ S → v ∈ S ∧ typeVal (w v) (y v) < typeVal (w v) (y u) := by
      intro u
      by_cases huS : u ∈ S
      · rcases hnone u huS with ⟨v, hv⟩
        exact ⟨v, fun _ => ⟨hSclosed u huS v hv, hv⟩⟩
      · exact ⟨u, fun h => False.elim (huS h)⟩
    choose f hf using hex
    exact hno_endo S hSne ⟨f, fun u hu => hf u hu⟩
  · let Aset : Finset (Fin 4) := {0, 1, 2}
    have hAne : Aset.Nonempty := ⟨0, by simp [Aset]⟩
    by_contra hnone; push Not at hnone
    have hex : ∀ u : Fin 4, ∃ v : Fin 4,
        u ∈ Aset → v ∈ Aset ∧ typeVal (w v) (y v) < typeVal (w v) (y u) := by
      intro u
      by_cases huA : u ∈ Aset
      · rcases hnone u huA with ⟨v, hvA, hv⟩
        exact ⟨v, fun _ => ⟨hvA, hv⟩⟩
      · exact ⟨u, fun h => False.elim (huA h)⟩
    choose f hf using hex
    exact hno_endo Aset hAne ⟨f, fun u hu => hf u hu⟩

/-- Backward weak-preference reachability of agent `3` along simple paths of length `0, 1, 2, 3`. -/
private def Reach3P (w : Fin 4 → Fin 3 → ℤ) (y : Fin 4 → Fin 3 → ℕ) (u : Fin 4) : Prop :=
  u = 3 ∨
  (u ≠ 3 ∧ typeVal (w u) (y u) ≤ typeVal (w u) (y 3)) ∨
  (∃ a : Fin 4, u ≠ 3 ∧ a ≠ 3 ∧ u ≠ a ∧
    typeVal (w u) (y u) ≤ typeVal (w u) (y a) ∧
    typeVal (w a) (y a) ≤ typeVal (w a) (y 3)) ∨
  (∃ a b : Fin 4, u ≠ 3 ∧ a ≠ 3 ∧ b ≠ 3 ∧ u ≠ a ∧ u ≠ b ∧ a ≠ b ∧
    typeVal (w u) (y u) ≤ typeVal (w u) (y a) ∧
    typeVal (w a) (y a) ≤ typeVal (w a) (y b) ∧
    typeVal (w b) (y b) ≤ typeVal (w b) (y 3))

private lemma reach3P_closed {w : Fin 4 → Fin 3 → ℤ} {y : Fin 4 → Fin 3 → ℕ}
    {u v : Fin 4} (hu : Reach3P w y u)
    (hstrict : typeVal (w v) (y v) < typeVal (w v) (y u)) :
    Reach3P w y v := by
  by_cases hv3 : v = 3
  · exact Or.inl hv3
  have hvu : v ≠ u := fun h => by subst h; exact lt_irrefl _ hstrict
  rcases hu with rfl | ⟨hu3, hu_le⟩ | ⟨a, hu3, ha3, hua, hua_le, ha3_le⟩ |
    ⟨a, b, hu3, ha3, hb3, hua, hub, hab, hua_le, hab_le, hb3_le⟩
  · exact Or.inr (Or.inl ⟨hv3, le_of_lt hstrict⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hv3, hu3, hvu, le_of_lt hstrict, hu_le⟩))
  · by_cases hva : v = a
    · subst hva; exact Or.inr (Or.inl ⟨ha3, ha3_le⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨u, a, hv3, hu3, ha3, hvu, hva, hua,
        le_of_lt hstrict, hua_le, ha3_le⟩))
  · -- `{u, a, b, 3}` are 4 pairwise distinct elements of `Fin 4`, so `v ∈ {a, b}`:
    have hcases : v = a ∨ v = b := by omega
    rcases hcases with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨b, ha3, hb3, hab, hab_le, hb3_le⟩))
    · exact Or.inr (Or.inl ⟨hb3, hb3_le⟩)

private lemma reach3P_to_perm {w : Fin 4 → Fin 3 → ℤ} {y : Fin 4 → Fin 3 → ℕ}
    {u : Fin 4} (hu : Reach3P w y u) :
    ∃ τ : Equiv.Perm (Fin 4), τ 3 = u ∧
      ∀ i : Fin 4, i ≠ 3 → typeVal (w i) (y i) ≤ typeVal (w i) (y (τ i)) := by
  rcases hu with rfl | ⟨hu3, hu_le⟩ | ⟨a, hu3, ha3, hua, hua_le, ha3_le⟩ |
    ⟨a, b, hu3, ha3, hb3, hua, hub, hab, hua_le, hab_le, hb3_le⟩
  · exact ⟨Equiv.refl _, rfl, fun _ _ => le_refl _⟩
  · refine ⟨Equiv.swap u 3, Equiv.swap_apply_right u 3, fun i hi3 => ?_⟩
    by_cases hiu : i = u
    · subst hiu; rw [Equiv.swap_apply_left]; exact hu_le
    · rw [Equiv.swap_apply_of_ne_of_ne hiu hi3]
  · let τ : Equiv.Perm (Fin 4) := (Equiv.swap a 3).trans (Equiv.swap u a)
    have hτ3 : τ 3 = u := by
      dsimp [τ]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    refine ⟨τ, hτ3, fun i hi3 => ?_⟩
    by_cases hiu : i = u
    · subst hiu
      have h1 : τ i = a := by
        dsimp [τ]; rw [Equiv.swap_apply_of_ne_of_ne hua hu3, Equiv.swap_apply_left]
      rw [h1]; exact hua_le
    · by_cases hia : i = a
      · subst hia
        have h1 : τ i = 3 := by
          dsimp [τ]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu3.symm ha3.symm]
        rw [h1]; exact ha3_le
      · have h1 : τ i = i := by
          dsimp [τ]
          rw [Equiv.swap_apply_of_ne_of_ne hia hi3, Equiv.swap_apply_of_ne_of_ne hiu hia]
        rw [h1]
  · let τ : Equiv.Perm (Fin 4) :=
      ((Equiv.swap b 3).trans (Equiv.swap a b)).trans (Equiv.swap u a)
    have hτ3 : τ 3 = u := by
      dsimp [τ]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
    refine ⟨τ, hτ3, fun i hi3 => ?_⟩
    by_cases hiu : i = u
    · subst hiu
      have h1 : τ i = a := by
        dsimp [τ]
        rw [Equiv.swap_apply_of_ne_of_ne hub hu3, Equiv.swap_apply_of_ne_of_ne hua hub,
          Equiv.swap_apply_left]
      rw [h1]; exact hua_le
    · by_cases hia : i = a
      · subst hia
        have h1 : τ i = b := by
          dsimp [τ]
          rw [Equiv.swap_apply_of_ne_of_ne hab ha3, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hub.symm hab.symm]
        rw [h1]; exact hab_le
      · by_cases hib : i = b
        · subst hib
          have h1 : τ i = 3 := by
            dsimp [τ]
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha3.symm hb3.symm,
              Equiv.swap_apply_of_ne_of_ne hu3.symm ha3.symm]
          rw [h1]; exact hb3_le
        · exfalso; omega

/-- Inductive `+ e₂` step under `|A| = 3` (`A = {0, 1, 2}`, `B = {3}`), `1 < |N₀|`, and `max_worst ≤ 2`. -/
private theorem invA3_step_e2
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hN₀ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1) (h2A : w 2 2 < w 2 1) (h3B : w 3 1 < w 3 2)
    {m : Fin 3 → ℕ} {x : Fin 4 → Fin 3 → ℕ}
    (halloc : IsTypeCountAlloc m x) (hinv : InvA3 w x) :
    ∃ x' : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => m k + if k = 2 then 1 else 0) x' ∧
      InvA3 w x' := by
  have hwA : ∀ i : Fin 4, i ≠ 3 → w i 2 < w i 1 := by
    intro i hi3; fin_cases i
    · exact h0A
    · exact h1A
    · exact h2A
    · exact False.elim (hi3 rfl)
  rcases exists_pareto_welfare_max_fin4 halloc hinv with
    ⟨y, hy_alloc, hy_inv, hy_max, hy_closed_src, ⟨sA, hsA_mem, hsA_min⟩⟩
  rcases hy_inv with ⟨hy_efx, z, d_low, hz0, hu0, hd0, hdu⟩
  have hy_inv' : InvA3 w y := ⟨hy_efx, z, d_low, hz0, hu0, hd0, hdu⟩
  have hy_val_z : ∀ i : Fin 4,
      typeVal (w i) (y z) = w i 0 + (y z 1 : ℤ) * w i 1 + (y z 2 : ℤ) * w i 2 := by
    intro i; rw [typeVal_fin3, hz0]; ring
  have hy_val_ne : ∀ i u : Fin 4, u ≠ z →
      typeVal (w i) (y u) = (y u 1 : ℤ) * w i 1 + (y u 2 : ℤ) * w i 2 := by
    intro i u huz; rw [typeVal_fin3, hu0 u huz]; ring
  -- Helper: any globally unenvied source `s ≠ z` inside `Reach3P w y` closes the step immediately.
  have hclose_ne_z : ∀ s : Fin 4, s ≠ z → Reach3P w y s →
      (∀ i : Fin 4, typeVal (w i) (y s) ≤ typeVal (w i) (y i)) →
      ∃ x' : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => m k + if k = 2 then 1 else 0) x' ∧
        InvA3 w x' := by
    intro s hsz hs_reach hs_src
    by_cases h3_ok : s = 3 ∨ (typeVal (w 3) (y s) + w 3 2) - w 3 1 ≤ typeVal (w 3) (y 3) ∨ y s 1 = 0
    · refine invA3_add_direct hpos hy_alloc hy_inv' hs_src (fun i his k hk2 hysk => ?_)
      have hk1 : k = 1 := by
        fin_cases k
        · exfalso; have := hu0 s hsz; dsimp at hysk; omega
        · rfl
        · exact False.elim (hk2 rfl)
      subst hk1
      by_cases hi3 : i = 3
      · subst hi3
        rcases h3_ok with rfl | hle | hy0
        · exact False.elim (his rfl)
        · exact hle
        · exfalso; omega
      · linarith [hwA i hi3, hs_src i]
    · push Not at h3_ok
      rcases h3_ok with ⟨hs3, h3_gt, hys1_ne⟩
      rcases reach3P_to_perm hs_reach with ⟨τ, hτ3, hτ_le⟩
      refine invA3_rotate_to_three hpos hy_alloc hy_inv' τ hτ3 hτ_le
        (by linarith [hpos 3 1]) hs_src (fun i hi3 k hk2 hysk => ?_)
      have hk1 : k = 1 := by
        fin_cases k
        · exfalso; have := hu0 s hsz; dsimp at hysk; omega
        · rfl
        · exact False.elim (hk2 rfl)
      subst hk1
      linarith [hwA i hi3, hs_src i, hτ_le i hi3]
  -- Check whether any `s ≠ z` in `Reach3P w y` is globally unenvied:
  by_cases hex_ne : ∃ s : Fin 4, s ≠ z ∧ Reach3P w y s ∧
      (∀ i : Fin 4, typeVal (w i) (y s) ≤ typeVal (w i) (y i))
  · rcases hex_ne with ⟨s, hsz, hsr, hss⟩
    exact hclose_ne_z s hsz hsr hss
  · -- Otherwise, `z` is the unique globally unenvied source in `Reach3P w y`:
    let S₃ : Finset (Fin 4) := Finset.univ.filter (Reach3P w y)
    have hS₃_ne : S₃.Nonempty := ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ 3, Or.inl rfl⟩⟩
    rcases hy_closed_src S₃ hS₃_ne (fun u hu v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        reach3P_closed (Finset.mem_filter.mp hu).2 hv⟩) with ⟨s₀, hs₀S, hs₀_src⟩
    have hs₀_reach : Reach3P w y s₀ := (Finset.mem_filter.mp hs₀S).2
    have hs₀_eq_z : s₀ = z := by
      by_contra hne; exact hex_ne ⟨s₀, hne, hs₀_reach, hs₀_src⟩
    subst s₀
    rename' hs₀_src => hz_src
    rename' hs₀_reach => hz_reach
    have hno_other_src3 : ∀ u : Fin 4, u ≠ z → Reach3P w y u →
        ∃ v : Fin 4, typeVal (w v) (y v) < typeVal (w v) (y u) := by
      intro u huz hur
      by_contra hall; push Not at hall
      exact hex_ne ⟨u, huz, hur, hall⟩
    -- First try direct `+ e₂` on `z`:
    by_cases hz_direct : ∀ i : Fin 4, i ≠ z → ∀ k : Fin 3, k ≠ 2 → 1 ≤ y z k →
        (typeVal (w i) (y z) + w i 2) - w i k ≤ typeVal (w i) (y i)
    · exact invA3_add_direct hpos hy_alloc hy_inv' hz_src hz_direct
    · -- Direct `+ e₂` on `z` failed! Split on `z = 3` vs `z ≠ 3`:
      by_cases hz3 : z = 3
      · -- Subcase 1b(i): `z = 3`!
        subst hz3
        -- Since `z = 3` and `hno_other_src3`, no `u ∈ {0, 1, 2}` has `val_u(y u) ≤ val_u(y 3)`:
        -- Direct `+ e₂` on `3` failed for some `a ≠ 3` (`a ∈ {0, 1, 2}`): since `w a 2 < w a 1`,
        -- `k = 1` cannot fail, so `k = 0` failed for some `a ∈ {0, 1, 2}`!
        push Not at hz_direct
        rcases hz_direct with ⟨a, ha3, k_bad, hk2, hy3k, hbad⟩
        have hk0 : k_bad = 0 := by
          fin_cases k_bad
          · rfl
          · exfalso; have : w a ⟨1, by decide⟩ = w a 1 := rfl; linarith [hwA a ha3, hz_src a]
          · exact False.elim (hk2 rfl)
        subst hk0
        have hsA3 : sA ≠ 3 := by
          intro h; subst h; simp at hsA_mem
        have ha_mem : a ∈ ({0, 1, 2} : Finset (Fin 4)) := by
          fin_cases a <;> simp at ha3 ⊢
        have hsA_le_a : typeVal (w a) (y sA) ≤ typeVal (w a) (y a) := hsA_min a ha_mem
        -- Derive `y sA 1 + y sA 2 ≤ y 3 1 + y 3 2`:
        have hcnt_sA : (y sA 1 : ℤ) + (y sA 2 : ℤ) ≤ (y 3 1 : ℤ) + (y 3 2 : ℤ) := by
          have hv3 := hy_val_z a
          have hvs := hy_val_ne a sA hsA3
          have hd_ge : (y 3 1 : ℤ) ≤ (y sA 1 : ℤ) := by
            rcases hdu sA hsA3 with h1 | h2 <;> omega
          have hlt_a : ((y sA 1 : ℤ) - (y 3 1 : ℤ)) * w a 1 <
              ((y 3 2 : ℤ) + 1 - (y sA 2 : ℤ)) * w a 2 := by linarith
          have hmul_a : ((y sA 1 : ℤ) - (y 3 1 : ℤ)) * w a 2 ≤
              ((y sA 1 : ℤ) - (y 3 1 : ℤ)) * w a 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt (hwA a ha3)) (by omega)
          have hlt_w2 : ((y sA 1 : ℤ) - (y 3 1 : ℤ)) * w a 2 <
              ((y 3 2 : ℤ) + 1 - (y sA 2 : ℤ)) * w a 2 := lt_of_le_of_lt hmul_a hlt_a
          have hlt_z : (y sA 1 : ℤ) - (y 3 1 : ℤ) < (y 3 2 : ℤ) + 1 - (y sA 2 : ℤ) :=
            lt_of_mul_lt_mul_right hlt_w2 (le_of_lt (hpos a 2))
          omega
        -- Therefore `val_3(y sA) < val_3(y 3)`, so `sA` is globally unenvied!
        have hd_sA_ge : (y 3 1 : ℤ) ≤ (y sA 1 : ℤ) := by
          rcases hdu sA hsA3 with h1 | h2 <;> omega
        have hval3_sA_lt : typeVal (w 3) (y sA) < typeVal (w 3) (y 3) := by
          rw [hy_val_ne 3 sA hsA3, hy_val_z 3]
          have hm1 : ((y sA 1 : ℤ) - (y 3 1 : ℤ)) * w 3 1 ≤
              ((y sA 1 : ℤ) - (y 3 1 : ℤ)) * w 3 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt h3B) (by omega)
          have hm2 : ((y sA 1 : ℤ) - (y 3 1 : ℤ) + (y sA 2 : ℤ)) * w 3 2 ≤
              (y 3 2 : ℤ) * w 3 2 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos 3 2))
          linarith [hpos 3 0]
        have hsA_src : ∀ i : Fin 4, typeVal (w i) (y sA) ≤ typeVal (w i) (y i) := by
          intro i
          by_cases hi3 : i = 3
          · subst hi3; exact le_of_lt hval3_sA_lt
          · have hi_mem : i ∈ ({0, 1, 2} : Finset (Fin 4)) := by
              fin_cases i <;> simp at hi3 ⊢
            exact hsA_min i hi_mem
        -- Now prove direct `+ e₂` on `sA` succeeds (`3` does not envy `y sA + e₂` on `k = 1`!):
        refine invA3_add_direct hpos hy_alloc hy_inv' hsA_src (fun i hisA k hk2 hysk => ?_)
        have hk1 : k = 1 := by
          fin_cases k
          · exfalso; have := hu0 sA hsA3; dsimp at hysk; omega
          · rfl
          · exact False.elim (hk2 rfl)
        subst hk1
        by_cases hi3 : i = 3
        · subst hi3
          rw [hy_val_ne 3 sA hsA3, hy_val_z 3]
          by_cases hd_gt : (y 3 1 : ℤ) + 1 ≤ (y sA 1 : ℤ)
          · have hm1 : ((y sA 1 : ℤ) - 1 - (y 3 1 : ℤ)) * w 3 1 ≤
                ((y sA 1 : ℤ) - 1 - (y 3 1 : ℤ)) * w 3 2 :=
              mul_le_mul_of_nonneg_left (le_of_lt h3B) (by omega)
            have hm2 : ((y sA 1 : ℤ) - (y 3 1 : ℤ) + (y sA 2 : ℤ)) * w 3 2 ≤
                (y 3 2 : ℤ) * w 3 2 :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos 3 2))
            linarith [hpos 3 0]
          · -- `y sA 1 = y 3 1` (`d_{sA} = d_0`), so `y sA 2 ≤ y 3 2`!
            have hd_eq : y sA 1 = y 3 1 := by omega
            have hc_le : y sA 2 ≤ y 3 2 := by omega
            by_cases hc_lt : y sA 2 + 1 ≤ y 3 2
            · have hm2 : ((y sA 2 : ℤ) + 1) * w 3 2 ≤ (y 3 2 : ℤ) * w 3 2 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos 3 2))
              rw [hd_eq]; linarith [hpos 3 0, hpos 3 1]
            · -- `y sA 1 = y 3 1` and `y sA 2 = y 3 2`!
              have hc_eq : y sA 2 = y 3 2 := by omega
              -- If `w 3 2 - w 3 1 ≤ w 3 0`, done immediately; otherwise `w 3 2 > w 3 0` (`3 ∉ N₀`)!
              by_cases hw30 : w 3 2 - w 3 1 ≤ w 3 0
              · rw [hd_eq, hc_eq]; linarith
              · exfalso
                push Not at hw30
                -- `a ∉ N₀` (`w a 0 < w a 2`) and `3 ∉ N₀` (`w 3 0 < w 3 2`), while `2 ≤ |N₀|`!
                -- For every `p ∈ N₀`, `p ≠ 3` (so `p ∈ {0, 1, 2}`) and `val_p(y sA) < val_p(y 3) ≤ val_p(y p)`?
                -- Even simpler: for EVERY `u ∈ {0, 1, 2}`, `val_u(y sA) + w u 0 = val_u(y 3) ≤ val_u(y u)`,
                -- which at `u = sA` gives `val_{sA}(y sA) + w sA 0 ≤ val_{sA}(y sA)`, contradicting `0 < w sA 0`!!
                have h3_eq_sA : typeVal (w sA) (y 3) = typeVal (w sA) (y sA) + w sA 0 := by
                  rw [hy_val_z sA, hy_val_ne sA sA hsA3, hd_eq, hc_eq]; ring
                linarith [hz_src sA, h3_eq_sA, hpos sA 0]
        · linarith [hwA i hi3, hsA_src i]
      · -- Subcase 1b(ii): `z ≠ 3` (`z ∈ {0, 1, 2}`, so `w z 2 < w z 1`)!
        -- First establish `y z 1 + y z 2 ≤ y 3 1 + y 3 2 - 1` from `val_3(y z) ≤ val_3(y 3)`:
        have hd3_ge : (y z 1 : ℤ) ≤ (y 3 1 : ℤ) := by
          rcases hdu 3 (Ne.symm hz3) with h1 | h2 <;> omega
        have hz3_cnt : (y z 1 : ℤ) + (y z 2 : ℤ) + 1 ≤ (y 3 1 : ℤ) + (y 3 2 : ℤ) := by
          have hle3 := hz_src 3
          rw [hy_val_z 3, hy_val_ne 3 3 (Ne.symm hz3)] at hle3
          have hm1 : ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 1 ≤
              ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt h3B) (by omega)
          have hlt2 : ((y z 2 : ℤ) - (y 3 2 : ℤ)) * w 3 2 <
              ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 2 := by linarith [hpos 3 0]
          have hlt_z : (y z 2 : ℤ) - (y 3 2 : ℤ) < (y 3 1 : ℤ) - (y z 1 : ℤ) :=
            lt_of_mul_lt_mul_right hlt2 (le_of_lt (hpos 3 2))
          omega
        -- Key consequence of `hz3_cnt`: for EVERY `i ≠ 3`, `(val_i(y z) + w i 2) - w i 0 ≤ val_i(y 3)`.
        have hi_ok_at_3 : ∀ i : Fin 4, i ≠ 3 →
            (typeVal (w i) (y z) + w i 2) - w i 0 ≤ typeVal (w i) (y 3) := by
          intro i hi3
          rw [hy_val_z i, hy_val_ne i 3 (Ne.symm hz3)]
          have hm1 : ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w i 2 ≤
              ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w i 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt (hwA i hi3)) (by omega)
          have hm2 : ((y z 2 : ℤ) + 1 - (y 3 2 : ℤ)) * w i 2 ≤
              ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w i 2 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos i 2))
          linarith
        -- Split on whether any `a ∈ {0, 1, 2} \ {z}` violates `k = 0` on `y z + e₂`:
        by_cases hex_a : ∃ a : Fin 4, a ≠ 3 ∧ a ≠ z ∧
            typeVal (w a) (y a) < (typeVal (w a) (y z) + w a 2) - w a 0
        · -- Case β: `a ∈ A \ {z}` has `val_a(y a) < val_a(y z) + w a 2 - w a 0`!
          rcases hex_a with ⟨a, ha3, haz, ha_bad⟩
          have hwa0_lt : w a 0 < w a 2 := by linarith [hz_src a, ha_bad]
          have ha_lt_3 : typeVal (w a) (y a) < typeVal (w a) (y 3) :=
            lt_of_lt_of_le ha_bad (hi_ok_at_3 a ha3)
          have ha_reach : Reach3P w y a := Or.inr (Or.inl ⟨ha3, le_of_lt ha_lt_3⟩)
          -- Exact count equality `y 3 1 + y 3 2 = y z 1 + y z 2 + 1`:
          have h3_sum_eq : (y 3 1 : ℤ) + (y 3 2 : ℤ) = (y z 1 : ℤ) + (y z 2 : ℤ) + 1 := by
            have hda_ge : (y z 1 : ℤ) ≤ (y a 1 : ℤ) := by
              rcases hdu a haz with h1 | h2 <;> omega
            have hdiff_a3 : (y 3 1 : ℤ) ≤ (y a 1 : ℤ) + 1 := by
              rcases hdu a haz with h1 | h1 <;> rcases hdu 3 (Ne.symm hz3) with h2 | h2 <;> omega
            by_cases hc3_0 : y 3 2 = 0
            · have hacnt : (y a 1 : ℤ) + (y a 2 : ℤ) ≤ (y z 1 : ℤ) + (y z 2 : ℤ) := by
                have hvz := hy_val_z a; have hva := hy_val_ne a a haz
                have hlt1 : ((y a 1 : ℤ) - (y z 1 : ℤ)) * w a 1 <
                    ((y z 2 : ℤ) + 1 - (y a 2 : ℤ)) * w a 2 := by linarith [ha_bad]
                have hm1 : ((y a 1 : ℤ) - (y z 1 : ℤ)) * w a 2 ≤
                    ((y a 1 : ℤ) - (y z 1 : ℤ)) * w a 1 :=
                  mul_le_mul_of_nonneg_left (le_of_lt (hwA a ha3)) (by omega)
                have hlt_z : (y a 1 : ℤ) - (y z 1 : ℤ) < (y z 2 : ℤ) + 1 - (y a 2 : ℤ) :=
                  lt_of_mul_lt_mul_right (lt_of_le_of_lt hm1 hlt1) (le_of_lt (hpos a 2))
                omega
              by_cases hd3_le_da : (y 3 1 : ℤ) ≤ (y a 1 : ℤ)
              · omega
              · -- `y 3 1 = y a 1 + 1` and `y 3 2 = 0`: check `y a 2 = 0` cannot give `<`!
                -- Wait: if `y a 2 ≥ 1`, `hacnt` already gives `y a 1 + 1 ≤ y z 1 + y z 2`!
                by_cases hca_pos : 1 ≤ y a 2
                · omega
                · -- `y a 2 = 0` and `y 3 2 = 0` and `y 3 1 = y a 1 + 1`:
                  -- Then `y a 1 ≤ y z 1 + y z 2`, so `y 3 1 ≤ y z 1 + y z 2 + 1`!
                  omega
            · have hc3_pos : 1 ≤ y 3 2 := by omega
              have hefx_a3 := hy_efx a 3 2 hc3_pos
              rw [hy_val_ne a 3 (Ne.symm hz3), hy_val_ne a a haz] at hefx_a3
              have hvz := hy_val_z a; have hva := hy_val_ne a a haz
              have hsub : ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w a 1 <
                  ((y z 2 : ℤ) - (y 3 2 : ℤ) + 2) * w a 2 := by linarith [ha_bad, hefx_a3]
              have hm1 : ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w a 2 ≤
                  ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w a 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt (hwA a ha3)) (by omega)
              have hlt_z : (y 3 1 : ℤ) - (y z 1 : ℤ) < (y z 2 : ℤ) - (y 3 2 : ℤ) + 2 :=
                lt_of_mul_lt_mul_right (lt_of_le_of_lt hm1 hsub) (le_of_lt (hpos a 2))
              omega
          have hpareto3 : typeVal (w 3) (y 3) ≤ typeVal (w 3) (y z) + w 3 2 := by
            rw [hy_val_z 3, hy_val_ne 3 3 (Ne.symm hz3)]
            have hm : ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 1 ≤
                ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 2 :=
              mul_le_mul_of_nonneg_left (le_of_lt h3B) (by omega)
            have heq_c : (y z 2 : ℤ) + 1 - (y 3 2 : ℤ) = (y 3 1 : ℤ) - (y z 1 : ℤ) := by omega
            have hmc : ((y z 2 : ℤ) + 1 - (y 3 2 : ℤ)) * w 3 2 =
                ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 2 := by rw [heq_c]
            linarith [hpos 3 0]
          have hw30_lt : w 3 0 < w 3 2 := by
            have hle3 := hz_src 3
            rw [hy_val_z 3, hy_val_ne 3 3 (Ne.symm hz3)] at hle3
            have hm : ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 1 ≤
                ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 2 :=
              mul_le_mul_of_nonneg_left (le_of_lt h3B) (by omega)
            have heq_c : (y z 2 : ℤ) + 1 - (y 3 2 : ℤ) = (y 3 1 : ℤ) - (y z 1 : ℤ) := by omega
            have hmc : ((y z 2 : ℤ) + 1 - (y 3 2 : ℤ)) * w 3 2 =
                ((y 3 1 : ℤ) - (y z 1 : ℤ)) * w 3 2 := by rw [heq_c]
            have hw30_le : w 3 0 ≤ w 3 2 := by linarith
            exact lt_of_le_of_ne hw30_le (hstrict 3 (by decide : (0 : Fin 3) ≠ 2))
          -- Since `2 ≤ |N₀|`, `w a 0 < w a 2`, and `w 3 0 < w 3 2`, every `p ∉ {a, 3}` has `w p 2 < w p 0`:
          have hN₀_other : ∀ p : Fin 4, p ≠ a → p ≠ 3 → w p 2 < w p 0 := by
            intro p hpa hp3
            by_contra hp_le; push Not at hp_le
            let N₀set := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
            have hsub : N₀set ⊆ ((Finset.univ.erase 3).erase a).erase p := by
              intro q hq
              have hqN := (Finset.mem_filter.mp hq).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ q⟩⟩⟩
              · intro h; subst h; linarith [hqN.2]
              · intro h; subst h; linarith [hqN.2]
              · intro h; subst h; linarith [hqN.2]
            have hcard : ((((Finset.univ : Finset (Fin 4)).erase 3).erase a).erase p).card = 1 := by
              rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
              · simp
              · exact Finset.mem_univ 3
              · exact Finset.mem_erase.mpr ⟨ha3, Finset.mem_univ a⟩
              · exact Finset.mem_erase.mpr ⟨hpa, Finset.mem_erase.mpr ⟨hp3, Finset.mem_univ p⟩⟩
            have hle1 := le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
            change 2 ≤ N₀set.card at hN₀; omega
          -- No strict 2-cycle helper from `hy_max`:
          have hno_2cyc : ∀ u v : Fin 4,
              typeVal (w u) (y u) < typeVal (w u) (y v) →
              typeVal (w v) (y u) ≤ typeVal (w v) (y v) := by
            intro u v huv
            by_contra hvu; push Not at hvu
            have huv_ne : u ≠ v := fun h => by subst h; exact lt_irrefl _ huv
            let τ2 : Equiv.Perm (Fin 4) := Equiv.swap u v
            have hle2 : ∀ i : Fin 4, typeVal (w i) (y i) ≤ typeVal (w i) (y (τ2 i)) := by
              intro i
              by_cases hiu : i = u
              · subst hiu; simp [τ2, le_of_lt huv]
              · by_cases hiv : i = v
                · subst hiv; simp [τ2, le_of_lt hvu]
                · simp [τ2, Equiv.swap_apply_of_ne_of_ne hiu hiv]
            have hlt_sum : (∑ i : Fin 4, typeVal (w i) (y i)) <
                ∑ i : Fin 4, typeVal (w i) (y (τ2 i)) :=
              Finset.sum_lt_sum (fun i _ => hle2 i) ⟨u, Finset.mem_univ u, by simpa [τ2] using huv⟩
            exact not_lt_of_ge (hy_max τ2 hle2) hlt_sum
          by_cases hza : typeVal (w z) (y z) ≤ typeVal (w z) (y a)
          · -- 2-step chain `z → a → 3` wins!
            have h2r : Reach3P w y z :=
              Or.inr (Or.inr (Or.inl ⟨a, hz3, ha3, haz.symm, hza, le_of_lt ha_lt_3⟩))
            let τ : Equiv.Perm (Fin 4) := (Equiv.swap a 3).trans (Equiv.swap z a)
            have hτ3 : τ 3 = z := by
              dsimp [τ]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
            have hτz : τ z = a := by
              dsimp [τ]; rw [Equiv.swap_apply_of_ne_of_ne haz.symm hz3, Equiv.swap_apply_left]
            have hτa : τ a = 3 := by
              dsimp [τ]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hz3) ha3.symm]
            have hτ_le : ∀ i : Fin 4, i ≠ 3 → typeVal (w i) (y i) ≤ typeVal (w i) (y (τ i)) := by
              intro i hi3
              by_cases hiz : i = z
              · subst hiz; rw [hτz]; exact hza
              · by_cases hia : i = a
                · subst hia; rw [hτa]; exact le_of_lt ha_lt_3
                · have h1 : τ i = i := by
                    dsimp [τ]
                    rw [Equiv.swap_apply_of_ne_of_ne hia hi3, Equiv.swap_apply_of_ne_of_ne hiz hia]
                  rw [h1]
            refine invA3_rotate_to_three hpos hy_alloc hy_inv' τ hτ3 hτ_le hpareto3 hz_src
              (fun i hi3 k hk2 hyzk => ?_)
            fin_cases k
            · have hw0 : w i ⟨0, by decide⟩ = w i 0 := rfl; rw [hw0]
              by_cases hia : i = a
              · subst hia; rw [hτa]; exact hi_ok_at_3 i hi3
              · have hwi0 : w i 2 < w i 0 := hN₀_other i hia hi3
                linarith [hz_src i, hτ_le i hi3]
            · have hw1 : w i ⟨1, by decide⟩ = w i 1 := rfl; rw [hw1]
              linarith [hwA i hi3, hz_src i, hτ_le i hi3]
            · exact False.elim (hk2 rfl)
          · -- `val_z(y a) < val_z(y z)`: someone strictly envies `a`, must be the 4th agent `b`!
            push Not at hza
            rcases hno_other_src3 a haz ha_reach with ⟨b, hb_lt_a⟩
            have hba : b ≠ a := fun h => by rw [h] at hb_lt_a; exact lt_irrefl _ hb_lt_a
            have hbz : b ≠ z := fun h => by rw [h] at hb_lt_a; linarith
            have hb3 : b ≠ 3 := fun h => by
              rw [h] at hb_lt_a; linarith [hno_2cyc a 3 ha_lt_3]
            have hb_reach : Reach3P w y b :=
              Or.inr (Or.inr (Or.inl ⟨a, hb3, ha3, hba, le_of_lt hb_lt_a, le_of_lt ha_lt_3⟩))
            rcases hno_other_src3 b hbz hb_reach with ⟨v', hv'_lt_b⟩
            have hv'b : v' ≠ b := fun h => by rw [h] at hv'_lt_b; exact lt_irrefl _ hv'_lt_b
            have hv'a : v' ≠ a := fun h => by rw [h] at hv'_lt_b; linarith [hno_2cyc b a hb_lt_a]
            have hv'3 : v' ≠ 3 := by
              intro h; subst v'
              -- Strict 3-cycle `b → a → 3 → b` contradicts `hy_max`!
              let τ3 : Equiv.Perm (Fin 4) := (Equiv.swap a 3).trans (Equiv.swap b a)
              have hτ3_b : τ3 b = a := by
                dsimp [τ3]; rw [Equiv.swap_apply_of_ne_of_ne hba hb3, Equiv.swap_apply_left]
              have hτ3_a : τ3 a = 3 := by
                dsimp [τ3]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb3.symm ha3.symm]
              have hτ3_3 : τ3 3 = b := by
                dsimp [τ3]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
              have hle3 : ∀ i : Fin 4, typeVal (w i) (y i) ≤ typeVal (w i) (y (τ3 i)) := by
                intro i
                by_cases hib : i = b
                · subst hib; rw [hτ3_b]; exact le_of_lt hb_lt_a
                · by_cases hia : i = a
                  · subst hia; rw [hτ3_a]; exact le_of_lt ha_lt_3
                  · by_cases hi3 : i = 3
                    · subst hi3; rw [hτ3_3]; exact le_of_lt hv'_lt_b
                    · have h1 : τ3 i = i := by
                        dsimp [τ3]
                        rw [Equiv.swap_apply_of_ne_of_ne hia hi3, Equiv.swap_apply_of_ne_of_ne hib hia]
                      rw [h1]
              have hlt_sum : (∑ i : Fin 4, typeVal (w i) (y i)) <
                  ∑ i : Fin 4, typeVal (w i) (y (τ3 i)) :=
                Finset.sum_lt_sum (fun i _ => hle3 i) ⟨b, Finset.mem_univ b, by rw [hτ3_b]; exact hb_lt_a⟩
              exact not_lt_of_ge (hy_max τ3 hle3) hlt_sum
            have hv'z : v' = z := by omega
            subst v'
            -- 3-step chain `z → b → a → 3` wins!
            let τ4 : Equiv.Perm (Fin 4) :=
              ((Equiv.swap a 3).trans (Equiv.swap b a)).trans (Equiv.swap z b)
            have hτ4_3 : τ4 3 = z := by
              dsimp [τ4]; rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
            have hτ4_z : τ4 z = b := by
              dsimp [τ4]
              rw [Equiv.swap_apply_of_ne_of_ne haz.symm hz3,
                Equiv.swap_apply_of_ne_of_ne hbz.symm haz.symm, Equiv.swap_apply_left]
            have hτ4_b : τ4 b = a := by
              dsimp [τ4]
              rw [Equiv.swap_apply_of_ne_of_ne hba hb3, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne haz hba.symm]
            have hτ4_a : τ4 a = 3 := by
              dsimp [τ4]
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb3.symm ha3.symm,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hz3) hb3.symm]
            have hτ4_le : ∀ i : Fin 4, i ≠ 3 → typeVal (w i) (y i) ≤ typeVal (w i) (y (τ4 i)) := by
              intro i hi3
              by_cases hiz : i = z
              · subst hiz; rw [hτ4_z]; exact le_of_lt hv'_lt_b
              · by_cases hib : i = b
                · subst hib; rw [hτ4_b]; exact le_of_lt hb_lt_a
                · by_cases hia : i = a
                  · subst hia; rw [hτ4_a]; exact le_of_lt ha_lt_3
                  · exfalso; omega
            refine invA3_rotate_to_three hpos hy_alloc hy_inv' τ4 hτ4_3 hτ4_le hpareto3 hz_src
              (fun i hi3 k hk2 hyzk => ?_)
            fin_cases k
            · have hw0 : w i ⟨0, by decide⟩ = w i 0 := rfl; rw [hw0]
              by_cases hia : i = a
              · subst hia; rw [hτ4_a]; exact hi_ok_at_3 i hi3
              · have hwi0 : w i 2 < w i 0 := hN₀_other i hia hi3
                linarith [hz_src i, hτ4_le i hi3]
            · have hw1 : w i ⟨1, by decide⟩ = w i 1 := rfl; rw [hw1]
              linarith [hwA i hi3, hz_src i, hτ4_le i hi3]
            · exact False.elim (hk2 rfl)
        · -- Case α: no `a ∈ {0, 1, 2} \ {z}` violates `k = 0` on `y z + e₂`!
          push Not at hex_a
          -- Since direct `+ e₂` on `z` failed, agent `3` must violate `k = 0` or `k = 1`, giving `val_3(y 3) < val_3(y z) + w 3 2`:
          have hpareto3 : typeVal (w 3) (y 3) ≤ typeVal (w 3) (y z) + w 3 2 := by
            push Not at hz_direct
            rcases hz_direct with ⟨i_bad, hi_ne_z, k_bad, hk2, hyzk, hbad⟩
            by_cases hi3 : i_bad = 3
            · subst hi3; linarith [hpos 3 k_bad]
            · exfalso
              fin_cases k_bad
              · have hw0 : w i_bad ⟨0, by decide⟩ = w i_bad 0 := rfl
                rw [hw0] at hbad; linarith [hex_a i_bad hi3 hi_ne_z]
              · have hw1 : w i_bad ⟨1, by decide⟩ = w i_bad 1 := rfl
                rw [hw1] at hbad; linarith [hwA i_bad hi3, hz_src i_bad]
              · exact hk2 rfl
          rcases reach3P_to_perm hz_reach with ⟨τ, hτ3, hτ_le⟩
          by_cases hz_ok : (typeVal (w z) (y z) + w z 2) - w z 0 ≤ typeVal (w z) (y (τ z))
          · refine invA3_rotate_to_three hpos hy_alloc hy_inv' τ hτ3 hτ_le hpareto3 hz_src
              (fun i hi3 k hk2 hyzk => ?_)
            fin_cases k
            · have hw0 : w i ⟨0, by decide⟩ = w i 0 := rfl; rw [hw0]
              by_cases hiz : i = z
              · subst hiz; exact hz_ok
              · exact le_trans (hex_a i hi3 hiz) (hτ_le i hi3)
            · have hw1 : w i ⟨1, by decide⟩ = w i 1 := rfl; rw [hw1]
              linarith [hwA i hi3, hz_src i, hτ_le i hi3]
            · exact False.elim (hk2 rfl)
          · -- `val_z(y z) ≤ val_z(y (τ z)) < (val_z(y z) + w z 2) - w z 0 ≤ val_z(y 3)`:
            -- so `1`-step `τ1 = Equiv.swap z 3` (`τ1 z = 3`) wins immediately!
            push Not at hz_ok
            have hz_le_3 : typeVal (w z) (y z) ≤ typeVal (w z) (y 3) :=
              le_trans (hτ_le z hz3) (le_of_lt (lt_of_lt_of_le hz_ok (hi_ok_at_3 z hz3)))
            let τ1 : Equiv.Perm (Fin 4) := Equiv.swap z 3
            have hτ1_3 : τ1 3 = z := Equiv.swap_apply_right z 3
            have hτ1_le : ∀ i : Fin 4, i ≠ 3 → typeVal (w i) (y i) ≤ typeVal (w i) (y (τ1 i)) := by
              intro i hi3
              by_cases hiz : i = z
              · subst hiz; simp [τ1, hz_le_3]
              · simp [τ1, Equiv.swap_apply_of_ne_of_ne hiz hi3]
            refine invA3_rotate_to_three hpos hy_alloc hy_inv' τ1 hτ1_3 hτ1_le hpareto3 hz_src
              (fun i hi3 k hk2 hyzk => ?_)
            fin_cases k
            · have hw0 : w i ⟨0, by decide⟩ = w i 0 := rfl; rw [hw0]
              by_cases hiz : i = z
              · subst hiz; simpa [τ1] using hi_ok_at_3 i hi3
              · exact le_trans (hex_a i hi3 hiz) (hτ1_le i hi3)
            · have hw1 : w i ⟨1, by decide⟩ = w i 1 := rfl; rw [hw1]
              linarith [hwA i hi3, hz_src i, hτ1_le i hi3]
            · exact False.elim (hk2 rfl)

/-- **Unconditional Complete `EFX₀` Existence at `m₀ = 1` when `|A| = 3`** (`A = {0, 1, 2}`, `B = {3}`). -/
theorem exists_one_zero_of_cardA_eq_three
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hN₀ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1) (h2A : w 2 2 < w 2 1) (h3B : w 3 1 < w 3 2)
    (M₁ M₂ : ℕ) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x := by
  have hq : ∀ q : ℕ, ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else q) x ∧
      InvA3 w x := by
    intro q
    induction q with
    | zero => exact invA3_base hpos M₁
    | succ q ih =>
      rcases ih with ⟨x, hx_alloc, hx_inv⟩
      rcases invA3_step_e2 hpos hstrict hN₀ h0A h1A h2A h3B hx_alloc hx_inv with
        ⟨x', hx'_alloc, hx'_inv⟩
      refine ⟨x', ?_, hx'_inv⟩
      intro k
      have hk := hx'_alloc k
      fin_cases k <;> simpa using hk
  rcases hq M₂ with ⟨x, hx_alloc, hx_efx, _⟩
  exact ⟨x, hx_alloc, hx_efx⟩

/-- **Unconditional Complete `EFX₀` Existence at `m₀ = 1` when `|A| = 1`** (`A = {0}`, `B = {1, 2, 3}`):
reduces to `exists_one_zero_of_cardA_eq_three` via `1 ↔ 2` good-type swap and agent reversal
`rev i = ⟨3 - i.val, _⟩`. -/
theorem exists_one_zero_of_cardA_eq_one
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hN₀ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (h0A : w 0 2 < w 0 1) (h1B : w 1 1 < w 1 2) (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (M₁ M₂ : ℕ) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x := by
  let rev : Equiv.Perm (Fin 4) :=
    { toFun := fun i => ⟨3 - i.val, by omega⟩
      invFun := fun i => ⟨3 - i.val, by omega⟩
      left_inv := fun i => by ext; dsimp; omega
      right_inv := fun i => by ext; dsimp; omega }
  let sw : Fin 3 → Fin 3 := fun k => if k = 0 then 0 else if k = 1 then 2 else 1
  have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
  let w' : Fin 4 → Fin 3 → ℤ := fun i k => w (rev i) (sw k)
  have hpos' : IsPosTypeProfile w' := fun i k => hpos (rev i) (sw k)
  have hstrict' : IsStrictTypeOrder w' := by
    intro i a b hab
    exact hstrict (rev i) (fun hEq => hab (by
      have := congrArg sw hEq; rwa [hsw_inv, hsw_inv] at this))
  have hN₀' : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card =
        (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card := by
      rw [← Finset.card_map rev.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, w', sw]
      constructor
      · rintro ⟨i, ⟨h20, h10⟩, rfl⟩; exact ⟨h10, h20⟩
      · rintro ⟨h10, h20⟩; refine ⟨rev.symm j, ?_, by simp⟩
        have hr : rev (rev.symm j) = j := rev.apply_symm_apply j
        rw [hr]; exact ⟨h20, h10⟩
    rw [hcard_eq]; exact hN₀
  rcases exists_one_zero_of_cardA_eq_three hpos' hstrict' hN₀'
    (by dsimp [w', rev, sw]; exact h3B)
    (by dsimp [w', rev, sw]; exact h2B)
    (by dsimp [w', rev, sw]; exact h1B)
    (by dsimp [w', rev, sw]; exact h0A)
    M₂ M₁ with ⟨y, hy_alloc, hy_efx⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y (rev.symm i) (sw k)
  have hval : ∀ i j : Fin 4,
      typeVal (w i) (x j) = typeVal (w' (rev.symm i)) (y (rev.symm j)) := by
    intro i j
    have hi : rev (rev.symm i) = i := rev.apply_symm_apply i
    rw [typeVal_fin3, typeVal_fin3]; dsimp [x, w', sw]; rw [hi]; ring
  refine ⟨x, ?_, ?_⟩
  · intro k
    change (∑ i : Fin 4, y (rev.symm i) (sw k)) = _
    rw [Equiv.sum_comp rev.symm (fun l => y l (sw k))]
    have hk := hy_alloc (sw k)
    fin_cases k <;> simpa [sw] using hk
  · intro i j k hxk
    rw [hval i j, hval i i]
    have h : typeVal (w' (rev.symm i)) (y (rev.symm j)) - w (rev (rev.symm i)) (sw (sw k)) ≤
        typeVal (w' (rev.symm i)) (y (rev.symm i)) := hy_efx (rev.symm i) (rev.symm j) (sw k) hxk
    have hi : rev (rev.symm i) = i := rev.apply_symm_apply i
    rwa [hsw_inv k, hi] at h

end OneZeroSkewed

end TruthMines.AdditiveEFX

