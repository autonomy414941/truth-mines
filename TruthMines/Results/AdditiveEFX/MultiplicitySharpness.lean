/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.AdditiveEFX.MultiplicityProfile
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm

/-!
# Exact Count-`n` Complete `EFX₀` Allocations Across All `n ≥ 1` and `m ≥ n + 1`

Neoh and Teh (*AAAI 2025*, `arXiv:2504.03951`) studied the minimum number of complete labelled EFX
allocations (Definition 2.2, matching strong zero-tolerant `IsEFX0`) across fair-division instances
with `n` agents and `m` indivisible goods under monotone valuations (Conjecture 6.1: *"With `n`
agents, there are at least `n` EFX allocations"*). While non-additive submodular counterexamples
(`arXiv:2604.18216`) refute general monotone EFX existence for `n ≥ 3`, the additive multiplicity
question remains active on both bounds. On the upper-bound side—realizing instances with as few
complete `EFX₀` allocations as possible—previously proved general bounds established:

- exact minimum `n! / (n - m)!` for `m ≤ n` (Neoh–Teh Proposition 3.5);
- exact minimum `n` (both lower and upper bounds) for `m = n + 1` (Neoh–Teh Proposition 3.6);
- upper bound `n²` via an additive construction for `m = n + 2` (Neoh–Teh Theorem 3.7, reporting an
  empirical random-search upper bound of `14` at `n = 5, m = 7`), alongside the general lower bound
  `n` at `m = n + 2` (Neoh–Teh Theorem 3.8);
- exact minimum `n!` for identical valuations with `m ≥ n` (Neoh–Teh Theorem 3.13), yielding the
  general upper bound `n!` for arbitrary `m ≥ n` (Neoh–Teh Corollary 3.14);
- exact upper bound `3` for `n = 3, m ≥ 4` (Bratby 2026) and computer-enumerated finite witnesses
  for `n = 4, 5 ≤ m ≤ 10` and `(5, 8)` (Flanagan 2026; Pullagurla `Zenodo 24615834`).

Building on `sharpPosProfile n m` from `TruthMines.Results.AdditiveEFX.MultiplicityProfile`, this module
proves the converse uniqueness theorem (`eq_sharpAssign_of_isEFX0`) and the two-parameter exact
count-`n` theorems—both for item assignments and for complete bundle partitions
(`IsCompleteAllocation X ∧ IsEFX0 v X`)—across **all `n ≥ 1` and all `m ≥ n + 1`**, improving
Neoh–Teh's general `n!` upper bound (Corollary 3.14) and `m = n + 2` `n²` upper bound (Theorem 3.7)
to `n`, where `m = n + 2` matches Neoh–Teh's lower bound `n` (Theorem 3.8).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open TruthMines.Core.GameTheory.AdditiveEFX

namespace TruthMines.Results.AdditiveEFX

section MultiplicitySharpness

private theorem bundleVal_zero_subset_insert_coin_erase {n m : ℕ} (hn2 : 2 ≤ n) (hm : n + 1 ≤ m)
    {e : Fin m} (he : e ∈ sharpNativePack0 n m)
    {S : Finset (Fin m)}
    (hS : S ⊆ insert (sharpCoinItem hm) ((sharpNativePack0 n m).erase e)) :
    bundleVal (sharpPosProfile n m ⟨0, by omega⟩) S ≤
      ((m - (n + 1) : ℕ) : ℤ) * sharpScaleB n m + 1 := by
  let v := sharpPosProfile n m
  have hnn := (isPosProfile_sharpPosProfile n m).isNonnegProfile
  have hcoin_not_pack : sharpCoinItem hm ∉ sharpNativePack0 n m := by
    intro hm_c
    rcases (Finset.mem_filter.mp hm_c).2 with h0 | hge
    · simp [sharpCoinItem] at h0; omega
    · simp [sharpCoinItem] at hge
  have hcoin_not_er : sharpCoinItem hm ∉ (sharpNativePack0 n m).erase e :=
    fun hm_e => hcoin_not_pack (Finset.erase_subset e _ hm_e)
  have hmono := bundleVal_mono (hnn ⟨0, by omega⟩) hS
  rw [bundleVal_insert _ hcoin_not_er,
    bundleVal_zero_subset_nativePack hn2 (Finset.erase_subset e _)] at hmono
  have hcard_er : ((sharpNativePack0 n m).erase e).card = m - (n + 1) := by
    have h1 := Finset.card_erase_of_mem he
    have h2 := card_sharpNativePack0 hm
    omega
  have hvc : v ⟨0, by omega⟩ (sharpCoinItem hm) = 1 := by
    have hn1 : ¬ n ≤ 1 := by omega
    have hn0 : n ≠ 0 := by omega
    unfold v sharpPosProfile sharpCoinItem
    simp [hn1, hn0]
  rw [hcard_er] at hmono
  change bundleVal (v ⟨0, by omega⟩) S ≤ _
  linarith

private theorem sharpScaleM_le_specialist_core {n m : ℕ} (hn2 : 2 ≤ n) (hm : n + 1 ≤ m)
    {i : Fin n} (hi : i.val ≠ 0) (j : Fin n) :
    sharpScaleM m ≤ sharpPosProfile n m i (sharpCoreItem hm j) := by
  have hn1 : ¬ n ≤ 1 := by omega
  have hM_pos : 0 < sharpScaleM m := sharpScaleM_pos m
  have hB_pos : 0 < sharpScaleB n m := sharpScaleB_pos n m
  unfold sharpPosProfile sharpCoreItem
  simp only [hn1, hi, ↓reduceIte]
  by_cases hji : j.val = i.val
  · simp only [hji, ↓reduceIte]
    have hB_def : sharpScaleB n m = ((n : ℤ) + 2) * sharpScaleM m := rfl
    have hk_nn : (0 : ℤ) ≤ ((m - (n + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
    nlinarith
  · simp only [hji, j.isLt, ↓reduceIte]
    have hbd := (cyclicCoreRank_bounds i.isLt j.isLt (Ne.symm hji)).1
    exact le_mul_of_one_le_left (le_of_lt hM_pos) hbd

private theorem zero_core_lower_bound {n m : ℕ} (hn2 : 2 ≤ n) (hm : n + 1 ≤ m)
    {j : Fin n} (hj : j.val ≠ 0) :
    ((m - (n + 1) : ℕ) : ℤ) * sharpScaleB n m + 3 * sharpScaleM m ≤
      sharpPosProfile n m ⟨0, by omega⟩ (sharpCoreItem hm j) := by
  have hn1 : ¬ n ≤ 1 := by omega
  have hM_pos : 0 < sharpScaleM m := sharpScaleM_pos m
  have hval : sharpPosProfile n m ⟨0, by omega⟩ (sharpCoreItem hm j) =
      (((m - (n + 1) : ℕ) : ℤ) + 1) * sharpScaleB n m - (j.val : ℤ) * sharpScaleM m := by
    unfold sharpPosProfile sharpCoreItem
    simp [hn1, hj, j.isLt]
  have hgj_le : (j.val : ℤ) * sharpScaleM m ≤ ((n : ℤ) - 1) * sharpScaleM m :=
    mul_le_mul_of_nonneg_right (by have := j.isLt; omega) (le_of_lt hM_pos)
  have hB_def : sharpScaleB n m = ((n : ℤ) + 2) * sharpScaleM m := rfl
  rw [hval]
  nlinarith

/-- **Uniqueness of Canonical Floating-Marker Assignments**:
For `1 ≤ n` and `n + 1 ≤ m`, every item assignment `a : Fin m → Fin n` whose induced complete
allocation `allocOfAssign a` is `EFX₀` for `sharpPosProfile n m` equals
`sharpAssign n m hn (a (sharpCoinItem hm))`. -/
theorem eq_sharpAssign_of_isEFX0 {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m)
    {a : Fin m → Fin n} (hefx : IsEFX0 (sharpPosProfile n m) (allocOfAssign a)) :
    a = sharpAssign n m hn (a (sharpCoinItem hm)) := by
  by_cases hn2 : 2 ≤ n
  · let v := sharpPosProfile n m
    let X := allocOfAssign a
    have hnn : IsNonnegProfile v := (isPosProfile_sharpPosProfile n m).isNonnegProfile
    have hn1 : ¬ n ≤ 1 := by omega
    have hM_pos : 0 < sharpScaleM m := sharpScaleM_pos m
    have hB_pos : 0 < sharpScaleB n m := sharpScaleB_pos n m
    have hM_def : sharpScaleM m = 2 * (m : ℤ) + 4 := rfl
    have hB_def : sharpScaleB n m = ((n : ℤ) + 2) * sharpScaleM m := rfl
    -- Step 1: `coreMap : j ↦ a (sharpCoreItem hm j)` is injective, hence a permutation.
    let coreMap : Fin n → Fin n := fun j => a (sharpCoreItem hm j)
    have hCoreInj : Function.Injective coreMap := by
      by_contra hnot_inj
      have hnot_surj : ¬ Function.Surjective coreMap :=
        fun hsurj => hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
      unfold Function.Injective at hnot_inj
      unfold Function.Surjective at hnot_surj
      push Not at hnot_inj hnot_surj
      rcases hnot_inj with ⟨j₁, j₂, hEq_s, hj₁₂⟩
      rcases hnot_surj with ⟨q, hq_miss⟩
      let s : Fin n := coreMap j₁
      have hj₁_mem : sharpCoreItem hm j₁ ∈ X s := (mem_allocOfAssign a s _).mpr rfl
      have hj₂_mem : sharpCoreItem hm j₂ ∈ X s := (mem_allocOfAssign a s _).mpr hEq_s.symm
      have hcj_ne : sharpCoreItem hm j₁ ≠ sharpCoreItem hm j₂ := fun h =>
        hj₁₂ (Fin.ext (by simpa [sharpCoreItem] using congrArg Fin.val h))
      have hXq_nc : X q ⊆ sharpNonCoreSet n m := by
        intro x hx
        rw [mem_allocOfAssign] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        push Not at hlt
        have hc : coreMap ⟨x.val, hlt⟩ = q := by
          dsimp [coreMap, sharpCoreItem]
          exact hx
        exact hq_miss ⟨x.val, hlt⟩ hc
      by_cases hq0 : q.val = 0
      · have hq_eq : q = ⟨0, hn⟩ := Fin.ext hq0
        rw [hq_eq] at hXq_nc
        have hc0_pack : sharpCoreItem hm ⟨0, hn⟩ ∈ sharpNativePack0 n m :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        have hXq_sub : X ⟨0, hn⟩ ⊆
            insert (sharpCoinItem hm) ((sharpNativePack0 n m).erase (sharpCoreItem hm ⟨0, hn⟩)) := by
          intro x hx
          have hnx : n ≤ x.val := (Finset.mem_filter.mp (hXq_nc hx)).2
          by_cases hxn : x.val = n
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hxn))
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_, ?_⟩))
            · intro hEq0
              have hv := congrArg Fin.val hEq0
              simp [sharpCoreItem] at hv
              omega
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩
        have hown_ub := bundleVal_zero_subset_insert_coin_erase hn2 hm hc0_pack hXq_sub
        by_cases hj₁0 : j₁.val = 0
        · have hj₂0 : j₂.val ≠ 0 := fun h => hj₁₂ (Fin.ext (hj₁0.trans h.symm))
          have hmem_er : sharpCoreItem hm j₂ ∈ (X s).erase (sharpCoreItem hm j₁) :=
            Finset.mem_erase.mpr ⟨hcj_ne.symm, hj₂_mem⟩
          have hlb := zero_core_lower_bound hn2 hm hj₂0
          have her_lb : v ⟨0, hn⟩ (sharpCoreItem hm j₂) ≤
              bundleVal (v ⟨0, hn⟩) ((X s).erase (sharpCoreItem hm j₁)) := by
            simpa using bundleVal_mono (hnn ⟨0, hn⟩) (Finset.singleton_subset_iff.mpr hmem_er)
          have hef := hefx ⟨0, hn⟩ s (sharpCoreItem hm j₁) hj₁_mem
          linarith
        · have hmem_er : sharpCoreItem hm j₁ ∈ (X s).erase (sharpCoreItem hm j₂) :=
            Finset.mem_erase.mpr ⟨hcj_ne, hj₁_mem⟩
          have hlb := zero_core_lower_bound hn2 hm hj₁0
          have her_lb : v ⟨0, hn⟩ (sharpCoreItem hm j₁) ≤
              bundleVal (v ⟨0, hn⟩) ((X s).erase (sharpCoreItem hm j₂)) := by
            simpa using bundleVal_mono (hnn ⟨0, hn⟩) (Finset.singleton_subset_iff.mpr hmem_er)
          have hef := hefx ⟨0, hn⟩ s (sharpCoreItem hm j₂) hj₂_mem
          linarith
      · have hown_ub := bundleVal_specialist_subset_nonCore hn2 hq0 hXq_nc
        have hmem_er : sharpCoreItem hm j₁ ∈ (X s).erase (sharpCoreItem hm j₂) :=
          Finset.mem_erase.mpr ⟨hcj_ne, hj₁_mem⟩
        have hlb := sharpScaleM_le_specialist_core hn2 hm hq0 j₁
        have her_lb : v q (sharpCoreItem hm j₁) ≤
            bundleVal (v q) ((X s).erase (sharpCoreItem hm j₂)) := by
          simpa using bundleVal_mono (hnn q) (Finset.singleton_subset_iff.mpr hmem_er)
        have hef := hefx q s (sharpCoreItem hm j₂) hj₂_mem
        linarith
    let eCore : Equiv.Perm (Fin n) :=
      Equiv.ofBijective coreMap (Finite.injective_iff_bijective.mp hCoreInj)
    let π : Equiv.Perm (Fin n) := eCore.symm
    have ha_core : ∀ j : Fin n, a (sharpCoreItem hm j) = eCore j := fun _ => rfl
    have hpi_mem : ∀ i : Fin n, sharpCoreItem hm (π i) ∈ X i := by
      intro i
      rw [mem_allocOfAssign]
      exact eCore.apply_symm_apply i
    have hXi_sub : ∀ i : Fin n,
        X i ⊆ insert (sharpCoreItem hm (π i)) (sharpNonCoreSet n m) := by
      intro i x hx
      rw [mem_allocOfAssign] at hx
      by_cases hlt : x.val < n
      · have hxc : x = sharpCoreItem hm ⟨x.val, hlt⟩ := Fin.ext rfl
        have heq : eCore ⟨x.val, hlt⟩ = i := by
          rw [← ha_core, ← hxc, hx]
        have hpi_eq : (⟨x.val, hlt⟩ : Fin n) = π i := by
          dsimp [π]; rw [← heq, eCore.symm_apply_apply]
        exact Finset.mem_insert.mpr (Or.inl (hxc.trans (congrArg (sharpCoreItem hm) hpi_eq)))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    -- Step 2: Any specialist trophy `j` (`j.val ≠ 0`) assigned to `s ≠ j` sits in a singleton.
    have hSingMisplaced : ∀ {j s : Fin n}, j.val ≠ 0 → π s = j → s ≠ j →
        X s = {sharpCoreItem hm j} := by
      intro j s hj0 hpis hsj
      apply Finset.Subset.antisymm
      · intro y hy
        rw [Finset.mem_singleton]
        by_contra hne_y
        have hmem_er : sharpCoreItem hm j ∈ (X s).erase y :=
          Finset.mem_erase.mpr ⟨Ne.symm hne_y, hpis ▸ hpi_mem s⟩
        have her_lb : v j (sharpCoreItem hm j) ≤ bundleVal (v j) ((X s).erase y) := by
          simpa using bundleVal_mono (hnn j) (Finset.singleton_subset_iff.mpr hmem_er)
        have hvjj : v j (sharpCoreItem hm j) =
            (((m - (n + 1) : ℕ) : ℤ) + 2) * sharpScaleB n m := by
          unfold v sharpPosProfile sharpCoreItem
          simp [hn1, hj0]
        have hpij_ne : π j ≠ j := fun hEq => hsj (π.injective (hpis.trans hEq.symm))
        have hown_ub := bundleVal_specialist_subset_insert_core hn2 hm hj0 hpij_ne (hXi_sub j)
        have hrk_ub := (cyclicCoreRank_bounds j.isLt (π j).isLt (Fin.val_ne_of_ne hpij_ne.symm)).2
        have hrk_mul : cyclicCoreRank n j.val (π j).val * sharpScaleM m ≤
            ((n : ℤ) - 1) * sharpScaleM m :=
          mul_le_mul_of_nonneg_right hrk_ub (le_of_lt hM_pos)
        have hk_nn : (0 : ℤ) ≤ ((m - (n + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
        have h2B : 2 * sharpScaleB n m ≤
            (((m - (n + 1) : ℕ) : ℤ) + 2) * sharpScaleB n m :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hB_pos)
        have hef := hefx j s y hy
        nlinarith
      · exact Finset.singleton_subset_iff.mpr (hpis ▸ hpi_mem s)
    have hNonCoreHost : ∀ {y : Fin m}, y ∈ sharpNonCoreSet n m →
        π (a y) = a y ∨ (π (a y)).val = 0 := by
      intro y hy_nc
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hne_self, hne_zero⟩
      have hsing := hSingMisplaced hne_zero rfl (Ne.symm hne_self)
      have hy_mem : y ∈ X (a y) := (mem_allocOfAssign a _ _).mpr rfl
      rw [hsing, Finset.mem_singleton] at hy_mem
      have hny : n ≤ y.val := (Finset.mem_filter.mp hy_nc).2
      have hlt : (sharpCoreItem hm (π (a y))).val < n := (π (a y)).isLt
      rw [← hy_mem] at hlt
      omega
    -- Step 3: Agent `0` holds core `0` (`π ⟨0, hn⟩ = ⟨0, hn⟩`).
    let z0 : Fin n := ⟨0, hn⟩
    have hpi_zero : π z0 = z0 := by
      by_contra hne0
      let j₀ : Fin n := π z0
      have hj₀_nz : j₀.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hX0_sing : X z0 = {sharpCoreItem hm j₀} :=
        hSingMisplaced hj₀_nz rfl (Ne.symm hne0)
      have hvX0 : bundleVal (v z0) (X z0) =
          (((m - (n + 1) : ℕ) : ℤ) + 1) * sharpScaleB n m -
            (j₀.val : ℤ) * sharpScaleM m := by
        rw [hX0_sing, bundleVal_singleton]
        unfold v sharpPosProfile sharpCoreItem
        simp [z0, hn1, hj₀_nz, j₀.isLt]
      let r : Fin n := eCore z0
      have hpir : π r = z0 := eCore.symm_apply_apply z0
      have hr_nz : r.val ≠ 0 := by
        intro hr0
        have hr_eq : r = z0 := Fin.ext hr0
        rw [hr_eq] at hpir
        exact hne0 hpir
      have hex_other_nc : ∃ y ∈ sharpNonCoreSet n m, a y ≠ r := by
        by_contra hall_r
        push Not at hall_r
        have hcoin_nc : sharpCoinItem hm ∈ sharpNonCoreSet n m :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl n⟩
        have hcoin_r : sharpCoinItem hm ∈ X r :=
          (mem_allocOfAssign a r _).mpr (hall_r _ hcoin_nc)
        have hpack_sub : sharpNativePack0 n m ⊆ (X r).erase (sharpCoinItem hm) := by
          intro x hx
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hEq
            rcases (Finset.mem_filter.mp hx).2 with h0 | hge
            · rw [hEq] at h0; simp [sharpCoinItem] at h0; omega
            · rw [hEq] at hge; simp [sharpCoinItem] at hge
          · rcases (Finset.mem_filter.mp hx).2 with h0 | hge
            · have hxc : x = sharpCoreItem hm z0 := Fin.ext h0
              rw [hxc, ← hpir]
              exact hpi_mem r
            · rw [mem_allocOfAssign]
              exact hall_r x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hlb := bundleVal_mono (hnn z0) hpack_sub
        rw [bundleVal_zero_subset_nativePack hn2 (Finset.Subset.refl _),
          card_sharpNativePack0 hm] at hlb
        have hmn_eq : ((m - n : ℕ) : ℤ) = ((m - (n + 1) : ℕ) : ℤ) + 1 := by omega
        rw [hmn_eq] at hlb
        have hef := hefx z0 r (sharpCoinItem hm) hcoin_r
        have hj₀M_pos : 0 < (j₀.val : ℤ) * sharpScaleM m :=
          mul_pos (by omega) hM_pos
        linarith
      rcases hex_other_nc with ⟨y, hy_nc, hay_ne_r⟩
      let t : Fin n := a y
      have hy_Xt : y ∈ X t := (mem_allocOfAssign a t _).mpr rfl
      have ht_ne_z0 : t ≠ z0 := by
        intro hEq
        have hy_X0 : y ∈ X z0 := hEq ▸ hy_Xt
        rw [hX0_sing, Finset.mem_singleton] at hy_X0
        have hny : n ≤ y.val := (Finset.mem_filter.mp hy_nc).2
        have hlt : (sharpCoreItem hm j₀).val < n := j₀.isLt
        rw [← hy_X0] at hlt
        omega
      have ht_nz : t.val ≠ 0 := fun h => ht_ne_z0 (Fin.ext h)
      have hpit : π t = t := by
        rcases hNonCoreHost hy_nc with hself | hzero
        · exact hself
        · exfalso
          have hpit_z0 : π t = z0 := Fin.ext hzero
          exact hay_ne_r (π.injective (hpit_z0.trans hpir.symm))
      have hct_er : sharpCoreItem hm t ∈ (X t).erase y := by
        refine Finset.mem_erase.mpr ⟨?_, by simpa [hpit] using hpi_mem t⟩
        intro hEq
        have hny : n ≤ y.val := (Finset.mem_filter.mp hy_nc).2
        have hlt : (sharpCoreItem hm t).val < n := t.isLt
        rw [hEq] at hlt
        omega
      -- Compare `0` against `(t, y)`: forces `j₀.val < t.val`.
      have hj₀_lt_t : j₀.val < t.val := by
        have hlb0 : v z0 (sharpCoreItem hm t) ≤ bundleVal (v z0) ((X t).erase y) := by
          simpa using bundleVal_mono (hnn z0) (Finset.singleton_subset_iff.mpr hct_er)
        have hvt0 : v z0 (sharpCoreItem hm t) =
            (((m - (n + 1) : ℕ) : ℤ) + 1) * sharpScaleB n m -
              (t.val : ℤ) * sharpScaleM m := by
          unfold v sharpPosProfile sharpCoreItem
          simp [z0, hn1, ht_nz, t.isLt]
        have hef0 := hefx z0 t y hy_Xt
        have hle_jt : (j₀.val : ℤ) * sharpScaleM m ≤ (t.val : ℤ) * sharpScaleM m := by linarith
        have hle_nat : j₀.val ≤ t.val := by nlinarith
        have hne_jt : j₀ ≠ t := by
          intro hEq
          exact ht_ne_z0 (π.injective (hpit.trans hEq.symm))
        exact lt_of_le_of_ne hle_nat (Fin.val_ne_of_ne hne_jt)
      -- Compare `r` against `(t, y)`: forces `t.val < r.val`.
      have ht_lt_r : t.val < r.val := by
        have hlb_r : v r (sharpCoreItem hm t) ≤ bundleVal (v r) ((X t).erase y) := by
          simpa using bundleVal_mono (hnn r) (Finset.singleton_subset_iff.mpr hct_er)
        have hne_tr : t.val ≠ r.val := Fin.val_ne_of_ne hay_ne_r
        have hvt_r : v r (sharpCoreItem hm t) =
            cyclicCoreRank n r.val t.val * sharpScaleM m := by
          unfold v sharpPosProfile sharpCoreItem
          simp [hn1, hr_nz, hne_tr, t.isLt]
        have hub_r := bundleVal_specialist_subset_insert_core hn2 hm hr_nz
          (fun h => hr_nz (congrArg Fin.val h).symm) (hpir ▸ hXi_sub r)
        have hrk0 : cyclicCoreRank n r.val 0 = (r.val : ℤ) := by
          unfold cyclicCoreRank; simp
        rw [hrk0] at hub_r
        have hef_r := hefx r t y hy_Xt
        by_contra hnot_lt
        have hr_lt_t : r.val < t.val := lt_of_le_of_ne (by omega) hne_tr.symm
        have hrk_rt : cyclicCoreRank n r.val t.val = ((n + r.val - t.val : ℕ) : ℤ) := by
          unfold cyclicCoreRank; simp [hr_lt_t]
        rw [hrk_rt] at hvt_r
        have hrt_ge : (r.val : ℤ) + 1 ≤ ((n + r.val - t.val : ℕ) : ℤ) := by
          have := t.isLt; omega
        nlinarith
      -- Pigeonhole on `insert r Low` where `Low = {x : Fin n | x.val ≤ t.val}`.
      let Low : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val ≤ t.val)
      have hex_u : ∃ u : Fin n, 1 ≤ u.val ∧ u.val < t.val ∧ t.val < (π u).val := by
        by_contra hall_le
        push Not at hall_le
        have hr_not_Low : r ∉ Low := by
          simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have himg_sub : (insert r Low).image π ⊆ Low := by
          intro y_img hy_img
          rcases Finset.mem_image.mp hy_img with ⟨x, hx_mem, rfl⟩
          simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_insert.mp hx_mem with rfl | hx_low
          · rw [hpir]; exact Nat.zero_le _
          · have hxl : x.val ≤ t.val := (Finset.mem_filter.mp hx_low).2
            by_cases hx0 : x.val = 0
            · have hx_eq : x = z0 := Fin.ext hx0
              rw [hx_eq]; exact le_of_lt hj₀_lt_t
            · by_cases hxt : x.val = t.val
              · have hx_eq : x = t := Fin.ext hxt
                rw [hx_eq, hpit]
              · exact hall_le x (by omega) (by omega)
        have hcard_le := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injective _ π.injective,
          Finset.card_insert_of_notMem hr_not_Low] at hcard_le
        omega
      rcases hex_u with ⟨u, hu1, hu_lt_t, ht_lt_piu⟩
      have hu_nz : u.val ≠ 0 := by omega
      have hpiu_nz : (π u).val ≠ 0 := by omega
      have hu_ne_piu : u ≠ π u := fun h => by have hv := congrArg Fin.val h; omega
      have hXu_sing : X u = {sharpCoreItem hm (π u)} :=
        hSingMisplaced hpiu_nz rfl hu_ne_piu
      have hvXu : bundleVal (v u) (X u) =
          ((n + u.val - (π u).val : ℕ) : ℤ) * sharpScaleM m := by
        rw [hXu_sing, bundleVal_singleton]
        have hne_pu : (π u).val ≠ u.val := by omega
        have hlt_up : u.val < (π u).val := by omega
        unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
        simp [hn1, hu_nz, hne_pu, (π u).isLt, hlt_up]
      have hlb_u : v u (sharpCoreItem hm t) ≤ bundleVal (v u) ((X t).erase y) := by
        simpa using bundleVal_mono (hnn u) (Finset.singleton_subset_iff.mpr hct_er)
      have hvt_u : v u (sharpCoreItem hm t) =
          ((n + u.val - t.val : ℕ) : ℤ) * sharpScaleM m := by
        have hne_tu : t.val ≠ u.val := by omega
        unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
        simp [hn1, hu_nz, hne_tu, t.isLt, hu_lt_t]
      have hef_u := hefx u t y hy_Xt
      have hstrict : ((n + u.val - (π u).val : ℕ) : ℤ) + 1 ≤
          ((n + u.val - t.val : ℕ) : ℤ) := by
        have := (π u).isLt; omega
      nlinarith
    -- Step 4a: All extra items `n + 1 ≤ e.val` belong to agent `0`.
    have hextras_at_zero : ∀ e : Fin m, n + 1 ≤ e.val → a e = z0 := by
      intro e he_ge
      by_contra hae_ne
      let t : Fin n := a e
      have he_nc : e ∈ sharpNonCoreSet n m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hpit : π t = t := by
        rcases hNonCoreHost he_nc with hself | hzero
        · exact hself
        · exfalso
          exact hae_ne (π.injective ((Fin.ext hzero).trans hpi_zero.symm))
      have he_pack : e ∈ sharpNativePack0 n m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he_ge⟩
      have hX0_sub : X z0 ⊆
          insert (sharpCoinItem hm) ((sharpNativePack0 n m).erase e) := by
        intro x hx
        rcases Finset.mem_insert.mp (hXi_sub z0 hx) with rfl | hx_nc
        · rw [hpi_zero]
          refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_, ?_⟩))
          · intro hEq; have hv := congrArg Fin.val hEq; simp [sharpCoreItem] at hv; omega
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        · have hnx : n ≤ x.val := (Finset.mem_filter.mp hx_nc).2
          by_cases hxn : x.val = n
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hxn))
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_, ?_⟩))
            · intro hEq
              rw [hEq, mem_allocOfAssign] at hx
              exact hae_ne hx
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩
      have hub0 := bundleVal_zero_subset_insert_coin_erase hn2 hm he_pack hX0_sub
      have he_Xt : e ∈ X t := (mem_allocOfAssign a t _).mpr rfl
      have hct_er : sharpCoreItem hm t ∈ (X t).erase e := by
        refine Finset.mem_erase.mpr ⟨?_, by simpa [hpit] using hpi_mem t⟩
        intro hEq; have hv := congrArg Fin.val hEq; simp [sharpCoreItem] at hv; omega
      have ht_nz : t.val ≠ 0 := fun h => hae_ne (Fin.ext h)
      have hlb0 := zero_core_lower_bound hn2 hm ht_nz
      have her_lb : v z0 (sharpCoreItem hm t) ≤ bundleVal (v z0) ((X t).erase e) := by
        simpa using bundleVal_mono (hnn z0) (Finset.singleton_subset_iff.mpr hct_er)
      have hef0 := hefx z0 t e he_Xt
      linarith
    -- Step 4b: Every agent receives her own core item (`∀ i, π i = i`).
    have hpi_id : ∀ i : Fin n, π i = i := by
      let Moved : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => π i ≠ i)
      by_cases hMoved : Moved.Nonempty
      · exfalso
        let w : Fin n := Moved.max' hMoved
        have hw_mem : w ∈ Moved := Finset.max'_mem Moved hMoved
        have hw_ne : π w ≠ w := (Finset.mem_filter.mp hw_mem).2
        have hpiw_lt_w : (π w).val < w.val := by
          by_contra hge
          have hgt : w < π w := lt_of_le_of_ne (by omega) (Ne.symm hw_ne)
          have hnot_moved : π w ∉ Moved := fun hm_pw =>
            not_lt_of_ge (Finset.le_max' Moved (π w) hm_pw) hgt
          have hfix : π (π w) = π w := by
            by_contra hne_pw
            exact hnot_moved (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_pw⟩)
          exact hw_ne (π.injective hfix)
        have hpiw_nz : (π w).val ≠ 0 := by
          intro h0
          have heq : π w = z0 := Fin.ext h0
          have hw_z0 : w = z0 := π.injective (heq.trans hpi_zero.symm)
          rw [hw_z0, hpi_zero] at hpiw_lt_w
          exact Nat.lt_irrefl 0 hpiw_lt_w
        have hw_nz : w.val ≠ 0 := by omega
        have hXw_sing : X w = {sharpCoreItem hm (π w)} :=
          hSingMisplaced hpiw_nz rfl hw_ne.symm
        have hvXw : bundleVal (v w) (X w) =
            ((w.val - (π w).val : ℕ) : ℤ) * sharpScaleM m := by
          rw [hXw_sing, bundleVal_singleton]
          have hne_pw : (π w).val ≠ w.val := by omega
          have hnot_lt : ¬ w.val < (π w).val := by omega
          unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
          simp [hn1, hw_nz, hne_pw, (π w).isLt, hnot_lt]
        let t : Fin n := a (sharpCoinItem hm)
        have hcoin_Xt : sharpCoinItem hm ∈ X t := (mem_allocOfAssign a t _).mpr rfl
        by_cases ht0 : t = z0
        · rw [ht0] at hcoin_Xt
          have hc0_er : sharpCoreItem hm z0 ∈ (X z0).erase (sharpCoinItem hm) := by
            refine Finset.mem_erase.mpr ⟨?_, by simpa [hpi_zero] using hpi_mem z0⟩
            intro hEq; have hv := congrArg Fin.val hEq; simp [sharpCoreItem, sharpCoinItem] at hv
            omega
          have hlb_w : v w (sharpCoreItem hm z0) ≤
              bundleVal (v w) ((X z0).erase (sharpCoinItem hm)) := by
            simpa using bundleVal_mono (hnn w) (Finset.singleton_subset_iff.mpr hc0_er)
          have hv0_w : v w (sharpCoreItem hm z0) = (w.val : ℤ) * sharpScaleM m := by
            have h0_ne : (0 : ℕ) ≠ w.val := Ne.symm hw_nz
            have h0_lt_n : 0 < n := by omega
            unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
            simp [z0, hn1, hw_nz, h0_ne, h0_lt_n]
          have hef_w := hefx w z0 (sharpCoinItem hm) hcoin_Xt
          have hstrict : ((w.val - (π w).val : ℕ) : ℤ) + 1 ≤ (w.val : ℤ) := by omega
          nlinarith
        · have hcoin_nc : sharpCoinItem hm ∈ sharpNonCoreSet n m :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl n⟩
          have hpit : π t = t := by
            rcases hNonCoreHost hcoin_nc with hself | hzero
            · exact hself
            · exact False.elim (ht0 (π.injective ((Fin.ext hzero).trans hpi_zero.symm)))
          have hct_er : sharpCoreItem hm t ∈ (X t).erase (sharpCoinItem hm) := by
            refine Finset.mem_erase.mpr ⟨?_, by simpa [hpit] using hpi_mem t⟩
            intro hEq; have hv := congrArg Fin.val hEq
            simp [sharpCoreItem, sharpCoinItem] at hv
            exact Nat.ne_of_lt t.isLt hv
          by_cases hex_cross : ∃ u : Fin n, u.val < t.val ∧ t.val < (π u).val
          · rcases hex_cross with ⟨u, hu_lt_t, ht_lt_piu⟩
            have hu_nz : u.val ≠ 0 := by
              intro hu0
              have hu_eq : u = z0 := Fin.ext hu0
              rw [hu_eq, hpi_zero] at ht_lt_piu
              exact Nat.not_lt_zero _ ht_lt_piu
            have hpiu_nz : (π u).val ≠ 0 := by omega
            have hu_ne : u ≠ π u := fun h => by have hv := congrArg Fin.val h; omega
            have hXu_sing : X u = {sharpCoreItem hm (π u)} :=
              hSingMisplaced hpiu_nz rfl hu_ne
            have hvXu : bundleVal (v u) (X u) =
                ((n + u.val - (π u).val : ℕ) : ℤ) * sharpScaleM m := by
              rw [hXu_sing, bundleVal_singleton]
              have hne_pu : (π u).val ≠ u.val := by omega
              have hlt_up : u.val < (π u).val := by omega
              unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
              simp [hn1, hu_nz, hne_pu, (π u).isLt, hlt_up]
            have hlb_u : v u (sharpCoreItem hm t) ≤
                bundleVal (v u) ((X t).erase (sharpCoinItem hm)) := by
              simpa using bundleVal_mono (hnn u) (Finset.singleton_subset_iff.mpr hct_er)
            have hvt_u : v u (sharpCoreItem hm t) =
                ((n + u.val - t.val : ℕ) : ℤ) * sharpScaleM m := by
              have hne_tu : t.val ≠ u.val := by omega
              unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
              simp [hn1, hu_nz, hne_tu, t.isLt, hu_lt_t]
            have hef_u := hefx u t (sharpCoinItem hm) hcoin_Xt
            have hstrict : ((n + u.val - (π u).val : ℕ) : ℤ) + 1 ≤
                ((n + u.val - t.val : ℕ) : ℤ) := by
              have := (π u).isLt; omega
            nlinarith
          · push Not at hex_cross
            have hw_ne_t : w ≠ t := fun hEq => hw_ne (hEq ▸ hpit)
            have hlb_w : v w (sharpCoreItem hm t) ≤
                bundleVal (v w) ((X t).erase (sharpCoinItem hm)) := by
              simpa using bundleVal_mono (hnn w) (Finset.singleton_subset_iff.mpr hct_er)
            have hef_w := hefx w t (sharpCoinItem hm) hcoin_Xt
            by_cases hw_lt_t : w.val < t.val
            · have hvt_w : v w (sharpCoreItem hm t) =
                  ((n + w.val - t.val : ℕ) : ℤ) * sharpScaleM m := by
                have hne_tw : t.val ≠ w.val := by omega
                unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
                simp [hn1, hw_nz, hne_tw, t.isLt, hw_lt_t]
              have hstrict : ((w.val - (π w).val : ℕ) : ℤ) + 1 ≤
                  ((n + w.val - t.val : ℕ) : ℤ) := by
                have := t.isLt; omega
              nlinarith
            · have ht_lt_w : t.val < w.val :=
                lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hw_ne_t.symm)
              let Low : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u.val ≤ t.val)
              have hLow_img : Low.image π = Low := by
                apply Finset.eq_of_subset_of_card_le
                · intro y_l hy_l
                  rcases Finset.mem_image.mp hy_l with ⟨u, hu_l, rfl⟩
                  simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and] at hu_l ⊢
                  by_cases hut : u.val = t.val
                  · have hu_eq : u = t := Fin.ext hut
                    rw [hu_eq, hpit]
                  · exact hex_cross u (by omega)
                · rw [Finset.card_image_of_injective _ π.injective]
              have ht_lt_piw : t.val < (π w).val := by
                by_contra hle_tw
                have hmem_low : π w ∈ Low :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                rw [← hLow_img] at hmem_low
                rcases Finset.mem_image.mp hmem_low with ⟨u, hu_low, hpi_eq⟩
                have hu_eq_w : u = w := π.injective hpi_eq
                have hu_le : u.val ≤ t.val := (Finset.mem_filter.mp hu_low).2
                rw [hu_eq_w] at hu_le
                omega
              have hvt_w : v w (sharpCoreItem hm t) =
                  ((w.val - t.val : ℕ) : ℤ) * sharpScaleM m := by
                have hne_tw : t.val ≠ w.val := by omega
                have hnot_lt : ¬ w.val < t.val := by omega
                unfold v sharpPosProfile sharpCoreItem cyclicCoreRank
                simp [hn1, hw_nz, hne_tw, t.isLt, hnot_lt]
              have hstrict : ((w.val - (π w).val : ℕ) : ℤ) + 1 ≤
                  ((w.val - t.val : ℕ) : ℤ) := by omega
              nlinarith
      · intro i
        by_contra hne
        exact hMoved ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    -- Conclude `a = sharpAssign n m hn (a (sharpCoinItem hm))`.
    funext g
    unfold sharpAssign
    by_cases hlt : g.val < n
    · simp only [hlt, ↓reduceDIte]
      have hgc : g = sharpCoreItem hm ⟨g.val, hlt⟩ := Fin.ext rfl
      conv_lhs => rw [hgc]
      rw [ha_core]
      have hsymm := hpi_id ⟨g.val, hlt⟩
      exact (eCore.eq_symm_apply).mp hsymm.symm
    · simp only [hlt, ↓reduceDIte]
      by_cases hgn : g.val = n
      · simp only [hgn, ↓reduceIte]
        have hgc : g = sharpCoinItem hm := Fin.ext hgn
        rw [hgc]
      · simp only [hgn, ↓reduceIte]
        exact hextras_at_zero g (by omega)
  · -- `n = 1`: all maps `Fin m → Fin 1` coincide
    have hn_eq : n = 1 := by omega
    funext g
    exact Fin.ext (by have := (a g).isLt; have := (sharpAssign n m hn (a (sharpCoinItem hm)) g).isLt; omega)

/-- **Exact Characterization of Complete `EFX₀` Assignments on `sharpPosProfile n m`**:
Whenever `1 ≤ n` and `n + 1 ≤ m`, an item assignment `a : Fin m → Fin n` yields a complete `EFX₀`
allocation if and only if `a = sharpAssign n m hn t` for some `t : Fin n`. -/
theorem isEFX0_allocOfAssign_sharpPosProfile_iff {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m)
    (a : Fin m → Fin n) :
    IsEFX0 (sharpPosProfile n m) (allocOfAssign a) ↔
      ∃ t : Fin n, a = sharpAssign n m hn t := by
  constructor
  · intro hefx
    exact ⟨a (sharpCoinItem hm), eq_sharpAssign_of_isEFX0 hn hm hefx⟩
  · rintro ⟨t, rfl⟩
    exact isEFX0_allocOfAssign_sharpAssign hn hm t

/-- **Exact Count-`n` Theorem for `sharpPosProfile n m`**:
For every `n ≥ 1` and every `m ≥ n + 1`, `sharpPosProfile n m` admits **exactly `n`** complete
labelled `EFX₀` assignments out of all `n^m` assignments `Fin m → Fin n`. -/
theorem card_efx0_assign_sharpPosProfile {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    (Finset.univ.filter
      (fun a : Fin m → Fin n => IsEFX0 (sharpPosProfile n m) (allocOfAssign a))).card = n := by
  have hset :
      Finset.univ.filter
        (fun a : Fin m → Fin n => IsEFX0 (sharpPosProfile n m) (allocOfAssign a)) =
      (Finset.univ : Finset (Fin n)).image (sharpAssign n m hn) := by
    ext a
    simp [isEFX0_allocOfAssign_sharpPosProfile_iff hn hm a, eq_comm]
  rw [hset, Finset.card_image_of_injective _ (sharpAssign_injective hn hm), Finset.card_fin]

/-- Because `sharpPosProfile n m` is strictly positive, its positive-good `IsEFXPos` assignment
count is also **identically `n`** for every `n ≥ 1` and `m ≥ n + 1`. -/
theorem card_efxPos_assign_sharpPosProfile {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    (Finset.univ.filter
      (fun a : Fin m → Fin n => IsEFXPos (sharpPosProfile n m) (allocOfAssign a))).card = n := by
  have hcongr :
      Finset.univ.filter
        (fun a : Fin m → Fin n => IsEFXPos (sharpPosProfile n m) (allocOfAssign a)) =
      Finset.univ.filter
        (fun a : Fin m → Fin n => IsEFX0 (sharpPosProfile n m) (allocOfAssign a)) := by
    ext a
    simp [(isEFX0_iff_isEFXPos_of_isPosProfile (isPosProfile_sharpPosProfile n m) _).symm]
  rw [hcongr]
  exact card_efx0_assign_sharpPosProfile hn hm

/-- **Bundle-Partition Characterization of Complete `EFX₀` Allocations on `sharpPosProfile n m`**:
A bundle profile `X : Fin n → Finset (Fin m)` is a complete `EFX₀` allocation for
`sharpPosProfile n m` if and only if `X = allocOfAssign (sharpAssign n m hn t)` for some
`t : Fin n`. -/
theorem isCompleteAllocation_and_isEFX0_sharpPosProfile_iff {n m : ℕ}
    (hn : 1 ≤ n) (hm : n + 1 ≤ m) (X : Fin n → Finset (Fin m)) :
    (IsCompleteAllocation X ∧ IsEFX0 (sharpPosProfile n m) X) ↔
      ∃ t : Fin n, X = allocOfAssign (sharpAssign n m hn t) := by
  constructor
  · rintro ⟨hcomp, hefx⟩
    rcases exists_assign_of_isCompleteAllocation hcomp with ⟨a, rfl⟩
    rcases (isEFX0_allocOfAssign_sharpPosProfile_iff hn hm a).mp hefx with ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨isCompleteAllocation_allocOfAssign _, isEFX0_allocOfAssign_sharpAssign hn hm t⟩

/-- **Exact Count-`n` Complete Bundle-Allocation Theorem (`IsEFX0`)**:
For every `n ≥ 1` and every `m ≥ n + 1`, `sharpPosProfile n m` admits **exactly `n`** complete
`EFX₀` bundle partitions `X : Fin n → Finset (Fin m)`. -/
theorem card_complete_efx0_sharpPosProfile {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    (Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
      IsCompleteAllocation X ∧ IsEFX0 (sharpPosProfile n m) X)).card = n := by
  have hset :
      Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
        IsCompleteAllocation X ∧ IsEFX0 (sharpPosProfile n m) X) =
      (Finset.univ : Finset (Fin n)).image
        (fun t : Fin n => allocOfAssign (sharpAssign n m hn t)) := by
    ext X
    simp [isCompleteAllocation_and_isEFX0_sharpPosProfile_iff hn hm X, eq_comm]
  have hinj : Function.Injective (fun t : Fin n => allocOfAssign (sharpAssign n m hn t)) :=
    allocOfAssign_injective.comp (sharpAssign_injective hn hm)
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- **Exact Count-`n` Complete Bundle-Allocation Theorem (`IsEFXPos`)**:
For every `n ≥ 1` and every `m ≥ n + 1`, `sharpPosProfile n m` also admits **exactly `n`** complete
positive-good `IsEFXPos` bundle partitions `X : Fin n → Finset (Fin m)`. -/
theorem card_complete_efxPos_sharpPosProfile {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    (Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
      IsCompleteAllocation X ∧ IsEFXPos (sharpPosProfile n m) X)).card = n := by
  have hcongr :
      Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
        IsCompleteAllocation X ∧ IsEFXPos (sharpPosProfile n m) X) =
      Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
        IsCompleteAllocation X ∧ IsEFX0 (sharpPosProfile n m) X) := by
    ext X
    simp [(isEFX0_iff_isEFXPos_of_isPosProfile (isPosProfile_sharpPosProfile n m) X).symm]
  rw [hcongr]
  exact card_complete_efx0_sharpPosProfile hn hm

/-- **Universal Upper-Bound Realization `n` for Minimum Complete `EFX₀` Multiplicity**:
For every `n ≥ 1` and every `m ≥ n + 1`, there exists a strictly positive integer additive
valuation profile `v : Fin n → Fin m → ℤ` with **exactly `n`** complete labelled `EFX₀` (and
positive-good `IsEFXPos`) allocations—counted either as item assignments `Fin m → Fin n` or as
complete bundle partitions `Fin n → Finset (Fin m)`—improving Neoh and Teh's general `n!` upper
bound (`arXiv:2504.03951`, Corollary 3.14) to `n` across all `m ≥ n + 1`. -/
theorem exists_pos_profile_exact_efx0_count_eq_aux {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    ∃ v : Fin n → Fin m → ℤ,
      IsPosProfile v ∧
        (Finset.univ.filter (fun a : Fin m → Fin n => IsEFX0 v (allocOfAssign a))).card = n ∧
        (Finset.univ.filter (fun a : Fin m → Fin n => IsEFXPos v (allocOfAssign a))).card = n ∧
        (Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
          IsCompleteAllocation X ∧ IsEFX0 v X)).card = n ∧
        (Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
          IsCompleteAllocation X ∧ IsEFXPos v X)).card = n :=
  ⟨sharpPosProfile n m, isPosProfile_sharpPosProfile n m,
    card_efx0_assign_sharpPosProfile hn hm,
    card_efxPos_assign_sharpPosProfile hn hm,
    card_complete_efx0_sharpPosProfile hn hm,
    card_complete_efxPos_sharpPosProfile hn hm⟩

/-- **Matching Upper Bound `n` at Excess Two (`m = n + 2`, Neoh–Teh Theorems 3.7–3.8)**:
For every `n ≥ 1` and `m = n + 2` indivisible goods, there exists a strictly positive integer
additive profile `v : Fin n → Fin (n + 2) → ℤ` admitting **exactly `n`** complete labelled `EFX₀`
bundle allocations, tightening Neoh and Teh's Theorem 3.7 upper bound from `n²` down to `n` and
matching Theorem 3.8's lower bound `n`. -/
theorem exists_pos_profile_excess_two_efx0_count_eq_aux {n : ℕ} (hn : 1 ≤ n) :
    ∃ v : Fin n → Fin (n + 2) → ℤ,
      IsPosProfile v ∧
        (Finset.univ.filter (fun a : Fin (n + 2) → Fin n => IsEFX0 v (allocOfAssign a))).card = n ∧
        (Finset.univ.filter (fun X : Fin n → Finset (Fin (n + 2)) =>
          IsCompleteAllocation X ∧ IsEFX0 v X)).card = n := by
  rcases exists_pos_profile_exact_efx0_count_eq_aux hn (by omega : n + 1 ≤ n + 2) with
    ⟨v, hpos, hca, _, hcb, _⟩
  exact ⟨v, hpos, hca, hcb⟩

end MultiplicitySharpness

end TruthMines.Results.AdditiveEFX
