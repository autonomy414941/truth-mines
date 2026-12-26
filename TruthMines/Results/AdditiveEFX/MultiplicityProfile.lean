/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Core.GameTheory.AdditiveEFX.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Closed-Form Strictly Positive Profile with `n` Canonical `EFX₀` Allocations

This module defines the two-parameter strictly positive integer valuation family
`sharpPosProfile n m : Fin n → Fin m → ℤ` and its `n` canonical floating-marker item assignments
`sharpAssign n m hn t : Fin m → Fin n` (`t : Fin n`), proving:

- `isPosProfile_sharpPosProfile`: every entry satisfies `0 < sharpPosProfile n m i g` (so strong
  `IsEFX₀` and positive-good `IsEFXPos` coincide identically on `sharpPosProfile n m`).
- `sharpAssign_injective`: the `n` assignments `sharpAssign n m hn t` (`t : Fin n`) are pairwise
  distinct whenever `n + 1 ≤ m`.
- `isEFX0_allocOfAssign_sharpAssign`: every canonical assignment `sharpAssign n m hn t` induces a
  complete strong `EFX₀` allocation for `sharpPosProfile n m`.

The converse uniqueness theorem (`eq_sharpAssign_of_isEFX0`) and exact multiplicity count `= n`
across all `1 ≤ n` and `n + 1 ≤ m` are established in `TruthMines.Results.AdditiveEFX.MultiplicitySharpness`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open TruthMines.Core.GameTheory.AdditiveEFX

namespace TruthMines.Results.AdditiveEFX

section MultiplicityProfile

/-- Cyclic tournament rank in `{1, ..., n - 1}` assigned by specialist agent `i` to core item `j`
(`j ≠ i`, `0 ≤ i, j < n`): `n + i - j` when `i < j`, and `i - j` when `j < i`. -/
def cyclicCoreRank (n i j : ℕ) : ℤ :=
  if i < j then ((n + i - j : ℕ) : ℤ) else ((i - j : ℕ) : ℤ)

/-- Scale step `M = 2m + 4` separating unit non-core sums (`≤ m`) from core rank differences. -/
def sharpScaleM (m : ℕ) : ℤ :=
  2 * (m : ℤ) + 4

/-- Major block scale `B = (n + 2) * M` separating specialist core ranks from native pack values. -/
def sharpScaleB (n m : ℕ) : ℤ :=
  ((n : ℤ) + 2) * sharpScaleM m

/-- Closed-form strictly positive integer valuation profile on `n` agents and `m` goods with
exactly `n` complete `EFX₀` allocations whenever `1 ≤ n` and `n + 1 ≤ m`. -/
def sharpPosProfile (n m : ℕ) (i : Fin n) (g : Fin m) : ℤ :=
  let k : ℤ := ((m - (n + 1) : ℕ) : ℤ)
  let M : ℤ := sharpScaleM m
  let B : ℤ := sharpScaleB n m
  if n ≤ 1 then 1
  else if i.val = 0 then
    if g.val = 0 then B
    else if g.val < n then (k + 1) * B - (g.val : ℤ) * M
    else if g.val = n then 1
    else B
  else
    if g.val = i.val then (k + 2) * B
    else if g.val < n then cyclicCoreRank n i.val g.val * M
    else 1

/-- The `n` canonical complete `EFX₀` assignments for `sharpPosProfile n m`:
core item `j < n` goes to agent `j`, extra items `g ≥ n + 1` go to agent `0`, and the floating
marker item `g = n` goes to the chosen host `t : Fin n`. -/
def sharpAssign (n m : ℕ) (hn : 1 ≤ n) (t : Fin n) (g : Fin m) : Fin n :=
  if hlt : g.val < n then ⟨g.val, hlt⟩
  else if g.val = n then t
  else ⟨0, hn⟩

/-- Core trophy item `⟨j.val, _⟩ : Fin m` corresponding to agent `j : Fin n`. -/
def sharpCoreItem {n m : ℕ} (hm : n + 1 ≤ m) (j : Fin n) : Fin m :=
  ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩

/-- Floating marker coin `⟨n, _⟩ : Fin m`. -/
def sharpCoinItem {n m : ℕ} (hm : n + 1 ≤ m) : Fin m :=
  ⟨n, by omega⟩

/-- Agent `0`'s native `(k + 1)`-item pack `{g : Fin m | g = 0 ∨ n + 1 ≤ g}`. -/
def sharpNativePack0 (n m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun g : Fin m => g.val = 0 ∨ n + 1 ≤ g.val)

/-- Non-core item set `{g : Fin m | n ≤ g}` consisting of the marker coin and all `k` extras. -/
def sharpNonCoreSet (n m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun g : Fin m => n ≤ g.val)

theorem sharpAssign_injective {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m) :
    Function.Injective (sharpAssign n m hn) := by
  intro t₁ t₂ hEq
  have hz := congrFun hEq (sharpCoinItem hm)
  simp [sharpAssign, sharpCoinItem] at hz
  exact hz

theorem cyclicCoreRank_bounds {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    1 ≤ cyclicCoreRank n i j ∧ cyclicCoreRank n i j ≤ (n : ℤ) - 1 := by
  unfold cyclicCoreRank
  by_cases hlt : i < j <;> simp only [hlt, ↓reduceIte] <;> omega

theorem sharpScaleM_pos (m : ℕ) : 0 < sharpScaleM m := by
  unfold sharpScaleM; omega

theorem sharpScaleB_pos (n m : ℕ) : 0 < sharpScaleB n m := by
  unfold sharpScaleB
  exact mul_pos (by omega) (sharpScaleM_pos m)

/-- `sharpPosProfile n m` is strictly positive (`v i g ≥ 1`) for all `n, m`. -/
theorem isPosProfile_sharpPosProfile (n m : ℕ) :
    IsPosProfile (sharpPosProfile n m) := by
  intro i g
  unfold sharpPosProfile
  dsimp only
  have hi : i.val < n := i.isLt
  by_cases hn1 : n ≤ 1
  · simp [hn1]
  · simp only [hn1, ↓reduceIte]
    have hM_pos : 0 < sharpScaleM m := sharpScaleM_pos m
    have hB_pos : 0 < sharpScaleB n m := sharpScaleB_pos n m
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      by_cases hg0 : g.val = 0
      · simp [hg0, hB_pos]
      · simp only [hg0, ↓reduceIte]
        by_cases hgn : g.val < n
        · simp only [hgn, ↓reduceIte]
          have hB_ge : sharpScaleB n m ≤
              (((m - (n + 1) : ℕ) : ℤ) + 1) * sharpScaleB n m :=
            le_mul_of_one_le_left (le_of_lt hB_pos) (by omega)
          have hgj_le : (g.val : ℤ) * sharpScaleM m ≤ ((n : ℤ) - 1) * sharpScaleM m :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt hM_pos)
          have hdiff : sharpScaleB n m - ((n : ℤ) - 1) * sharpScaleM m =
              3 * sharpScaleM m := by
            unfold sharpScaleB; ring
          omega
        · simp only [hgn, ↓reduceIte]
          by_cases hge : g.val = n
          · simp [hge]
          · simp [hge, hB_pos]
    · simp only [hi0, ↓reduceIte]
      by_cases hgi : g.val = i.val
      · simp only [hgi, ↓reduceIte]
        exact mul_pos (by omega) hB_pos
      · simp only [hgi, ↓reduceIte]
        by_cases hgn : g.val < n
        · simp only [hgn, ↓reduceIte]
          have hbd := cyclicCoreRank_bounds hi hgn (fun h => hgi h.symm)
          exact mul_pos (by omega) hM_pos
        · simp [hgn]

theorem card_sharpNativePack0 {n m : ℕ} (hm : n + 1 ≤ m) :
    (sharpNativePack0 n m).card = m - n := by
  let compSet : Finset (Fin m) :=
    (Finset.univ : Finset (Fin n)).image (fun r : Fin n => (⟨r.val + 1, by omega⟩ : Fin m))
  have hcomp_card : compSet.card = n := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin n
    · intro a b hEq
      have hv := congrArg Fin.val hEq
      exact Fin.ext (by dsimp at hv; omega)
  have hdisj : Disjoint (sharpNativePack0 n m) compSet := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_image.mp hg2 with ⟨r, _, rfl⟩
    have hf := (Finset.mem_filter.mp hg1).2
    have hr : r.val < n := r.isLt
    dsimp at hf
    omega
  have hunion : sharpNativePack0 n m ∪ compSet = Finset.univ := by
    ext g
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h0 : g.val = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩)
    · by_cases hge : n + 1 ≤ g.val
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hge⟩)
      · right
        refine Finset.mem_image.mpr ⟨⟨g.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp
        omega
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_fin, hcomp_card] at hsum
  omega

theorem sharpPosProfile_zero_on_nativePack {n m : ℕ} (hn2 : 2 ≤ n)
    {g : Fin m} (hg : g ∈ sharpNativePack0 n m) :
    sharpPosProfile n m ⟨0, by omega⟩ g = sharpScaleB n m := by
  have hf := (Finset.mem_filter.mp hg).2
  unfold sharpPosProfile
  have hn1 : ¬ n ≤ 1 := by omega
  simp only [hn1, ↓reduceIte]
  rcases hf with h0 | hge
  · simp [h0]
  · have h0 : g.val ≠ 0 := by omega
    have hlt : ¬ g.val < n := by omega
    have heq : g.val ≠ n := by omega
    simp [h0, hlt, heq]

theorem bundleVal_zero_subset_nativePack {n m : ℕ} (hn2 : 2 ≤ n)
    {S : Finset (Fin m)} (hS : S ⊆ sharpNativePack0 n m) :
    bundleVal (sharpPosProfile n m ⟨0, by omega⟩) S = (S.card : ℤ) * sharpScaleB n m := by
  unfold bundleVal
  have hcongr : ∑ g ∈ S, sharpPosProfile n m ⟨0, by omega⟩ g =
      ∑ _g ∈ S, sharpScaleB n m :=
    Finset.sum_congr rfl (fun g hg => sharpPosProfile_zero_on_nativePack hn2 (hS hg))
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

theorem sharpPosProfile_specialist_on_nonCore {n m : ℕ} (hn2 : 2 ≤ n)
    {i : Fin n} (hi : i.val ≠ 0) {g : Fin m} (hg : g ∈ sharpNonCoreSet n m) :
    sharpPosProfile n m i g = 1 := by
  have hf : n ≤ g.val := (Finset.mem_filter.mp hg).2
  have hn1 : ¬ n ≤ 1 := by omega
  have hgi : g.val ≠ i.val := by have := i.isLt; omega
  have hlt : ¬ g.val < n := by omega
  unfold sharpPosProfile
  simp [hn1, hi, hgi, hlt]

theorem bundleVal_specialist_subset_nonCore {n m : ℕ} (hn2 : 2 ≤ n)
    {i : Fin n} (hi : i.val ≠ 0) {S : Finset (Fin m)} (hS : S ⊆ sharpNonCoreSet n m) :
    bundleVal (sharpPosProfile n m i) S ≤ (m : ℤ) := by
  unfold bundleVal
  have hcongr : ∑ g ∈ S, sharpPosProfile n m i g = ∑ _g ∈ S, (1 : ℤ) :=
    Finset.sum_congr rfl (fun g hg => sharpPosProfile_specialist_on_nonCore hn2 hi (hS hg))
  rw [hcongr]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_univ S).trans (le_of_eq (Fintype.card_fin m))

theorem bundleVal_specialist_subset_insert_core {n m : ℕ} (hn2 : 2 ≤ n) (hm : n + 1 ≤ m)
    {i j : Fin n} (hi : i.val ≠ 0) (hij : j ≠ i)
    {S : Finset (Fin m)} (hS : S ⊆ insert (sharpCoreItem hm j) (sharpNonCoreSet n m)) :
    bundleVal (sharpPosProfile n m i) S ≤
      cyclicCoreRank n i.val j.val * sharpScaleM m + (m : ℤ) := by
  have hnot_nc : sharpCoreItem hm j ∉ sharpNonCoreSet n m := by
    simp [sharpCoreItem, sharpNonCoreSet]
  have hmono := bundleVal_mono ((isPosProfile_sharpPosProfile n m).isNonnegProfile i) hS
  rw [bundleVal_insert _ hnot_nc] at hmono
  have hnc := bundleVal_specialist_subset_nonCore hn2 hi (Finset.Subset.refl (sharpNonCoreSet n m))
  have hcore_val : sharpPosProfile n m i (sharpCoreItem hm j) =
      cyclicCoreRank n i.val j.val * sharpScaleM m := by
    have hn1 : ¬ n ≤ 1 := by omega
    have hne : j.val ≠ i.val := fun h => hij (Fin.ext h)
    unfold sharpPosProfile sharpCoreItem
    simp [hn1, hi, hne, j.isLt]
  rw [hcore_val] at hmono
  linarith

/-- Every canonical floating-marker assignment `sharpAssign n m hn t` (`t : Fin n`) yields a
complete strong `EFX₀` allocation for `sharpPosProfile n m`. -/
theorem isEFX0_allocOfAssign_sharpAssign {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m) (t : Fin n) :
    IsEFX0 (sharpPosProfile n m) (allocOfAssign (sharpAssign n m hn t)) := by
  let v := sharpPosProfile n m
  let a := sharpAssign n m hn t
  let X := allocOfAssign a
  have hnn : IsNonnegProfile v := (isPosProfile_sharpPosProfile n m).isNonnegProfile
  by_cases hn2 : 2 ≤ n
  · have hn1 : ¬ n ≤ 1 := by omega
    have hM_pos : 0 < sharpScaleM m := sharpScaleM_pos m
    have hB_pos : 0 < sharpScaleB n m := sharpScaleB_pos n m
    intro i j g hgj
    by_cases hij : i = j
    · subst hij
      exact bundleVal_mono (hnn i) (Finset.erase_subset g (X i))
    · by_cases hj0 : j.val = 0
      · have hi0 : i.val ≠ 0 := fun h => hij (Fin.ext (h.trans hj0.symm))
        have hcore_mem : sharpCoreItem hm i ∈ X i := by
          simp [X, a, sharpAssign, sharpCoreItem, i.isLt]
        have hown_ge : (((m - (n + 1) : ℕ) : ℤ) + 2) * sharpScaleB n m ≤
            bundleVal (v i) (X i) := by
          have hsub : ({sharpCoreItem hm i} : Finset (Fin m)) ⊆ X i :=
            Finset.singleton_subset_iff.mpr hcore_mem
          have hm1 := bundleVal_mono (hnn i) hsub
          rw [bundleVal_singleton] at hm1
          have hval : v i (sharpCoreItem hm i) =
              (((m - (n + 1) : ℕ) : ℤ) + 2) * sharpScaleB n m := by
            unfold v sharpPosProfile sharpCoreItem
            simp [hn1, hi0]
          linarith
        have hX0_sub : X j ⊆ insert (sharpCoreItem hm ⟨0, hn⟩) (sharpNonCoreSet n m) := by
          intro x hx
          rw [mem_allocOfAssign] at hx
          unfold a sharpAssign at hx
          by_cases hlt : x.val < n
          · simp only [hlt, ↓reduceDIte] at hx
            have hx0 : x.val = 0 := by
              have hv := congrArg Fin.val hx
              dsimp at hv
              omega
            exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx0))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
        have hne0 : (⟨0, hn⟩ : Fin n) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
        have hub := bundleVal_specialist_subset_insert_core hn2 hm hi0 hne0
          ((Finset.erase_subset g (X j)).trans hX0_sub)
        have hrk : cyclicCoreRank n i.val 0 = (i.val : ℤ) := by
          unfold cyclicCoreRank
          have : ¬ i.val < 0 := Nat.not_lt_zero _
          simp [this]
        rw [hrk] at hub
        have hi_le : (i.val : ℤ) * sharpScaleM m ≤ ((n : ℤ) - 1) * sharpScaleM m :=
          mul_le_mul_of_nonneg_right (by have := i.isLt; omega) (le_of_lt hM_pos)
        have hB_def : sharpScaleB n m = ((n : ℤ) + 2) * sharpScaleM m := rfl
        have hM_def : sharpScaleM m = 2 * (m : ℤ) + 4 := rfl
        have hk_nn : (0 : ℤ) ≤ ((m - (n + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
        have h2B : 2 * sharpScaleB n m ≤
            (((m - (n + 1) : ℕ) : ℤ) + 2) * sharpScaleB n m :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hB_pos)
        nlinarith
      · -- `j.val ≠ 0`: `X j ⊆ {sharpCoreItem hm j, sharpCoinItem hm}`
        have hXj_sub : X j ⊆ ({sharpCoreItem hm j, sharpCoinItem hm} : Finset (Fin m)) := by
          intro x hx
          rw [mem_allocOfAssign] at hx
          unfold a sharpAssign at hx
          by_cases hlt : x.val < n
          · simp only [hlt, ↓reduceDIte] at hx
            have hxj : x = sharpCoreItem hm j := by
              have hv := congrArg Fin.val hx
              exact Fin.ext (by simpa [sharpCoreItem] using hv)
            simp [hxj]
          · simp only [hlt, ↓reduceDIte] at hx
            by_cases hxn : x.val = n
            · have hxc : x = sharpCoinItem hm := Fin.ext hxn
              simp [hxc]
            · simp only [hxn, ↓reduceIte] at hx
              exact False.elim (hj0 (congrArg Fin.val hx).symm)
        have hne_cj : sharpCoreItem hm j ≠ sharpCoinItem hm := by
          intro hEq
          have hv := congrArg Fin.val hEq
          simp [sharpCoreItem, sharpCoinItem] at hv
          exact Nat.ne_of_lt j.isLt hv
        by_cases hgc : g = sharpCoreItem hm j
        · have her_sub : (X j).erase g ⊆ ({sharpCoinItem hm} : Finset (Fin m)) := by
            intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxg, hxj⟩
            rcases Finset.mem_insert.mp (hXj_sub hxj) with rfl | hmem
            · exact False.elim (hxg hgc.symm)
            · exact hmem
          have hle1 : bundleVal (v i) ((X j).erase g) ≤ 1 := by
            have hm1 := bundleVal_mono (hnn i) her_sub
            rw [bundleVal_singleton] at hm1
            have hvc : v i (sharpCoinItem hm) = 1 := by
              unfold v sharpPosProfile sharpCoinItem
              by_cases hi0 : i.val = 0
              · have h0 : n ≠ 0 := by omega
                simp [hn1, hi0, h0]
              · have hne : n ≠ i.val := by have := i.isLt; omega
                simp [hn1, hi0, hne]
            linarith
          have hcore_i : sharpCoreItem hm i ∈ X i := by
            simp [X, a, sharpAssign, sharpCoreItem, i.isLt]
          have hpos_i : 1 ≤ v i (sharpCoreItem hm i) := isPosProfile_sharpPosProfile n m i _
          have hown1 : v i (sharpCoreItem hm i) ≤ bundleVal (v i) (X i) := by
            simpa using bundleVal_mono (hnn i) (Finset.singleton_subset_iff.mpr hcore_i)
          linarith
        · have hg_coin : g = sharpCoinItem hm := by
            rcases Finset.mem_insert.mp (hXj_sub hgj) with rfl | hmem
            · exact False.elim (hgc rfl)
            · exact Finset.mem_singleton.mp hmem
          have her_sub : (X j).erase g ⊆ ({sharpCoreItem hm j} : Finset (Fin m)) := by
            intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxg, hxj⟩
            rcases Finset.mem_insert.mp (hXj_sub hxj) with rfl | hmem
            · exact Finset.mem_singleton_self _
            · exact False.elim (hxg ((Finset.mem_singleton.mp hmem).trans hg_coin.symm))
          have her_le : bundleVal (v i) ((X j).erase g) ≤ v i (sharpCoreItem hm j) := by
            simpa using bundleVal_mono (hnn i) her_sub
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
            rw [hi_eq] at her_le ⊢
            have hpack_sub : sharpNativePack0 n m ⊆ X ⟨0, hn⟩ := by
              intro x hx
              rw [mem_allocOfAssign]
              rcases (Finset.mem_filter.mp hx).2 with hx0 | hge
              · unfold a sharpAssign
                have hlt : x.val < n := by omega
                simp only [hlt, ↓reduceDIte]
                exact Fin.ext hx0
              · unfold a sharpAssign
                have hlt : ¬ x.val < n := by omega
                have hne : x.val ≠ n := by omega
                simp [hlt, hne]
            have hown_ge := bundleVal_mono (hnn ⟨0, hn⟩) hpack_sub
            rw [bundleVal_zero_subset_nativePack hn2 (Finset.Subset.refl _),
              card_sharpNativePack0 hm] at hown_ge
            have hvj : v ⟨0, hn⟩ (sharpCoreItem hm j) =
                (((m - (n + 1) : ℕ) : ℤ) + 1) * sharpScaleB n m -
                  (j.val : ℤ) * sharpScaleM m := by
              unfold v sharpPosProfile sharpCoreItem
              simp [hn1, hj0, j.isLt]
            have hmn_eq : ((m - n : ℕ) : ℤ) = ((m - (n + 1) : ℕ) : ℤ) + 1 := by omega
            rw [hmn_eq] at hown_ge
            have hjm_pos : 0 ≤ (j.val : ℤ) * sharpScaleM m :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
            linarith
          · have hcore_i : sharpCoreItem hm i ∈ X i := by
              simp [X, a, sharpAssign, sharpCoreItem, i.isLt]
            have hown_ge : v i (sharpCoreItem hm i) ≤ bundleVal (v i) (X i) := by
              simpa using bundleVal_mono (hnn i) (Finset.singleton_subset_iff.mpr hcore_i)
            have hvi : v i (sharpCoreItem hm i) =
                (((m - (n + 1) : ℕ) : ℤ) + 2) * sharpScaleB n m := by
              unfold v sharpPosProfile sharpCoreItem
              simp [hn1, hi0]
            have hne_ji : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
            have hvj : v i (sharpCoreItem hm j) =
                cyclicCoreRank n i.val j.val * sharpScaleM m := by
              unfold v sharpPosProfile sharpCoreItem
              simp [hn1, hi0, hne_ji, j.isLt]
            have hrk_bd := (cyclicCoreRank_bounds i.isLt j.isLt (Ne.symm hne_ji)).2
            have hrk_mul : cyclicCoreRank n i.val j.val * sharpScaleM m ≤
                ((n : ℤ) - 1) * sharpScaleM m :=
              mul_le_mul_of_nonneg_right hrk_bd (le_of_lt hM_pos)
            have hB_def : sharpScaleB n m = ((n : ℤ) + 2) * sharpScaleM m := rfl
            have hk_nn : (0 : ℤ) ≤ ((m - (n + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
            have h2B : 2 * sharpScaleB n m ≤
                (((m - (n + 1) : ℕ) : ℤ) + 2) * sharpScaleB n m :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hB_pos)
            nlinarith
  · -- `n = 1`: unique agent, so `i = j`
    have hn_eq : n = 1 := by omega
    intro i j g _
    have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst hij
    exact bundleVal_mono (hnn i) (Finset.erase_subset g (X i))

end MultiplicityProfile

end TruthMines.Results.AdditiveEFX
