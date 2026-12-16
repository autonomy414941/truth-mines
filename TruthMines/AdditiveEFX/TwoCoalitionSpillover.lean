/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.TwoZerosSpillover

/-!
# Two-Coalition One-Zero Splits and Monotone Spillover Crossing Lemmas

This module provides the shared structural building blocks for closing pure-axis `m₀ = 2` profiles
in four-agent three-type complete `EFX₀` existence:

1. **Two-Agent One-Zero Water-Filling Interval (`isTypeCountEFX0_twoAgentOneZero`)**:
   On a two-element coalition `{u_hi, u_lo}` ordered by `w u_lo 0 * w u_hi typ ≤ w u_hi 0 * w u_lo typ`
   (`typ ∈ {1, 2}`), assigning `e_0 + d • e_typ` to `u_hi` and `(M - d) • e_typ` to `u_lo` is
   `IsTypeCountEFX0` for every integer `d` in the seller-to-buyer interval `[d_sell, d_buy]`, where
   `d_sell = (M - min M (w u_hi 0 / w u_hi typ).toNat) / 2` and
   `d_buy  = (M - min M (w u_lo 0 / w u_lo typ).toNat) / 2`.
2. **Disjoint 2-vs-2 One-Zero-Each Coalition Combiner (`isTypeCountEFX0_twoCoalitionOneZeroEach`)**:
   Partitioning `Fin 4 = G₁ ⊔ G₂` (`|G₁| = |G₂| = 2`) so `G₁` divides `(1, m 1, 0)` and `G₂`
   divides `(1, 0, m 2)` preserves `IsTypeCountAlloc m` and intra-coalition `EFX₀` unconditionally,
   reducing full `IsTypeCountEFX0 w` solely to cross-coalition non-envy.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TwoCoalitionSpillover

/-- Two-agent one-zero bundle constructor on `{u_hi, u_lo}` for type `0` and `typ : Fin 3` (`typ ≠ 0`):
`u_hi` receives `e_0 + d • e_{typ}` and every other agent in `α` (`u_lo`) receives `(M - d) • e_{typ}`. -/
def twoAgentOneZeroAlloc {α : Type*} [DecidableEq α]
    (u_hi : α) (typ : Fin 3) (M d : ℕ) : α → Fin 3 → ℕ :=
  fun a k =>
    if a = u_hi then
      if k = 0 then 1 else if k = typ then d else 0
    else
      if k = typ then M - d else 0

/-- Column-sum conservation for `twoAgentOneZeroAlloc` on any two-element type `α` covered by
`u_hi ≠ u_lo` when `typ ≠ 0` and `d ≤ M`. -/
theorem isTypeCountAlloc_twoAgentOneZeroAlloc
    {α : Type*} [Fintype α] [DecidableEq α]
    {u_hi u_lo : α} (hne : u_hi ≠ u_lo) (hcov : ∀ a : α, a = u_hi ∨ a = u_lo)
    {typ : Fin 3} (htyp : typ ≠ 0) {M d : ℕ} (hd : d ≤ M) :
    IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = typ then M else 0)
      (twoAgentOneZeroAlloc u_hi typ M d) := by
  have huniv : (Finset.univ : Finset α) = {u_hi, u_lo} := by
    ext a; simp [hcov a]
  intro k
  change (∑ a ∈ (Finset.univ : Finset α), twoAgentOneZeroAlloc u_hi typ M d a k) = _
  rw [huniv, Finset.sum_pair hne]
  simp only [twoAgentOneZeroAlloc, ↓reduceIte, hne.symm]
  by_cases hk0 : k = 0
  · subst hk0
    simp [htyp.symm]
  · by_cases hkt : k = typ
    · subst hkt
      simp [hk0]; omega
    · simp [hk0, hkt]

/-- **Two-Agent One-Zero Water-Filling Interval `EFX₀` Lemma**:
Let `u_hi ≠ u_lo` cover `α` with `0 < w u_hi typ`, `0 < w u_lo typ`, `0 ≤ w u 0`, and
`w u_lo 0 * w u_hi typ ≤ w u_hi 0 * w u_lo typ`. Define
`d_sell := (M - min M (w u_hi 0 / w u_hi typ).toNat) / 2` and
`d_buy  := (M - min M (w u_lo 0 / w u_lo typ).toNat) / 2`.
Then `d_sell ≤ d_buy`, `2 * d_buy ≤ M`, and for every `d : ℕ` with `d_sell ≤ d` and `d ≤ d_buy`,
`twoAgentOneZeroAlloc u_hi typ M d` satisfies `IsTypeCountEFX0 w`. -/
theorem isTypeCountEFX0_twoAgentOneZeroAlloc
    {α : Type*} [DecidableEq α]
    {w : α → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {u_hi u_lo : α} (hne : u_hi ≠ u_lo) (hcov : ∀ a : α, a = u_hi ∨ a = u_lo)
    {typ : Fin 3} (htyp : typ ≠ 0)
    (hw_hi : 0 < w u_hi typ) (hw_lo : 0 < w u_lo typ)
    (hratio : w u_lo 0 * w u_hi typ ≤ w u_hi 0 * w u_lo typ)
    (M : ℕ) :
    let t_hi : ℕ := (w u_hi 0 / w u_hi typ).toNat
    let t_lo : ℕ := (w u_lo 0 / w u_lo typ).toNat
    let d_sell : ℕ := (M - min M t_hi) / 2
    let d_buy : ℕ := (M - min M t_lo) / 2
    d_sell ≤ d_buy ∧ 2 * d_buy ≤ M ∧
    ∀ d : ℕ, d_sell ≤ d → d ≤ d_buy →
      IsTypeCountEFX0 w (twoAgentOneZeroAlloc u_hi typ M d) := by
  intro t_hi t_lo d_sell d_buy
  have hdiv_hi_nn : 0 ≤ w u_hi 0 / w u_hi typ := Int.ediv_nonneg (hw u_hi 0) (le_of_lt hw_hi)
  have hdiv_lo_nn : 0 ≤ w u_lo 0 / w u_lo typ := Int.ediv_nonneg (hw u_lo 0) (le_of_lt hw_lo)
  have ht_hi_z : (t_hi : ℤ) = w u_hi 0 / w u_hi typ := Int.toNat_of_nonneg hdiv_hi_nn
  have ht_lo_z : (t_lo : ℤ) = w u_lo 0 / w u_lo typ := Int.toNat_of_nonneg hdiv_lo_nn
  have ht_hi_le : (t_hi : ℤ) * w u_hi typ ≤ w u_hi 0 := by
    have hmod_eq := Int.mul_ediv_add_emod (w u_hi 0) (w u_hi typ)
    have hmod_nn := Int.emod_nonneg (w u_hi 0) (ne_of_gt hw_hi)
    rw [ht_hi_z, mul_comm]; linarith [hmod_eq, hmod_nn]
  have ht_lo_le : (t_lo : ℤ) * w u_lo typ ≤ w u_lo 0 := by
    have hmod_eq := Int.mul_ediv_add_emod (w u_lo 0) (w u_lo typ)
    have hmod_nn := Int.emod_nonneg (w u_lo 0) (ne_of_gt hw_lo)
    rw [ht_lo_z, mul_comm]; linarith [hmod_eq, hmod_nn]
  have ht_lo_gt : w u_lo 0 < ((t_lo : ℤ) + 1) * w u_lo typ := by
    have hmod_eq := Int.mul_ediv_add_emod (w u_lo 0) (w u_lo typ)
    have hmod_lt := Int.emod_lt_of_pos (w u_lo 0) hw_lo
    rw [ht_lo_z, add_mul, one_mul, mul_comm]; linarith [hmod_eq, hmod_lt]
  -- Show `t_lo ≤ t_hi`: `(t_lo : ℤ) * w u_hi typ ≤ w u_hi 0`:
  have ht_lo_le_hi : t_lo ≤ t_hi := by
    have h1 : ((t_lo : ℤ) * w u_lo typ) * w u_hi typ ≤ w u_lo 0 * w u_hi typ :=
      mul_le_mul_of_nonneg_right ht_lo_le (le_of_lt hw_hi)
    have hid : ((t_lo : ℤ) * w u_lo typ) * w u_hi typ = ((t_lo : ℤ) * w u_hi typ) * w u_lo typ := by
      ring
    have h2 : ((t_lo : ℤ) * w u_hi typ) * w u_lo typ ≤ (w u_hi 0) * w u_lo typ := by
      linarith [h1, hid, hratio]
    have h3 : (t_lo : ℤ) * w u_hi typ ≤ w u_hi 0 := le_of_mul_le_mul_right h2 hw_lo
    have h4 := Int.ediv_le_ediv hw_hi h3
    rw [Int.mul_ediv_cancel _ (ne_of_gt hw_hi), ← ht_hi_z] at h4
    exact_mod_cast h4
  have hds_le_db : d_sell ≤ d_buy := by
    dsimp only [d_sell, d_buy]; omega
  have h2db_le : 2 * d_buy ≤ M := by
    dsimp only [d_buy]; omega
  refine ⟨hds_le_db, h2db_le, ?_⟩
  intro d hds hdb
  have h2d_le : 2 * d ≤ M := by omega
  have htyp_cases : typ = 1 ∨ typ = 2 := by
    fin_cases typ
    · exact False.elim (htyp rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hval_hi : ∀ u : α,
      typeVal (w u) (twoAgentOneZeroAlloc u_hi typ M d u_hi) = w u 0 + (d : ℤ) * w u typ := by
    intro u
    rw [typeVal_fin3]
    rcases htyp_cases with rfl | rfl <;> simp [twoAgentOneZeroAlloc]
  have hval_lo : ∀ u : α,
      typeVal (w u) (twoAgentOneZeroAlloc u_hi typ M d u_lo) = ((M - d : ℕ) : ℤ) * w u typ := by
    intro u
    rw [typeVal_fin3]
    rcases htyp_cases with rfl | rfl <;> simp [twoAgentOneZeroAlloc, hne.symm]
  intro a₁ a₂ k hxk
  rcases hcov a₁ with h1 | h1 <;> rcases hcov a₂ with h2 | h2
  · rw [h1, h2]; linarith [hw u_hi k]
  · -- `u_hi` looking at `u_lo`:
    rw [h2] at hxk; rw [h1, h2]
    rw [hval_lo u_hi, hval_hi u_hi]
    have hkt : k = typ := by
      by_contra hne_k
      dsimp only [twoAgentOneZeroAlloc] at hxk
      simp [hne.symm, hne_k] at hxk
    subst hkt
    -- Since `d_sell ≤ d`, `(M - d : ℤ) - 1 - d = M - 2*d - 1 ≤ t_hi`:
    have hcnt : ((M - d : ℕ) : ℤ) - 1 - (d : ℤ) ≤ (t_hi : ℤ) := by
      dsimp only [d_sell] at hds; omega
    have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hw_hi)
    have hid : (((M - d : ℕ) : ℤ) - 1 - (d : ℤ)) * w u_hi k =
        ((M - d : ℕ) : ℤ) * w u_hi k - w u_hi k - (d : ℤ) * w u_hi k := by ring
    linarith [ht_hi_le, hm, hid]
  · -- `u_lo` looking at `u_hi`:
    rw [h2] at hxk; rw [h1, h2]
    rw [hval_hi u_lo, hval_lo u_lo]
    by_cases hk0 : k = 0
    · subst hk0
      have hle_cnt : (d : ℤ) ≤ ((M - d : ℕ) : ℤ) := by omega
      have hm := mul_le_mul_of_nonneg_right hle_cnt (le_of_lt hw_lo)
      linarith
    · have hkt : k = typ := by
        by_contra hne_k
        dsimp only [twoAgentOneZeroAlloc] at hxk
        simp [hk0, hne_k] at hxk
      subst hkt
      have hd_pos : 1 ≤ d := by
        dsimp only [twoAgentOneZeroAlloc] at hxk
        simpa [hk0] using hxk
      -- `1 ≤ d ≤ d_buy` implies `t_lo + 1 ≤ M - 2 * d + 1`:
      have ht_le_M : t_lo ≤ M := by
        dsimp only [d_buy] at hdb; omega
      have hcnt : (t_lo : ℤ) + 1 ≤ ((M - d : ℕ) : ℤ) - (d : ℤ) + 1 := by
        dsimp only [d_buy] at hdb; omega
      have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hw_lo)
      have hid : (((M - d : ℕ) : ℤ) - (d : ℤ) + 1) * w u_lo k =
          ((M - d : ℕ) : ℤ) * w u_lo k - (d : ℤ) * w u_lo k + w u_lo k := by ring
      linarith [ht_lo_gt, hm, hid]
  · rw [h1, h2]; linarith [hw u_lo k]
/-- Four-agent disjoint 2-vs-2 one-zero-each allocation:
`a_hi` receives `(1, d₁, 0)`, `a_lo` receives `(0, M₁ - d₁, 0)`, `b_hi` receives `(1, 0, d₂)`,
and the remaining agent (`b_lo`) receives `(0, 0, M₂ - d₂)`. -/
def twoCoalitionOneZeroEachAlloc
    (a_hi a_lo b_hi : Fin 4) (M₁ d₁ M₂ d₂ : ℕ) : Fin 4 → Fin 3 → ℕ :=
  fun i k =>
    if i = a_hi then
      if k = 0 then 1 else if k = 1 then d₁ else 0
    else if i = a_lo then
      if k = 1 then M₁ - d₁ else 0
    else if i = b_hi then
      if k = 0 then 1 else if k = 2 then d₂ else 0
    else
      if k = 2 then M₂ - d₂ else 0

/-- Column-sum conservation for `twoCoalitionOneZeroEachAlloc` across four pairwise distinct
agents `a_hi, a_lo, b_hi, b_lo : Fin 4`. -/
theorem isTypeCountAlloc_twoCoalitionOneZeroEachAlloc
    {a_hi a_lo b_hi b_lo : Fin 4}
    (ha_ne : a_hi ≠ a_lo) (hb_ne : b_hi ≠ b_lo)
    (hdisj11 : a_hi ≠ b_hi) (hdisj12 : a_hi ≠ b_lo)
    (hdisj21 : a_lo ≠ b_hi) (hdisj22 : a_lo ≠ b_lo)
    {m : Fin 3 → ℕ} (hm0 : m 0 = 2)
    {d₁ d₂ : ℕ} (hd₁ : d₁ ≤ m 1) (hd₂ : d₂ ≤ m 2) :
    IsTypeCountAlloc m (twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi (m 1) d₁ (m 2) d₂) := by
  let S4 : Finset (Fin 4) := insert a_hi (insert a_lo ({b_hi, b_lo} : Finset (Fin 4)))
  have hnot2 : a_lo ∉ ({b_hi, b_lo} : Finset (Fin 4)) := by
    simp [hdisj21, hdisj22]
  have hnot1 : a_hi ∉ insert a_lo ({b_hi, b_lo} : Finset (Fin 4)) := by
    simp [ha_ne, hdisj11, hdisj12]
  have hcard4 : S4.card = 4 := by
    dsimp [S4]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_pair hb_ne]
  have huniv : (Finset.univ : Finset (Fin 4)) = S4 := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S4) (by simp [hcard4])
  intro k
  rw [huniv]
  dsimp [S4]
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_pair hb_ne]
  simp only [twoCoalitionOneZeroEachAlloc, ↓reduceIte, ha_ne.symm, hdisj11.symm, hdisj12.symm,
    hdisj21.symm, hdisj22.symm, hb_ne.symm]
  fin_cases k <;> simp [hm0] <;> omega

/-- **Four-Agent Disjoint 2-vs-2 One-Zero-Each `EFX₀` Theorem**:
Whenever `{a_hi, a_lo}` and `{b_hi, b_lo}` partition `Fin 4` with
`w a_lo 0 * w a_hi 1 ≤ w a_hi 0 * w a_lo 1`, `w b_lo 0 * w b_hi 2 ≤ w b_hi 0 * w b_lo 2`,
`d₁ ∈ [d₁_sell, d₁_buy]`, and `d₂ ∈ [d₂_sell, d₂_buy]`, intra-coalition `EFX₀` holds
unconditionally within `{a_hi, a_lo}` and within `{b_hi, b_lo}`, reducing full `IsTypeCountEFX0 w`
solely to cross-coalition non-envy between `{a_hi, a_lo}` and `{b_hi, b_lo}`. -/
theorem isTypeCountEFX0_twoCoalitionOneZeroEachAlloc
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {a_hi a_lo b_hi b_lo : Fin 4}
    (ha_ne : a_hi ≠ a_lo) (hb_ne : b_hi ≠ b_lo)
    (hdisj11 : a_hi ≠ b_hi) (hdisj12 : a_hi ≠ b_lo)
    (hdisj21 : a_lo ≠ b_hi) (hdisj22 : a_lo ≠ b_lo)
    (hratio_A : w a_lo 0 * w a_hi 1 ≤ w a_hi 0 * w a_lo 1)
    (hratio_B : w b_lo 0 * w b_hi 2 ≤ w b_hi 0 * w b_lo 2)
    {M₁ d₁ M₂ d₂ : ℕ}
    (hd₁_lo : (M₁ - min M₁ (w a_hi 0 / w a_hi 1).toNat) / 2 ≤ d₁)
    (hd₁_hi : d₁ ≤ (M₁ - min M₁ (w a_lo 0 / w a_lo 1).toNat) / 2)
    (hd₂_lo : (M₂ - min M₂ (w b_hi 0 / w b_hi 2).toNat) / 2 ≤ d₂)
    (hd₂_hi : d₂ ≤ (M₂ - min M₂ (w b_lo 0 / w b_lo 2).toNat) / 2)
    (hA_to_B : ∀ a ∈ ({a_hi, a_lo} : Finset (Fin 4)), ∀ b ∈ ({b_hi, b_lo} : Finset (Fin 4)),
      ∀ k : Fin 3,
        1 ≤ twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂ b k →
        typeVal (w a) (twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂ b) - w a k ≤
          typeVal (w a) (twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂ a))
    (hB_to_A : ∀ b ∈ ({b_hi, b_lo} : Finset (Fin 4)), ∀ a ∈ ({a_hi, a_lo} : Finset (Fin 4)),
      ∀ k : Fin 3,
        1 ≤ twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂ a k →
        typeVal (w b) (twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂ a) - w b k ≤
          typeVal (w b) (twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂ b)) :
    IsTypeCountEFX0 w (twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let x := twoCoalitionOneZeroEachAlloc a_hi a_lo b_hi M₁ d₁ M₂ d₂
  let G₁ : Finset (Fin 4) := {a_hi, a_lo}
  let G₂ : Finset (Fin 4) := {b_hi, b_lo}
  have hpart : ∀ i : Fin 4, i ∈ G₁ ∨ i ∈ G₂ := by
    let S4 : Finset (Fin 4) := insert a_hi (insert a_lo G₂)
    have hnot2 : a_lo ∉ G₂ := by simp [G₂, hdisj21, hdisj22]
    have hnot1 : a_hi ∉ insert a_lo G₂ := by simp [G₂, ha_ne, hdisj11, hdisj12]
    have hcard4 : S4.card = 4 := by
      dsimp [S4]
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_pair hb_ne]
    have huniv : (Finset.univ : Finset (Fin 4)) = S4 :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ S4) (by simp [hcard4])).symm
    intro i
    have hi : i ∈ S4 := by rw [← huniv]; exact Finset.mem_univ i
    dsimp [S4] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi2
    · exact Or.inl (by simp [G₁])
    · rcases Finset.mem_insert.mp hi2 with rfl | hi3
      · exact Or.inl (by simp [G₁])
      · exact Or.inr hi3
  -- Intra-`G₁` via `isTypeCountEFX0_twoAgentOneZeroAlloc` on `{i : Fin 4 // i ∈ G₁}`:
  let uA_hi : {i : Fin 4 // i ∈ G₁} := ⟨a_hi, by simp [G₁]⟩
  let uA_lo : {i : Fin 4 // i ∈ G₁} := ⟨a_lo, by simp [G₁]⟩
  have hne_uA : uA_hi ≠ uA_lo := fun h => ha_ne (congrArg Subtype.val h)
  have hcov_uA : ∀ u : {i : Fin 4 // i ∈ G₁}, u = uA_hi ∨ u = uA_lo := by
    intro u
    rcases Finset.mem_insert.mp u.2 with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
  have hefx_G₁ := (isTypeCountEFX0_twoAgentOneZeroAlloc
    (w := fun u : {i : Fin 4 // i ∈ G₁} => w u.1) (fun u k => hw_nn u.1 k)
    hne_uA hcov_uA (by decide : (1 : Fin 3) ≠ 0) (hpos a_hi 1) (hpos a_lo 1) hratio_A M₁).2.2
    d₁ hd₁_lo hd₁_hi
  have hx_eq_G₁ : ∀ u : {i : Fin 4 // i ∈ G₁},
      x u.1 = twoAgentOneZeroAlloc uA_hi 1 M₁ d₁ u := by
    intro u
    rcases hcov_uA u with rfl | rfl
    · funext k; simp [x, uA_hi, twoCoalitionOneZeroEachAlloc, twoAgentOneZeroAlloc]
    · funext k; simp [x, uA_hi, uA_lo, twoCoalitionOneZeroEachAlloc, twoAgentOneZeroAlloc,
        ha_ne.symm, hne_uA.symm]
  -- Intra-`G₂` via `isTypeCountEFX0_twoAgentOneZeroAlloc` on `{i : Fin 4 // i ∈ G₂}`:
  let uB_hi : {i : Fin 4 // i ∈ G₂} := ⟨b_hi, by simp [G₂]⟩
  let uB_lo : {i : Fin 4 // i ∈ G₂} := ⟨b_lo, by simp [G₂]⟩
  have hne_uB : uB_hi ≠ uB_lo := fun h => hb_ne (congrArg Subtype.val h)
  have hcov_uB : ∀ u : {i : Fin 4 // i ∈ G₂}, u = uB_hi ∨ u = uB_lo := by
    intro u
    rcases Finset.mem_insert.mp u.2 with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))
  have hefx_G₂ := (isTypeCountEFX0_twoAgentOneZeroAlloc
    (w := fun u : {i : Fin 4 // i ∈ G₂} => w u.1) (fun u k => hw_nn u.1 k)
    hne_uB hcov_uB (by decide : (2 : Fin 3) ≠ 0) (hpos b_hi 2) (hpos b_lo 2) hratio_B M₂).2.2
    d₂ hd₂_lo hd₂_hi
  have hx_eq_G₂ : ∀ u : {i : Fin 4 // i ∈ G₂},
      x u.1 = twoAgentOneZeroAlloc uB_hi 2 M₂ d₂ u := by
    intro u
    rcases hcov_uB u with rfl | rfl
    · funext k; simp [x, uB_hi, twoCoalitionOneZeroEachAlloc, twoAgentOneZeroAlloc,
        hdisj11.symm, hdisj21.symm]
    · funext k; simp [x, uB_hi, uB_lo, twoCoalitionOneZeroEachAlloc, twoAgentOneZeroAlloc,
        hdisj12.symm, hdisj22.symm, hb_ne.symm, hne_uB.symm]
  intro i j k hxk
  rcases hpart i with hi1 | hi2 <;> rcases hpart j with hj1 | hj2
  · have h := hefx_G₁ ⟨i, hi1⟩ ⟨j, hj1⟩ k (by rwa [← hx_eq_G₁ ⟨j, hj1⟩])
    simpa [← hx_eq_G₁ ⟨i, hi1⟩, ← hx_eq_G₁ ⟨j, hj1⟩] using h
  · exact hA_to_B i hi1 j hj2 k hxk
  · exact hB_to_A i hi2 j hj1 k hxk
  · have h := hefx_G₂ ⟨i, hi2⟩ ⟨j, hj2⟩ k (by rwa [← hx_eq_G₂ ⟨j, hj2⟩])
    simpa [← hx_eq_G₂ ⟨i, hi2⟩, ← hx_eq_G₂ ⟨j, hj2⟩] using h

end TwoCoalitionSpillover

end TruthMines.AdditiveEFX
