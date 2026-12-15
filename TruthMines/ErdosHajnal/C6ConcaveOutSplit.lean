/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6SubpolyCascadeAndBlockadeFloor

/-!
# Concave Real-Power Deficit Bound and Sub-`4 / 9` Max-Co-Degree `2`-Block Complete-Blockade Closure for Single-Forbidden `C_6`

This module closes the sub-`4 / 9` maximum-co-degree regime across **both** global active nodes `W`
and intermediate-`α` transition-cascade tails `U_tail = B_ext (Fin.last s')` with **zero**
`subIndepNum` or `InducedFree` hypothesis:

1. **Calculus-Free Real-Power Increment Inequality** (`rpow_add_le_add_two_mul_of_mul_le_half`):
   * Proves via `Real.log_le_sub_one_of_pos` and `Real.add_one_le_exp` that
     `(x + d) ^ c ≤ x ^ c + 2 * c * d * x ^ (c - 1)` whenever `0 < x`, `0 ≤ d`, `0 < c`, and
     `c * (d / x) ≤ 1 / 2`.
2. **Sub-`4 / 9` Max-Co-Degree `2`-Block `Out₂` `c`-Power Superadditivity & Operadic Flattening**
   (`smallMaxCoDeg_twoBlock_outSplit_closes_rpow`, `operadicTail_smallMaxCoDeg_closes_or_highCoDeg`):
   * On **any** nonempty vertex subset `U` (`0 < c ≤ 1 / 24`) with uniform non-degree bound `D_max`
     satisfying `4 * (D_max + 1) ^ 2 ≤ U.card` and `D_max ^ 9 ≤ U.card ^ 4`, either `U` is already
     a clique (`(U.card : ℝ) ^ c ≤ (subCliqueNum G U : ℝ)`) or rooting at a max-non-degree vertex
     `r_star ∈ U` (`1 ≤ Δ ≤ D_max`) automatically eliminates the midpoint branch
     (`L₂.card ≤ Δ ^ 2`, `3 * U.card ≤ 4 * Out₂.card`) and extracts an exact `2`-block complete
     pair `IsCompletePair G L₁ Out₂` satisfying **`(U.card : ℝ) ^ c ≤ (L₁.card : ℝ) ^ c + (Out₂.card : ℝ) ^ c`**,
     flattening directly into any outer `(s' + 1)`-block cascade blockade `B_ext`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalConcaveOutSplitSection

open Classical

/-- **Calculus-Free Real-Power Increment Inequality**:
For `0 < x`, `0 ≤ d`, `0 < c`, and `c * (d / x) ≤ 1 / 2`,
`(x + d) ^ c ≤ x ^ c + 2 * c * d * x ^ (c - 1)`. -/
theorem rpow_add_le_add_two_mul_of_mul_le_half
    {x d c : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hc : 0 < c) (hcd : c * (d / x) ≤ 1 / 2) :
    (x + d) ^ c ≤ x ^ c + 2 * c * d * x ^ (c - 1) := by
  let t : ℝ := d / x
  have ht_nn : 0 ≤ t := div_nonneg hd hx.le
  have h1t_pos : 0 < 1 + t := by linarith
  let y : ℝ := c * t
  have hy_nn : 0 ≤ y := mul_nonneg hc.le ht_nn
  have hy_half : y ≤ 1 / 2 := hcd
  have h1t_rpow : (1 + t) ^ c ≤ Real.exp y := by
    rw [Real.rpow_def_of_pos h1t_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log (1 + t) ≤ t := by
      linarith [Real.log_le_sub_one_of_pos h1t_pos]
    calc Real.log (1 + t) * c ≤ t * c := mul_le_mul_of_nonneg_right hlog hc.le
      _ = y := mul_comm t c
  have hexp_le : Real.exp y ≤ 1 + 2 * y := by
    have h_neg : 1 - y ≤ Real.exp (- y) := by
      linarith [Real.add_one_le_exp (- y)]
    have h1y_pos : 0 < 1 - y := by linarith
    have hexp_cancel : Real.exp (- y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hquad : 1 ≤ (1 - y) * (1 + 2 * y) := by nlinarith
    have hmul_le : (1 - y) * Real.exp y ≤ (1 - y) * (1 + 2 * y) := by
      calc (1 - y) * Real.exp y
          ≤ Real.exp (- y) * Real.exp y :=
            mul_le_mul_of_nonneg_right h_neg (Real.exp_pos y).le
        _ = 1 := hexp_cancel
        _ ≤ (1 - y) * (1 + 2 * y) := hquad
    exact le_of_mul_le_mul_left hmul_le h1y_pos
  have hxd_eq : x + d = x * (1 + t) := by
    dsimp only [t]
    field_simp [hx.ne']
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hsub_eq : x ^ c / x = x ^ (c - 1) := by
    rw [Real.rpow_sub hx c 1, Real.rpow_one]
  calc (x + d) ^ c
      = (x * (1 + t)) ^ c := by rw [hxd_eq]
    _ = x ^ c * (1 + t) ^ c := Real.mul_rpow hx.le h1t_pos.le
    _ ≤ x ^ c * (1 + 2 * y) :=
        mul_le_mul_of_nonneg_left (h1t_rpow.trans hexp_le) hxc_pos.le
    _ = x ^ c + 2 * c * d * (x ^ c / x) := by
        dsimp only [y, t]
        field_simp [hx.ne']
    _ = x ^ c + 2 * c * d * x ^ (c - 1) := by rw [hsub_eq]

/-- **Sub-`4 / 9` Max-Co-Degree `2`-Block Complete-Blockade `c`-Power Closure (Zero `α` Bound)**:
Let `U : Finset V` (`U.Nonempty`, `0 < c ≤ 1 / 24`) have uniform non-degree bound `D_max : ℕ`
satisfying `4 * (D_max + 1) ^ 2 ≤ U.card` and `D_max ^ 9 ≤ U.card ^ 4`. Then **either**:
1. `U` is already a clique: `(U.card : ℝ) ^ c ≤ (subCliqueNum G U : ℝ)`, **or**
2. `U` contains an exact `2`-block complete pair `IsCompletePair G L₁ Out₂` (`L₁ ⊆ U`, `Out₂ ⊆ U`,
   `L₁.Nonempty`, `Out₂.Nonempty`, `subIndepNum G L₁ + 1 ≤ subIndepNum G U`,
   `3 * U.card ≤ 4 * Out₂.card`) satisfying unweighted `c`-power superadditivity:
   **`(U.card : ℝ) ^ c ≤ (L₁.card : ℝ) ^ c + (Out₂.card : ℝ) ^ c`**. -/
theorem smallMaxCoDeg_twoBlock_outSplit_closes_rpow
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {D_max : ℕ} {c : ℝ}
    (hU_ne : U.Nonempty)
    (hc_pos : 0 < c)
    (hc_le : c ≤ 1 / 24)
    (hD_bound : ∀ u ∈ U, (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ D_max)
    (h4_sq : 4 * (D_max + 1) ^ 2 ≤ U.card)
    (h9_4 : D_max ^ 9 ≤ U.card ^ 4) :
    (U.card : ℝ) ^ c ≤ (subCliqueNum G U : ℝ) ∨
    (∃ L₁ Out₂ : Finset V,
      L₁ ⊆ U ∧ Out₂ ⊆ U ∧ L₁.Nonempty ∧ Out₂.Nonempty ∧
      subIndepNum G L₁ + 1 ≤ subIndepNum G U ∧
      3 * U.card ≤ 4 * Out₂.card ∧
      IsCompletePair G L₁ Out₂ ∧
      (U.card : ℝ) ^ c ≤ (L₁.card : ℝ) ^ c + (Out₂.card : ℝ) ^ c) := by
  let degU : V → ℕ := fun u => (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card
  obtain ⟨r_star, hr_U, hmax⟩ := Finset.exists_max_image U degU hU_ne
  let Δ := degU r_star
  have hΔ_le_D : Δ ≤ D_max := hD_bound r_star hr_U
  have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_ne.card_pos
  by_cases hΔ0 : Δ = 0
  · left
    have hclq_U : G.IsClique (U : Set V) := by
      intro u hu w hw hne
      by_contra hnadj
      have hmem : w ∈ U.filter (fun z => u ≠ z ∧ ¬ G.Adj u z) :=
        Finset.mem_filter.mpr ⟨hw, hne, hnadj⟩
      have hpos : 1 ≤ degU u := Finset.card_pos.mpr ⟨w, hmem⟩
      have hle0 : degU u ≤ 0 := hΔ0 ▸ hmax u hu
      omega
    have hU_le_cl : (U.card : ℝ) ≤ (subCliqueNum G U : ℝ) := by
      exact_mod_cast card_le_subCliqueNum_of_subset (Finset.Subset.refl U) hclq_U
    calc (U.card : ℝ) ^ c ≤ (U.card : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith)
      _ = (U.card : ℝ) := Real.rpow_one _
      _ ≤ (subCliqueNum G U : ℝ) := hU_le_cl
  · right
    have hΔ_pos : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
    let L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)
    let B₁ := insert r_star L₁
    have hL₁_U : L₁ ⊆ U := Finset.filter_subset _ U
    have hB₁_U : B₁ ⊆ U := Finset.insert_subset_iff.mpr ⟨hr_U, hL₁_U⟩
    have hr_not_L₁ : r_star ∉ L₁ := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hL₁_card : L₁.card = Δ := rfl
    have hB₁_card : B₁.card = Δ + 1 := by
      rw [Finset.card_insert_of_notMem hr_not_L₁, hL₁_card]
    have hanti_rL₁ : IsAnticompletePair G ({r_star} : Finset V) L₁ := by
      refine ⟨Finset.disjoint_singleton_left.mpr hr_not_L₁, fun x hx y hy => ?_⟩
      rw [Finset.mem_singleton.mp hx]
      exact (Finset.mem_filter.mp hy).2.2
    have hind_L₁ : subIndepNum G L₁ + 1 ≤ subIndepNum G U := by
      have h1 := subIndepNum_add_le_of_isAnticompletePair G
        (Finset.singleton_subset_iff.mpr hr_U) hL₁_U hanti_rL₁
      have hsing : 1 ≤ subIndepNum G ({r_star} : Finset V) :=
        one_le_subIndepNum (Finset.singleton_nonempty r_star)
      omega
    let U₁ := U \ B₁
    have hU₁_U : U₁ ⊆ U := Finset.sdiff_subset
    have hU₁_add : U₁.card + B₁.card = U.card := Finset.card_sdiff_add_card_eq_card hB₁_U
    let M' : V → Finset V := fun y => U₁.filter (fun z => y ≠ z ∧ ¬ G.Adj y z)
    let L₂ := L₁.biUnion M'
    have hL₂_U₁ : L₂ ⊆ U₁ := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ U₁)
    have hL₂_le : L₂.card ≤ Δ ^ 2 := by
      calc L₂.card ≤ ∑ y ∈ L₁, (M' y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ L₁, Δ := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            exact (Finset.card_le_card (Finset.filter_subset_filter _ hU₁_U)).trans
              (hmax y (hL₁_U hy))
        _ = Δ ^ 2 := by rw [Finset.sum_const, hL₁_card, smul_eq_mul, sq]
    let Out₂ := U₁ \ L₂
    have hOut_U : Out₂ ⊆ U := Finset.sdiff_subset.trans hU₁_U
    have hOut_add : Out₂.card + L₂.card = U₁.card := Finset.card_sdiff_add_card_eq_card hL₂_U₁
    have hcomp_LO : IsCompletePair G L₁ Out₂ := by
      refine ⟨Finset.disjoint_left.mpr (fun y hyL hzO => ?_), fun y hyL z hzO => ?_⟩
      · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hzO)).2 (Finset.mem_insert_of_mem hyL)
      · obtain ⟨hzU₁, hz_notL₂⟩ := Finset.mem_sdiff.mp hzO
        have hyz_ne : y ≠ z := fun h =>
          (Finset.mem_sdiff.mp hzU₁).2 (Finset.mem_insert_of_mem (h ▸ hyL))
        by_contra hnadj
        exact hz_notL₂ (Finset.mem_biUnion.mpr ⟨y, hyL, Finset.mem_filter.mpr ⟨hzU₁, hyz_ne, hnadj⟩⟩)
    have hdiff_le_D : U.card - Out₂.card ≤ (D_max + 1) ^ 2 := by
      have h1 : (Δ + 1) + Δ ^ 2 ≤ (D_max + 1) ^ 2 := by nlinarith
      omega
    have hdiff_le_3Δ : U.card - Out₂.card ≤ 3 * Δ ^ 2 := by
      have h3 : (Δ + 1) + Δ ^ 2 ≤ 3 * Δ ^ 2 := by nlinarith
      omega
    have h3_4_Out : 3 * U.card ≤ 4 * Out₂.card := by omega
    have hOut_ne : Out₂.Nonempty := Finset.card_pos.mp (by omega)
    have hL₁_ne : L₁.Nonempty := Finset.card_pos.mp (by omega)
    let x : ℝ := (Out₂.card : ℝ)
    let d : ℝ := ((U.card - Out₂.card : ℕ) : ℝ)
    have hx_pos : 0 < x := by dsimp only [x]; exact_mod_cast hOut_ne.card_pos
    have hd_nn : 0 ≤ d := Nat.cast_nonneg _
    have hxd_U : x + d = (U.card : ℝ) := by
      have hle_UO : Out₂.card ≤ U.card := Finset.card_le_card hOut_U
      dsimp only [x, d]
      exact_mod_cast Nat.add_sub_of_le hle_UO
    have hd_le_x : d ≤ x := by
      have : U.card - Out₂.card ≤ Out₂.card := by omega
      dsimp only [x, d]; exact_mod_cast this
    have hcd_half : c * (d / x) ≤ 1 / 2 := by
      have hdx1 : d / x ≤ 1 := (div_le_one hx_pos).mpr hd_le_x
      calc c * (d / x) ≤ (1 / 24) * 1 :=
            mul_le_mul hc_le hdx1 (div_nonneg hd_nn hx_pos.le) (by positivity)
        _ ≤ 1 / 2 := by norm_num
    have hconc := rpow_add_le_add_two_mul_of_mul_le_half hx_pos hd_nn hc_pos hcd_half
    rw [hxd_U] at hconc
    have hU1c_pos : 0 < (U.card : ℝ) ^ (1 - c) :=
      Real.rpow_pos_of_pos (by linarith) (1 - c)
    have hx_inv : x ^ (c - 1) ≤ 4 / (U.card : ℝ) ^ (1 - c) := by
      have hU4_le_x : (U.card : ℝ) / 4 ≤ x := by
        have : (U.card : ℝ) ≤ 4 * x := by
          dsimp only [x]; exact_mod_cast (by omega : U.card ≤ 4 * Out₂.card)
        linarith
      have h1c_nn : 0 ≤ 1 - c := by linarith
      have h4_1c : (4 : ℝ) ^ (1 - c) ≤ 4 := by
        calc (4 : ℝ) ^ (1 - c) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
      have hlow : (U.card : ℝ) ^ (1 - c) / 4 ≤ x ^ (1 - c) := by
        calc (U.card : ℝ) ^ (1 - c) / 4
            ≤ (U.card : ℝ) ^ (1 - c) / (4 : ℝ) ^ (1 - c) :=
              div_le_div_of_nonneg_left hU1c_pos.le (Real.rpow_pos_of_pos (by norm_num) _) h4_1c
          _ = ((U.card : ℝ) / 4) ^ (1 - c) :=
              (Real.div_rpow (by linarith) (by norm_num) (1 - c)).symm
          _ ≤ x ^ (1 - c) := Real.rpow_le_rpow (by positivity) hU4_le_x h1c_nn
      have hneg_eq : x ^ (c - 1) = (x ^ (1 - c))⁻¹ := by
        have hc1 : c - 1 = - (1 - c) := by ring
        rw [hc1, Real.rpow_neg hx_pos.le]
      rw [hneg_eq]
      have hinv := inv_anti₀ (div_pos hU1c_pos (by norm_num : (0 : ℝ) < 4)) hlow
      rwa [inv_div] at hinv
    have hΔ2_le_U1c : (Δ : ℝ) ^ (2 : ℕ) ≤ (U.card : ℝ) ^ (1 - c) := by
      have h9 : (Δ : ℝ) ^ (9 : ℕ) ≤ (U.card : ℝ) ^ (4 : ℕ) := by
        have hnat : Δ ^ 9 ≤ U.card ^ 4 :=
          (Nat.pow_le_pow_left hΔ_le_D 9).trans h9_4
        exact_mod_cast hnat
      have hrpow := Real.rpow_le_rpow (by positivity) h9 (by positivity : (0 : ℝ) ≤ 2 / 9)
      have hlhs : ((Δ : ℝ) ^ (9 : ℕ)) ^ (2 / 9 : ℝ) = (Δ : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (Δ : ℝ) 9, ← Real.rpow_natCast (Δ : ℝ) 2,
          ← Real.rpow_mul (Nat.cast_nonneg Δ)]
        norm_num
      have hrhs : ((U.card : ℝ) ^ (4 : ℕ)) ^ (2 / 9 : ℝ) = (U.card : ℝ) ^ (8 / 9 : ℝ) := by
        rw [← Real.rpow_natCast (U.card : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg U.card)]
        norm_num
      rw [hlhs, hrhs] at hrpow
      exact hrpow.trans (Real.rpow_le_rpow_of_exponent_le hU_ge1 (by linarith))
    have hdef_le : 2 * c * d * x ^ (c - 1) ≤ (L₁.card : ℝ) ^ c := by
      have hd_3Δ : d ≤ 3 * (Δ : ℝ) ^ (2 : ℕ) := by
        dsimp only [d]; exact_mod_cast hdiff_le_3Δ
      have h24c : 24 * c ≤ 1 := by linarith
      have h1_le_Lc : (1 : ℝ) ≤ (L₁.card : ℝ) ^ c :=
        Real.one_le_rpow (by rw [hL₁_card]; exact_mod_cast hΔ_pos) hc_pos.le
      calc 2 * c * d * x ^ (c - 1)
          ≤ 2 * c * (3 * (Δ : ℝ) ^ (2 : ℕ)) * (4 / (U.card : ℝ) ^ (1 - c)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hd_3Δ (by positivity))
              hx_inv (by positivity) (by positivity)
        _ = (24 * c) * ((Δ : ℝ) ^ (2 : ℕ) / (U.card : ℝ) ^ (1 - c)) := by ring
        _ ≤ 1 * 1 := by
            refine mul_le_mul h24c
              ((div_le_one hU1c_pos).mpr hΔ2_le_U1c) (by positivity) (by norm_num)
        _ = 1 := by ring
        _ ≤ (L₁.card : ℝ) ^ c := h1_le_Lc
    refine ⟨L₁, Out₂, hL₁_U, hOut_U, hL₁_ne, hOut_ne, hind_L₁, h3_4_Out, hcomp_LO, ?_⟩
    linarith

/-- **Operadic Tail Sub-`4 / 9` Max-Co-Degree Closure vs. Super-`(4 / 9)` Co-Degree Lower Bound**:
On any `(s' + 1)`-block complete blockade `B_ext : Fin (s' + 1) → Finset V` inside `W`
(`0 < c ≤ 1 / 24`, `0 ≤ E`) whose tail `U_tail = B_ext (Fin.last s')` has uniform non-degree bound
`D_max` (`∀ u ∈ U_tail, nondeg_{U_tail}(u) ≤ D_max`), **either**:
1. `U_tail` is already a clique (`(U_tail.card : ℝ) ^ c ≤ (subCliqueNum G U_tail : ℝ)`),
2. `B_ext` flattens into an `(s' + 2)`-block complete blockade `B_full : Fin (s' + 2) → Finset V`
   satisfying both floor-equipped and `α`-weighted potential bounds
   `((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) + (U_tail.card : ℝ) ^ c ≤ ...`, **or**
3. `U_tail` is forced into the high-co-degree regime
   `U_tail.card < 4 * (D_max + 1) ^ 2 ∨ U_tail.card ^ 4 < D_max ^ 9`. -/
theorem operadicTail_smallMaxCoDeg_closes_or_highCoDeg
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {M₁ s' D_max : ℕ} {c E : ℝ}
    {B_ext : Fin (s' + 1) → Finset V}
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 24) (hE_nn : 0 ≤ E)
    (hB_props : ∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty)
    (hB_blk : IsCompleteBlockade G B_ext)
    (hD_bound : ∀ u ∈ B_ext (Fin.last s'),
      ((B_ext (Fin.last s')).filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ D_max) :
    let U_tail := B_ext (Fin.last s')
    (U_tail.card : ℝ) ^ c ≤ (subCliqueNum G U_tail : ℝ) ∨
    (∃ B_full : Fin (s' + 2) → Finset V,
      (∀ i : Fin (s' + 2), B_full i ⊆ W ∧ (B_full i).Nonempty) ∧
      IsCompleteBlockade G B_full ∧
      ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) + (U_tail.card : ℝ) ^ c ≤
        ∑ i : Fin (s' + 2),
          max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
            (((B_full i).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E) ∧
      (∑ j : Fin s',
          ((B_ext j.castSucc).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) +
        (U_tail.card : ℝ) ^ c ≤
        ∑ i : Fin (s' + 2),
          ((B_full i).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E) ∨
    (U_tail.card < 4 * (D_max + 1) ^ 2 ∨ U_tail.card ^ 4 < D_max ^ 9) := by
  let U_tail := B_ext (Fin.last s')
  by_cases h4 : 4 * (D_max + 1) ^ 2 ≤ U_tail.card
  · by_cases h9 : D_max ^ 9 ≤ U_tail.card ^ 4
    · rcases smallMaxCoDeg_twoBlock_outSplit_closes_rpow G (hB_props (Fin.last s')).2
          hc_pos hc_le hD_bound h4 h9 with
        hclq | ⟨L₁, Out₂, hL₁_sub, hOut_sub, hL₁_ne, hOut_ne, _, _, hcomp_LO, hsum_c⟩
      · exact Or.inl hclq
      · right; left
        let X : Fin 2 → Finset V := Fin.cases L₁ (fun _ : Fin 1 => Out₂)
        have hX_props : ∀ t : Fin 2, X t ⊆ B_ext (Fin.last s') ∧ (X t).Nonempty :=
          Fin.cases ⟨hL₁_sub, hL₁_ne⟩ (fun _ => ⟨hOut_sub, hOut_ne⟩)
        have hX_blk : IsCompleteBlockade G X := by
          refine Fin.cases ?_ ?_
          · refine Fin.cases (fun h => (h rfl).elim) (fun _ _ => hcomp_LO)
          · intro i₀
            refine Fin.cases (fun _ => ⟨hcomp_LO.1.symm, fun x hx y hy => (hcomp_LO.2 y hy x hx).symm⟩)
              (fun i₁ h => (h (congrArg Fin.succ (Subsingleton.elim i₀ i₁))).elim)
        have hX_sum : (U_tail.card : ℝ) ^ c ≤ ∑ t : Fin 2, ((X t).card : ℝ) ^ c := by
          rw [Fin.sum_univ_two]
          exact hsum_c
        obtain ⟨B_f2, hBf2_props, hleft2, hright2, hBf2_blk, _, _⟩ :=
          completeBlockade_extend_last G hB_props hB_blk hX_props hX_blk
        have hcast2 : ∀ j : Fin s', B_f2 (Fin.castAdd 2 j) = B_ext j.castSucc := by
          intro j
          have hj : Fin.castAdd 2 j = ⟨j.1, by omega⟩ := by ext; rfl
          rw [hj, hleft2 j]
        have hnat2 : ∀ t : Fin 2, B_f2 (Fin.natAdd s' t) = X t := by
          intro t
          have ht : Fin.natAdd s' t = ⟨s' + t.1, by omega⟩ := by ext; rfl
          rw [ht, hright2 t]
        have hright_ge :
            (U_tail.card : ℝ) ^ c ≤
              ∑ t : Fin 2,
                ((B_f2 (Fin.natAdd s' t)).card : ℝ) ^ c *
                  ((subIndepNum G W : ℝ) /
                    (subIndepNum G (B_f2 (Fin.natAdd s' t)) : ℝ)) ^ E := by
          refine hX_sum.trans (Finset.sum_le_sum (fun t _ => ?_))
          rw [hnat2 t]
          have hXt_W : X t ⊆ W := (hX_props t).1.trans (hB_props (Fin.last s')).1
          have h1_ind : (1 : ℝ) ≤ (subIndepNum G (X t) : ℝ) := by
            exact_mod_cast one_le_subIndepNum (hX_props t).2
          have h1_div : (1 : ℝ) ≤ (subIndepNum G W : ℝ) / (subIndepNum G (X t) : ℝ) :=
            (one_le_div (by linarith)).mpr (by exact_mod_cast subIndepNum_mono hXt_W)
          calc ((X t).card : ℝ) ^ c = ((X t).card : ℝ) ^ c * 1 := (mul_one _).symm
            _ ≤ ((X t).card : ℝ) ^ c *
                  (((subIndepNum G W : ℝ) / (subIndepNum G (X t) : ℝ)) ^ E) :=
                mul_le_mul_of_nonneg_left (Real.one_le_rpow h1_div hE_nn) (by positivity)
        have halpha2 :
            (∑ j : Fin s',
                ((B_ext j.castSucc).card : ℝ) ^ c *
                  ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) +
              (U_tail.card : ℝ) ^ c ≤
            ∑ i : Fin (s' + 2),
              ((B_f2 i).card : ℝ) ^ c *
                ((subIndepNum G W : ℝ) / (subIndepNum G (B_f2 i) : ℝ)) ^ E := by
          rw [Fin.sum_univ_add]
          have hl :
              (∑ j : Fin s',
                  ((B_ext j.castSucc).card : ℝ) ^ c *
                    ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) =
                ∑ j : Fin s',
                  ((B_f2 (Fin.castAdd 2 j)).card : ℝ) ^ c *
                    ((subIndepNum G W : ℝ) /
                      (subIndepNum G (B_f2 (Fin.castAdd 2 j)) : ℝ)) ^ E :=
            Finset.sum_congr rfl (fun j _ => by rw [hcast2 j])
          rw [hl]
          exact add_le_add le_rfl hright_ge
        have hfloor2 :
            ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) + (U_tail.card : ℝ) ^ c ≤
              ∑ i : Fin (s' + 2),
                max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                  (((B_f2 i).card : ℝ) ^ c *
                    ((subIndepNum G W : ℝ) / (subIndepNum G (B_f2 i) : ℝ)) ^ E) := by
          rw [Fin.sum_univ_add]
          have hl :
              ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) ≤
                ∑ j : Fin s',
                  max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                    (((B_f2 (Fin.castAdd 2 j)).card : ℝ) ^ c *
                      ((subIndepNum G W : ℝ) /
                        (subIndepNum G (B_f2 (Fin.castAdd 2 j)) : ℝ)) ^ E) := by
            calc ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                = ∑ _j : Fin s', ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum (fun _ _ => le_max_left _ _)
          exact add_le_add hl (hright_ge.trans (Finset.sum_le_sum (fun _ _ => le_max_right _ _)))
        exact ⟨B_f2, hBf2_props, hBf2_blk, hfloor2, halpha2⟩
    · exact Or.inr (Or.inr (Or.inr (Nat.lt_of_not_le h9)))
  · exact Or.inr (Or.inr (Or.inl (Nat.lt_of_not_le h4)))

end ClassicalConcaveOutSplitSection

end TruthMines.ErdosHajnal
