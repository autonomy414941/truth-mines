/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroM1Eq4

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

/-!
# General `m 0 = 1, |A| = 2` (`M₁ ≥ 5`) Closed-Form Mechanisms and Master Reduction

This module provides the general-`(M₁, M₂)` building blocks for `m 0 = 1, |A| = 2`:

1. `exists_prio_waterfill_of_prices`: direct 3-level `(P, bFlag, -α)` priority water-filling
   for arbitrary integer price vectors `P : ι → ℤ` (requiring no Walrasian or non-negative
   surplus hypothesis).
2. `exists_pure_AB_dichotomy`: explicit zero-waterfilling 4-bundle dichotomy allocating
   `(1, k₀, 0)` and `(0, d₁, 0)` to `A = {0, 1}` and `(0, d₂, M₂ / 2)`,
   `(0, d₃, M₂ - M₂ / 2)` to `B = {2, 3}`.
3. `exists_forcedA_efx_priced_dichotomy`: `EFX₀`-anchored Forced-`A` water-filling dichotomy
   (`P s₀ = min(R_{s₀}, R_{ap} + α s₀ - (d₁ - 1) * β s₀)`) for arbitrary `d₃ ≤ d₂ ≤ d₁`,
   `1 ≤ d₁`, `d₁ + d₂ + d₃ = M₁`, including the `1 ≤ d₃ = d₂` parity shift.
4. `exists_forcedB_dichotomy`: unified 2-branch Forced-`B` water-filling dichotomy
   (`P 0 = P 1 + (d₁ - d₂) * β 1`) for arbitrary `d₃ ≤ d₂ ≤ d₁`, `1 ≤ d₂`,
   `d₁ + d₂ + d₃ = M₁` (covering both two-slot `d₃ = 0` for arbitrary `1 ≤ d₂ ≤ d₁` and
   three-slot `1 ≤ d₃`).
5. `one_zero_reduces_to_cardA2_M1_ge_five`: master `m 0 = 1` reduction combining
   `one_zero_reduces_to_cardA_eq_two`, `exists_one_zero_cardA2_of_M1_eq_three`, and
   `exists_one_zero_cardA2_of_M1_eq_four` to reduce all `m 0 = 1` four-agent three-type
   strict-order instances (`max_worst ≤ 2`, `1 < |N₀|`) to `β`-sorted `|A| = 2` with
   `5 ≤ M₁ ≤ M₂`, unfreezability `hunf`, and peeled low-surplus `hlow`.
-/

/-- Integer multiple gap witness for `D`-scaled counts. -/
theorem int_gap_mul_D {D : ℤ} (hD : 0 < D) (x y : ℕ) :
    IntGap D ((x : ℤ) * D) ((y : ℤ) * D) := by
  rcases lt_trichotomy x y with h | rfl | h
  · right; left
    have h1 : ((x : ℤ) + 1) * D ≤ (y : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
    linarith
  · left; rfl
  · right; right
    have h1 : ((y : ℤ) + 1) * D ≤ (x : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
    linarith

/-- Parity decomposition of `(M₂ : ℤ) * D` via `HM2 = ((M₂ / 2 : ℕ) : ℤ) * D`. -/
theorem m2D_half_cases (M₂ : ℕ) (D : ℤ) :
    (M₂ : ℤ) * D = 2 * (((M₂ / 2 : ℕ) : ℤ) * D) ∨
    (M₂ : ℤ) * D = 2 * (((M₂ / 2 : ℕ) : ℤ) * D) + D := by
  rcases Nat.mod_two_eq_zero_or_one M₂ with h0 | h1
  · left
    have hm : (M₂ : ℤ) = 2 * ((M₂ / 2 : ℕ) : ℤ) := by omega
    conv_lhs => rw [hm]
    ring
  · right
    have hm : (M₂ : ℤ) = 2 * ((M₂ / 2 : ℕ) : ℤ) + 1 := by omega
    conv_lhs => rw [hm]
    ring

/-- Modulo-3 decomposition of `(M₂ : ℤ) * D` via `TM2 = ((M₂ / 3 : ℕ) : ℤ) * D`. -/
theorem m2D_third_cases (M₂ : ℕ) (D : ℤ) :
    (M₂ : ℤ) * D = 3 * (((M₂ / 3 : ℕ) : ℤ) * D) ∨
    (M₂ : ℤ) * D = 3 * (((M₂ / 3 : ℕ) : ℤ) * D) + D ∨
    (M₂ : ℤ) * D = 3 * (((M₂ / 3 : ℕ) : ℤ) * D) + 2 * D := by
  have hmod : M₂ % 3 = 0 ∨ M₂ % 3 = 1 ∨ M₂ % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left
    have hm : (M₂ : ℤ) = 3 * ((M₂ / 3 : ℕ) : ℤ) := by omega
    conv_lhs => rw [hm]
    ring
  · right; left
    have hm : (M₂ : ℤ) = 3 * ((M₂ / 3 : ℕ) : ℤ) + 1 := by omega
    conv_lhs => rw [hm]
    ring
  · right; right
    have hm : (M₂ : ℤ) = 3 * ((M₂ / 3 : ℕ) : ℤ) + 2 := by omega
    conv_lhs => rw [hm]
    ring

/-- **Direct 3-Level `(P, bFlag, -α)` Priority Water-Filling Theorem**:
Applies `exists_discrete_waterfill` directly to any integer price vector `P : ι → ℤ` (without
requiring `P i ≤ val` or Walrasian inequalities), breaking ties first in favor of agents
preferring `b` over `a`, and second in favor of higher `α i = w i f0 * σ i`. -/
theorem exists_prio_waterfill_of_prices {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ}
    (f0 a b : Fin t)
    (hwf0_pos : ∀ i : ι, 0 < w i f0)
    (hwb_pos : ∀ i : ι, 0 < w i b)
    (P : ι → ℤ) (u : ℕ) :
    let D : ℤ := ∏ l : ι, w l b
    let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l b
    let α : ι → ℤ := fun i => w i f0 * σ i
    ∃ c : ι → ℕ,
      (∑ i : ι, c i = u) ∧
      (∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, w i a < w i b → w j b ≤ w j a → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι,
        ((w i a < w i b ∧ w j a < w j b) ∨ (w i b ≤ w i a ∧ w j b ≤ w j a)) →
        α j < α i → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) := by
  intro D σ α
  have hprod_pos : ∀ s : Finset ι, 0 < ∏ l ∈ s, w l b := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hwb_pos l)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : ι, 0 < σ i := fun i => hprod_pos _
  have hα_pos : ∀ i : ι, 0 < α i := fun i => mul_pos (hwf0_pos i) (hσ_pos i)
  let L : ℤ := 1 + ∑ l : ι, α l
  have hα_lt_L : ∀ i : ι, α i < L := by
    intro i
    have hle : α i ≤ ∑ l : ι, α l :=
      Finset.single_le_sum (f := α) (fun l _ => le_of_lt (hα_pos l)) (Finset.mem_univ i)
    dsimp [L]; linarith
  have hL_pos : 0 < L := by
    rcases ‹Nonempty ι› with ⟨i₀⟩
    linarith [hα_pos i₀, hα_lt_L i₀]
  let bFlag : ι → ℤ := fun i => if w i b ≤ w i a then 1 else 0
  have hbFlag_bds : ∀ i : ι, 0 ≤ bFlag i ∧ bFlag i ≤ 1 := by
    intro i; dsimp [bFlag]; split_ifs <;> omega
  let Pkey : ι → ℤ := fun i => (2 * P i + bFlag i) * L + (L - α i)
  let Dkey : ℤ := 2 * D * L
  have hDkey_pos : 0 < Dkey := mul_pos (by linarith) hL_pos
  rcases exists_discrete_waterfill Pkey hDkey_pos u with ⟨c, hc_sum, hc_wk⟩
  have hrem_bds : ∀ i : ι, 1 ≤ L - α i ∧ L - α i ≤ L - 1 := by
    intro i; have := hα_pos i; have := hα_lt_L i; omega
  refine ⟨c, hc_sum, ?_, ?_, ?_⟩
  · intro i j hcj
    have hwk := hc_wk i j hcj
    dsimp [Pkey, Dkey] at hwk
    have hri := hrem_bds i; have hrj := hrem_bds j
    have hbi := hbFlag_bds i; have hbj := hbFlag_bds j
    let qj : ℤ := 2 * (P j + ((c j - 1 : ℕ) : ℤ) * D) + bFlag j
    let qi : ℤ := 2 * (P i + (c i : ℤ) * D) + bFlag i
    have hmulL : (qj - qi) * L ≤ L - 2 := by
      have hid : (qj - qi) * L =
          ((2 * P j + bFlag j) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
          ((2 * P i + bFlag i) * L + (c i : ℤ) * (2 * D * L)) := by
        dsimp [qj, qi]; ring
      linarith
    have hq_le : qj ≤ qi := by
      by_contra hgt; push Not at hgt
      have h1 : 1 * L ≤ (qj - qi) * L := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hL_pos)
      linarith
    dsimp [qj, qi] at hq_le; omega
  · intro i j hi_lt hj_le hcj
    have hwk := hc_wk i j hcj
    have hfi : bFlag i = 0 := by dsimp [bFlag]; simp [not_le.mpr hi_lt]
    have hfj : bFlag j = 1 := by dsimp [bFlag]; simp [hj_le]
    dsimp [Pkey, Dkey] at hwk
    rw [hfi, hfj] at hwk
    have hri := hrem_bds i; have hrj := hrem_bds j
    let qj : ℤ := 2 * (P j + ((c j - 1 : ℕ) : ℤ) * D) + 1
    let qi : ℤ := 2 * (P i + (c i : ℤ) * D)
    have hmulL : (qj - qi) * L ≤ L - 2 := by
      have hid : (qj - qi) * L =
          ((2 * P j + 1) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
          ((2 * P i + 0) * L + (c i : ℤ) * (2 * D * L)) := by
        dsimp [qj, qi]; ring
      linarith
    have hq_le : qj ≤ qi := by
      by_contra hgt; push Not at hgt
      have h1 : 1 * L ≤ (qj - qi) * L := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hL_pos)
      linarith
    dsimp [qj, qi] at hq_le; omega
  · intro i j hsame hα_lt hcj
    have hwk := hc_wk i j hcj
    have hfeq : bFlag i = bFlag j := by
      rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · dsimp [bFlag]; simp [not_le.mpr hi, not_le.mpr hj]
      · dsimp [bFlag]; simp [hi, hj]
    dsimp [Pkey, Dkey] at hwk
    rw [hfeq] at hwk
    let δ : ℤ := (P j + ((c j - 1 : ℕ) : ℤ) * D) - (P i + (c i : ℤ) * D)
    have hmulL : 2 * δ * L ≤ -1 := by
      have hid : 2 * δ * L =
          ((2 * P j + bFlag j) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
          ((2 * P i + bFlag j) * L + (c i : ℤ) * (2 * D * L)) := by
        dsimp [δ]; ring
      linarith
    have hδ_neg : δ ≤ -1 := by
      by_contra hnn; push Not at hnn
      have h0 : 0 ≤ 2 * δ * L :=
        mul_nonneg (mul_nonneg (by norm_num) (by omega)) (le_of_lt hL_pos)
      linarith
    dsimp [δ] at hδ_neg; omega

/-- Packages `exists_prio_waterfill_of_prices` on `|A| = 2` (`0, 1 ∈ A`, `2, 3 ∈ B`) into `WFZ`
plus the four intra-coalition `α`-tiebreak inequalities. -/
theorem wfz_of_prio_waterfill
    {w : Fin 4 → Fin 3 → ℤ}
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {D : ℤ} (hD : 0 < D)
    {P : Fin 4 → ℤ} {c : Fin 4 → ℕ} {M₂ : ℕ}
    (hc_sum : ∑ i : Fin 4, c i = M₂)
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D)
    (hc_prio : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) :
    WFZ D (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) := by
  have hnn : ∀ i : Fin 4, 0 ≤ (c i : ℤ) * D := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD)
  have hsum4 : c 0 + c 1 + c 2 + c 3 = M₂ := by
    rw [← hc_sum, Fin.sum_univ_four]
  have hsumD : (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D = (M₂ : ℤ) * D := by
    have : (c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ) = (M₂ : ℤ) := by exact_mod_cast hsum4
    linarith [show (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D =
      ((c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ)) * D by ring,
      congrArg (· * D) this]
  have hor : ∀ i : Fin 4, (c i : ℤ) * D = 0 ∨ D ≤ (c i : ℤ) * D := by
    intro i
    rcases Nat.eq_zero_or_pos (c i) with h0 | hp
    · left; simp [h0]
    · right
      have h1 : (1 : ℤ) * D ≤ (c i : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
      linarith
  have hpos_of_D : ∀ i : Fin 4, D ≤ (c i : ℤ) * D → 1 ≤ c i := by
    intro i hle
    by_contra h0
    have hc0 : c i = 0 := by omega
    rw [hc0] at hle; simp at hle; omega
  have hsub : ∀ j : Fin 4, 1 ≤ c j → ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
    intro j hj
    have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
    rw [this]; ring
  refine ⟨hnn 0, hnn 1, hnn 2, hnn 3, hsumD, hor 0, hor 1, hor 2, hor 3, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc1 := hpos_of_D 0 h0
    have hw1 := hc_water 1 0 hc1
    have hp2 := hc_prio 2 0 h2B (le_of_lt h0A) hc1
    have hp3 := hc_prio 3 0 h3B (le_of_lt h0A) hc1
    rw [hsub 0 hc1] at hw1 hp2 hp3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h1
    have hc1 := hpos_of_D 1 h1
    have hw0 := hc_water 0 1 hc1
    have hp2 := hc_prio 2 1 h2B (le_of_lt h1A) hc1
    have hp3 := hc_prio 3 1 h3B (le_of_lt h1A) hc1
    rw [hsub 1 hc1] at hw0 hp2 hp3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h2
    have hc1 := hpos_of_D 2 h2
    have hw0 := hc_water 0 2 hc1
    have hw1 := hc_water 1 2 hc1
    have hw3 := hc_water 3 2 hc1
    rw [hsub 2 hc1] at hw0 hw1 hw3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h3
    have hc1 := hpos_of_D 3 h3
    have hw0 := hc_water 0 3 hc1
    have hw1 := hc_water 1 3 hc1
    have hw2 := hc_water 2 3 hc1
    rw [hsub 3 hc1] at hw0 hw1 hw2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Explicit Closed-Form 4-Bundle `pure_AB` Dichotomy**:
Assigns `(1, k₀, 0)` to `s₀ ∈ {0, 1}`, `(0, d₁, 0)` to `ap = 1 - s₀`, `(0, d₂, M₂ / 2)` to `b_lo`,
and `(0, d₃, M₂ - M₂ / 2)` to `b_hi` (`{b_lo, b_hi} = {2, 3}`, `2 ≤ M₂`). Either this allocation
is `IsTypeCountEFX0` or one of the `D`-scaled linear `EFX₀` obstructions holds. -/
theorem exists_pure_AB_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ M₂ k₀ d₁ d₂ d₃ : ℕ}
    (hd_sum : k₀ + d₁ + d₂ + d₃ = M₁) (hM₂ : 2 ≤ M₂)
    {s₀ ap b_lo b_hi : Fin 4}
    (hs0_A : s₀ = 0 ∨ s₀ = 1) (hap : ap = if s₀ = 0 then 1 else 0)
    (hb_pair : (b_lo = 2 ∧ b_hi = 3) ∨ (b_lo = 3 ∧ b_hi = 2)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    let HM2 : ℤ := Nat.cast (M₂ / 2) * D
    let M2D : ℤ := (M₂ : ℤ) * D
    let V : Fin 4 → Fin 4 → ℤ := fun i j =>
      if j = s₀ then α i + (k₀ : ℤ) * β i
      else if j = ap then (d₁ : ℤ) * β i
      else if j = b_lo then (d₂ : ℤ) * β i + HM2
      else (d₃ : ℤ) * β i + (M2D - HM2)
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ i : Fin 4,
      (i ≠ s₀ ∧ 1 ≤ k₀ ∧ (V i i < (k₀ : ℤ) * β i ∨ V i i < α i + ((k₀ - 1 : ℕ) : ℤ) * β i)) ∨
      (i ≠ ap ∧ 1 ≤ d₁ ∧ V i i < ((d₁ - 1 : ℕ) : ℤ) * β i) ∨
      (i ≠ b_lo ∧ (V i i < (d₂ : ℤ) * β i + HM2 - D ∨
        (1 ≤ d₂ ∧ V i i < ((d₂ - 1 : ℕ) : ℤ) * β i + HM2))) ∨
      (i ≠ b_hi ∧ (V i i < (d₃ : ℤ) * β i + (M2D - HM2) - D ∨
        (1 ≤ d₃ ∧ V i i < ((d₃ - 1 : ℕ) : ℤ) * β i + (M2D - HM2))))) := by
  intro σ D α β HM2 M2D V
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hdisj : s₀ ≠ ap ∧ s₀ ≠ b_lo ∧ s₀ ≠ b_hi ∧ ap ≠ b_lo ∧ ap ≠ b_hi ∧ b_lo ≠ b_hi := by
    rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (dsimp at hap; subst hap; decide)
  rcases hdisj with ⟨hs0_ap, hs0_blo, hs0_bhi, hap_blo, hap_bhi, hblo_bhi⟩
  have hcov : ∀ j : Fin 4, j = s₀ ∨ j = ap ∨ j = b_lo ∨ j = b_hi := by
    intro j
    rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (dsimp at hap; subst hap; fin_cases j <;> simp)
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    if j = s₀ then (if k = 0 then 1 else if k = 1 then k₀ else 0)
    else if j = ap then (if k = 1 then d₁ else 0)
    else if j = b_lo then (if k = 1 then d₂ else if k = 2 then M₂ / 2 else 0)
    else (if k = 1 then d₃ else if k = 2 then M₂ - M₂ / 2 else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    rw [Fin.sum_univ_four]
    rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (dsimp at hap; subst hap; fin_cases k <;> dsimp [x] <;> omega)
  have hx_scaled : ∀ i j : Fin 4, typeVal (w i) (x j) * σ i = V i j := by
    intro i j
    have hexp : typeVal (w i) (x j) * σ i =
        (x j 0 : ℤ) * α i + (x j 1 : ℤ) * β i + (x j 2 : ℤ) * D := by
      unfold typeVal
      rw [Fin.sum_univ_three]
      dsimp [α, β]
      calc ((x j 0 : ℤ) * w i 0 + (x j 1 : ℤ) * w i 1 + (x j 2 : ℤ) * w i 2) * σ i
          = (x j 0 : ℤ) * (w i 0 * σ i) + (x j 1 : ℤ) * (w i 1 * σ i) +
            (x j 2 : ℤ) * (w i 2 * σ i) := by ring
        _ = (x j 0 : ℤ) * (w i 0 * σ i) + (x j 1 : ℤ) * (w i 1 * σ i) + (x j 2 : ℤ) * D := by
            rw [hσD i]
    rw [hexp]
    rcases hcov j with hj | hj | hj | hj
    · rw [hj]; dsimp [x, V]; simp
    · rw [hj]; dsimp [x, V]; simp [hs0_ap.symm]
    · rw [hj]; dsimp [x, V, HM2]; simp [hs0_blo.symm, hap_blo.symm]
    · rw [hj]; dsimp [x, V, M2D, HM2]
      have h1 : b_hi ≠ s₀ := hs0_bhi.symm
      have h2 : b_hi ≠ ap := hap_bhi.symm
      have h3 : b_hi ≠ b_lo := hblo_bhi.symm
      simp only [h1, h2, h3, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
      have hcast_sub : ((M₂ - M₂ / 2 : ℕ) : ℤ) = (M₂ : ℤ) - (M₂ : ℤ) / 2 := by omega
      rw [hcast_sub, sub_mul]
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    unfold IsTypeCountEFX0 at hefx
    push Not at hefx
    rcases hefx with ⟨i, j, k, hxk, hlt⟩
    have hlt_sc : V i i < V i j - w i k * σ i := by
      have hm := mul_lt_mul_of_pos_right hlt (hσ_pos i)
      rw [sub_mul, hx_scaled i i, hx_scaled i j] at hm
      exact hm
    have hne : i ≠ j := by
      intro hij; subst hij
      have := mul_pos (hpos i k) (hσ_pos i)
      linarith
    have hpos_V : 0 ≤ V i i := by
      rw [← hx_scaled i i]
      exact mul_nonneg (by
        unfold typeVal; rw [Fin.sum_univ_three]
        have := hpos i 0; have := hpos i 1; have := hpos i 2
        positivity) (le_of_lt (hσ_pos i))
    refine ⟨i, ?_⟩
    rcases hcov j with hj | hj | hj | hj
    · subst hj
      left
      have hVs0 : V i j = α i + (k₀ : ℤ) * β i := by dsimp [V]; simp
      rw [hVs0] at hlt_sc
      dsimp [x] at hxk; simp at hxk
      fin_cases k
      · simp at hxk hlt_sc
        have hwi0 : w i 0 * σ i = α i := rfl
        rw [hwi0] at hlt_sc
        have hk0_pos : 1 ≤ k₀ := by
          by_contra hk0
          have hk0z : k₀ = 0 := by omega
          rw [hk0z] at hlt_sc; simp at hlt_sc; linarith
        exact ⟨hne, hk0_pos, Or.inl (by linarith)⟩
      · simp at hxk hlt_sc
        have hwi1 : w i 1 * σ i = β i := rfl
        rw [hwi1] at hlt_sc
        refine ⟨hne, hxk, Or.inr ?_⟩
        have hcast : ((k₀ - 1 : ℕ) : ℤ) * β i = (k₀ : ℤ) * β i - β i := by
          have : ((k₀ - 1 : ℕ) : ℤ) = (k₀ : ℤ) - 1 := by omega
          rw [this]; ring
        linarith
      · simp at hxk
    · right; left
      subst hj
      dsimp [x] at hxk; simp [hs0_ap.symm] at hxk
      fin_cases k
      · simp at hxk
      · simp at hxk
        refine ⟨hne, hxk, ?_⟩
        dsimp [V] at hlt_sc; simp [hs0_ap.symm] at hlt_sc
        have hcast : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
          have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          rw [this]; ring
        rw [hcast]
        change V i i < (d₁ : ℤ) * β i - β i at hlt_sc; linarith
      · simp at hxk
    · right; right; left
      subst hj
      dsimp [x] at hxk; simp [hs0_blo.symm, hap_blo.symm] at hxk
      refine ⟨hne, ?_⟩
      fin_cases k
      · simp at hxk
      · simp at hxk
        right; refine ⟨hxk, ?_⟩
        dsimp [V] at hlt_sc; simp [hs0_blo.symm, hap_blo.symm] at hlt_sc
        have hcast : ((d₂ - 1 : ℕ) : ℤ) * β i = (d₂ : ℤ) * β i - β i := by
          have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
          rw [this]; ring
        rw [hcast]
        change V i i < (d₂ : ℤ) * β i + HM2 - β i at hlt_sc; linarith
      · left
        dsimp [V] at hlt_sc; simp [hs0_blo.symm, hap_blo.symm] at hlt_sc
        rw [hσD i] at hlt_sc; linarith
    · right; right; right
      subst hj
      dsimp [x] at hxk; simp [hs0_bhi.symm, hap_bhi.symm, hblo_bhi.symm] at hxk
      refine ⟨hne, ?_⟩
      fin_cases k
      · simp at hxk
      · simp at hxk
        right; refine ⟨hxk, ?_⟩
        dsimp [V] at hlt_sc; simp [hs0_bhi.symm, hap_bhi.symm, hblo_bhi.symm] at hlt_sc
        have hcast : ((d₃ - 1 : ℕ) : ℤ) * β i = (d₃ : ℤ) * β i - β i := by
          have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
          rw [this]; ring
        rw [hcast]
        change V i i < (d₃ : ℤ) * β i + (M2D - HM2) - β i at hlt_sc; linarith
      · left
        dsimp [V] at hlt_sc; simp [hs0_bhi.symm, hap_bhi.symm, hblo_bhi.symm] at hlt_sc
        rw [hσD i] at hlt_sc; linarith

/-- **Fixed-`s₀` `EFX₀`-Anchored Forced-`A` Priority Water-Filling Dichotomy**:
For any fixed `s₀ ∈ {0, 1}` (`ap = 1 - s₀`) and `d₃ ≤ d₂ ≤ d₁`, `1 ≤ d₁`, `d₁ + d₂ + d₃ = M₁`
(without requiring any welfare comparison between `s₀` and `ap`), assigns `(1, 0, 0)` to `s₀`,
`(0, d₁, 0)` to `ap`, `(0, d₂, 0)` to `2`, `(0, d₃, 0)` to `3`, and runs priority water-filling on:
`P 3 = d₃ * β 3`, `P 2 = P 3 + (d₂ - d₃) * β 2`,
`P s₀ = imin (P 2 + α s₀ - d₂ * β s₀) (P 2 + (d₁ - d₂) * β ap + α s₀ - (d₁ - 1) * β s₀)`,
`P ap = imin (P 2 + (d₁ - d₂) * β ap) (P 2 + α s₀ - d₂ * β s₀ + d₁ * β ap - α ap)`.
Either this allocation is `IsTypeCountEFX0` or `WFZ` holds together with one of the pruned
`D`-scaled linear `EFX₀` obstructions. -/
theorem exists_forcedA_efx_priced_at
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (s₀_in : Fin 4) (hs0_in : s₀_in = 0 ∨ s₀_in = 1)
    {M₁ d₁ d₂ d₃ : ℕ}
    (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd1_pos : 1 ≤ d₁)
    (hd_sum : d₁ + d₂ + d₃ = M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (ap : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      ap = (if s₀_in = 0 then 1 else 0) ∧
      P 3 = (d₃ : ℤ) * β 3 ∧
      P 2 = P 3 + ((d₂ : ℤ) - (d₃ : ℤ)) * β 2 ∧
      P s₀_in = imin (P 2 + α s₀_in - (d₂ : ℤ) * β s₀_in)
        (P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀_in - ((d₁ - 1 : ℕ) : ℤ) * β s₀_in) ∧
      P ap = imin (P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap)
        (P 2 + α s₀_in - (d₂ : ℤ) * β s₀_in + (d₁ : ℤ) * β ap - α ap) ∧
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      (∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
        α j < α i → D ≤ (c j : ℤ) * D →
        P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) ∧
      (((c ap : ℤ) * D = 0 ∧ α s₀_in + (c s₀_in : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in) ∨
       (D ≤ (c ap : ℤ) * D ∧ α s₀_in + (c s₀_in : ℤ) * D < (d₁ : ℤ) * β s₀_in + (c ap : ℤ) * D - D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ (d₁ : ℤ) * β ap + (c ap : ℤ) * D < α ap + (c s₀_in : ℤ) * D - D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ α ap < D ∧ (d₁ : ℤ) * β ap + (c ap : ℤ) * D < (c s₀_in : ℤ) * D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < α 2 + (c s₀_in : ℤ) * D - D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ α 2 < D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < (c s₀_in : ℤ) * D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < α 3 + (c s₀_in : ℤ) * D - D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ α 3 < D ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < (c s₀_in : ℤ) * D) ∨
       ((d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 2 + (c ap : ℤ) * D) ∨
       ((d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 3 + (c ap : ℤ) * D) ∨
       (1 ≤ d₂ ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 3 + (c 2 : ℤ) * D) ∨
       (1 ≤ d₃ ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < ((d₃ - 1 : ℕ) : ℤ) * β 2 + (c 3 : ℤ) * D) ∨
       (D ≤ (c 3 : ℤ) * D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < (d₃ : ℤ) * β 2 + (c 3 : ℤ) * D - D) ∨
       (D ≤ (c 2 : ℤ) * D ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < (d₂ : ℤ) * β 3 + (c 2 : ℤ) * D - D))) := by
  intro σ D α β
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hβ_pos : ∀ i : Fin 4, 0 < β i := fun i => mul_pos (hpos i 1) (hσ_pos i)
  have hβ0_gt : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1_gt : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2_lt : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3_lt : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  let s₀ : Fin 4 := if s₀_in = 0 then 0 else 1
  let ap : Fin 4 := if s₀ = 0 then 1 else 0
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hs0_A : s₀ = 0 ∨ s₀ = 1 := by rw [hs0_eq]; exact hs0_in
  have hs0_ap_pair : (s₀ = 0 ∧ ap = 1) ∨ (s₀ = 1 ∧ ap = 0) := by
    rcases hs0_A with hs | hs
    · left; exact ⟨hs, by dsimp [ap]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [ap]; rw [hs]; decide⟩
  have hap_eq : ap = (if s₀_in = 0 then 1 else 0) := by dsimp [ap]; rw [hs0_eq]
  have hβs0_gt : D < β s₀ := by rcases hs0_A with h | h <;> rw [h] <;> assumption
  have hβap_gt : D < β ap := by
    rcases hs0_ap_pair with ⟨_, ha⟩ | ⟨_, ha⟩ <;> rw [ha] <;> assumption
  let p3 : ℤ := (d₃ : ℤ) * β 3
  let p2 : ℤ := p3 + ((d₂ : ℤ) - (d₃ : ℤ)) * β 2
  let ps0 : ℤ := imin (p2 + α s₀ - (d₂ : ℤ) * β s₀)
    (p2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - ((d₁ - 1 : ℕ) : ℤ) * β s₀)
  let pap : ℤ := imin (p2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap)
    (p2 + α s₀ - (d₂ : ℤ) * β s₀ + (d₁ : ℤ) * β ap - α ap)
  let P : Fin 4 → ℤ := fun i =>
    if i = s₀ then ps0 else if i = ap then pap else if i = 2 then p2 else p3
  have hdisj : s₀ ≠ ap ∧ s₀ ≠ 2 ∧ s₀ ≠ 3 ∧ ap ≠ 2 ∧ ap ≠ 3 := by
    rcases hs0_A with h | h <;> (dsimp [ap]; rw [h]; decide)
  rcases hdisj with ⟨hs0_ap, hs0_2, hs0_3, hap_2, hap_3⟩
  have hP3 : P 3 = p3 := by
    dsimp [P]; simp [hs0_3.symm, hap_3.symm]
  have hP2 : P 2 = p2 := by
    dsimp [P]; simp [hs0_2.symm, hap_2.symm]
  have hPs0 : P s₀ = ps0 := by dsimp [P]; simp
  have hPap : P ap = pap := by dsimp [P]; simp [hs0_ap.symm]
  rcases exists_prio_waterfill_of_prices (w := w) 0 1 2
      (fun i => hpos i 0) (fun i => hpos i 2) P M₂ with
    ⟨c, hc_sum, hc_water, hc_prio, hc_alpha⟩
  have hwf : WFZ D (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) :=
    wfz_of_prio_waterfill h0A h1A h2B h3B hD_pos hc_sum hc_water hc_prio
  have halpha_tie : ∀ i j : Fin 4,
      ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
      α j < α i → D ≤ (c j : ℤ) * D →
      P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D := by
    intro i j hcoal hα_lt hcjD
    have hcj1 : 1 ≤ c j := by
      by_contra h0; have hcz : c j = 0 := by omega
      rw [hcz] at hcjD; simp at hcjD; omega
    have hsame : (w i 1 < w i 2 ∧ w j 1 < w j 2) ∨ (w i 2 ≤ w i 1 ∧ w j 2 ≤ w j 1) := by
      rcases hcoal with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · right
        constructor
        · rcases hi with rfl | rfl <;> exact le_of_lt ‹_›
        · rcases hj with rfl | rfl <;> exact le_of_lt ‹_›
      · left
        constructor
        · rcases hi with rfl | rfl <;> assumption
        · rcases hj with rfl | rfl <;> assumption
    have hst := hc_alpha i j hsame hα_lt hcj1
    have hsub : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
      have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
      rw [this]; ring
    change P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D at hst
    rw [hsub] at hst; linarith
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    (if j = s₀ then (if k = 0 then 1 else 0)
     else if j = ap then (if k = 1 then d₁ else 0)
     else if j = 2 then (if k = 1 then d₂ else 0)
     else (if k = 1 then d₃ else 0)) + (if k = 2 then c j else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    have hc4 : c 0 + c 1 + c 2 + c 3 = M₂ := by rw [← hc_sum, Fin.sum_univ_four]
    rw [Fin.sum_univ_four]
    rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;>
      (dsimp [x]; rw [hs, ha]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    refine ⟨ap, P, c, hap_eq, hP3, ?_, ?_, ?_, hwf, halpha_tie, ?_⟩
    · rw [hP2, hP3]
    · rw [← hs0_eq, hPs0, hP2]
    · rw [hPap, hP2, ← hs0_eq]
    · rw [← hs0_eq]
      by_contra hno_obs
      apply hefx
      intro i j k hxk
      have hcov : ∀ u : Fin 4, u = s₀ ∨ u = ap ∨ u = 2 ∨ u = 3 := by
        intro u
        rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; fin_cases u <;> simp)
      have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
          (if v = s₀ then α u
           else if v = ap then (d₁ : ℤ) * β u
           else if v = 2 then (d₂ : ℤ) * β u
           else (d₃ : ℤ) * β u) + (c v : ℤ) * D := by
        intro u v
        have hexp : typeVal (w u) (x v) * σ u =
            (x v 0 : ℤ) * α u + (x v 1 : ℤ) * β u + (x v 2 : ℤ) * D := by
          unfold typeVal; rw [Fin.sum_univ_three]; dsimp [α, β]
          calc ((x v 0 : ℤ) * w u 0 + (x v 1 : ℤ) * w u 1 + (x v 2 : ℤ) * w u 2) * σ u
              = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) +
                (x v 2 : ℤ) * (w u 2 * σ u) := by ring
            _ = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) + (x v 2 : ℤ) * D := by
                rw [hσD u]
        rw [hexp]
        rcases hcov v with rfl | rfl | rfl | rfl
        · dsimp [x]; simp
        · dsimp [x]; simp [hs0_ap.symm]
        · dsimp [x]; simp [hs0_2.symm, hap_2.symm]
        · dsimp [x]; simp [hs0_3.symm, hap_3.symm]
      suffices hsc : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
        le_of_mul_le_mul_right hsc (hσ_pos i)
      rw [sub_mul, hx_sc i j, hx_sc i i]
      by_cases hij : i = j
      · subst hij
        have := mul_pos (hpos i k) (hσ_pos i)
        linarith
      have hPs0_1 : P s₀ ≤ P 2 + α s₀ - (d₂ : ℤ) * β s₀ := by
        rw [hPs0, hP2]; exact eq_min_le1_z rfl
      have hPs0_3 : P s₀ ≤ P 3 + α s₀ - (d₃ : ℤ) * β s₀ := by
        have h23 : ((d₂ : ℤ) - (d₃ : ℤ)) * β 2 ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β s₀ :=
          mul_le_mul_of_nonneg_left (by linarith) (by omega)
        rw [hP2] at hPs0_1; rw [hP3]; dsimp [p2] at hPs0_1; linarith
      have hPap_1 : P ap ≤ P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := by
        rw [hPap, hP2]; exact eq_min_le1_z rfl
      have hPap_3 : P ap ≤ P 3 + ((d₁ : ℤ) - (d₃ : ℤ)) * β ap := by
        have h23 : ((d₂ : ℤ) - (d₃ : ℤ)) * β 2 ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * β ap :=
          mul_le_mul_of_nonneg_left (by linarith) (by omega)
        rw [hP2] at hPap_1; rw [hP3]; dsimp [p2] at hPap_1; linarith
      have hcs_D : ∀ u : Fin 4, 1 ≤ c u → D ≤ (c u : ℤ) * D ∧ ((c u - 1 : ℕ) : ℤ) * D = (c u : ℤ) * D - D := by
        intro u hu
        constructor
        · have h1 := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c u : ℤ)) (le_of_lt hD_pos); linarith
        · have : ((c u - 1 : ℕ) : ℤ) = (c u : ℤ) - 1 := by omega
          rw [this]; ring
      have hs0_no_ap : ((c ap : ℤ) * D = 0 → ((d₁ - 1 : ℕ) : ℤ) * β s₀ ≤ α s₀ + (c s₀ : ℤ) * D) ∧
          (D ≤ (c ap : ℤ) * D → (d₁ : ℤ) * β s₀ + (c ap : ℤ) * D - D ≤ α s₀ + (c s₀ : ℤ) * D) := by
        constructor
        · intro h0; by_contra hlt; push Not at hlt; exact hno_obs (Or.inl ⟨h0, hlt⟩)
        · intro h1; by_contra hlt; push Not at hlt; exact hno_obs (Or.inr (Or.inl ⟨h1, hlt⟩))
      have hs0_lb : ((d₁ - 1 : ℕ) : ℤ) * β s₀ ≤ α s₀ + (c s₀ : ℤ) * D := by
        rcases Nat.eq_zero_or_pos (c ap) with h0 | hp
        · exact hs0_no_ap.1 (by simp [h0])
        · have ⟨hD1, _⟩ := hcs_D ap hp
          have hge := hs0_no_ap.2 hD1
          have hle : ((d₁ - 1 : ℕ) : ℤ) * β s₀ ≤ (d₁ : ℤ) * β s₀ :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
          linarith
      rcases hcov j with rfl | rfl | rfl | rfl
      · -- j = s₀
        simp only [↓reduceIte]
        dsimp [x] at hxk
        fin_cases k
        · simp at hxk ⊢
          have hwi0 : w i 0 * σ i = α i := rfl
          rw [hwi0]
          rcases Nat.eq_zero_or_pos (c s₀) with hcs0 | hcs_pos
          · simp [hcs0]
            have hval_nn : ∀ u (d : ℕ), 0 ≤ (d : ℤ) * β u + (c u : ℤ) * D := fun u d =>
              add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos u)))
                (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm]; exact hval_nn ap d₁
            · simp [hs0_2.symm, hap_2.symm]; exact hval_nn 2 d₂
            · simp [hs0_3.symm, hap_3.symm]; exact hval_nn 3 d₃
          · have ⟨hDs0, hsub0⟩ := hcs_D s₀ hcs_pos
            have hw_i := hc_water i s₀ hcs_pos
            change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw_i
            rw [hsub0] at hw_i
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm]
              by_cases ha_lt : α ap < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha_lt, by linarith⟩))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))
            · simp [hs0_2.symm, hap_2.symm]
              by_cases ha_lt : α 2 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha_lt, by linarith⟩))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))))
            · simp [hs0_3.symm, hap_3.symm]
              by_cases ha_lt : α 3 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha_lt, by linarith⟩))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))))))
        · simp at hxk
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨hDs0, _⟩ := hcs_D s₀ hxk
          rcases hcov i with rfl | rfl | rfl | rfl
          · exact (hij rfl).elim
          · simp [hs0_ap.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))
          · simp [hs0_2.symm, hap_2.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))))
          · simp [hs0_3.symm, hap_3.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))))))
      · -- j = ap
        simp [hs0_ap.symm]
        dsimp [x] at hxk; simp [hs0_ap.symm] at hxk
        fin_cases k
        · simp at hxk
        · simp at hxk ⊢
          have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
            dsimp [β]
            have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp
            rcases Nat.eq_zero_or_pos (c ap) with h0 | hp
            · simp [h0]; linarith [hs0_lb, hd1_sub]
            · have ⟨hDap, _⟩ := hcs_D ap hp
              have hge := hs0_no_ap.2 hDap
              linarith [hd1_sub, hβs0_gt]
          · exact (hij rfl).elim
          · simp [hs0_2.symm, hap_2.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub]))))))))))
          · simp [hs0_3.symm, hap_3.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub])))))))))))
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨hDap, _⟩ := hcs_D ap hxk
          have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
            have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp; linarith [hs0_no_ap.2 hDap]
          · exact (hij rfl).elim
          · simp [hs0_2.symm, hap_2.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβ2_lt]))))))))))
          · simp [hs0_3.symm, hap_3.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβ3_lt])))))))))))
      · -- j = 2
        simp [hs0_2.symm, hap_2.symm]
        dsimp [x] at hxk; simp [hs0_2.symm, hap_2.symm] at hxk
        fin_cases k
        · simp at hxk
        · simp at hxk ⊢
          have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
            dsimp [β]
            have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp
            rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
            · simp [hc20]
              have hle : ((d₂ - 1 : ℕ) : ℤ) * β s₀ ≤ ((d₁ - 1 : ℕ) : ℤ) * β s₀ :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
              linarith [hs0_lb, hd2_sub]
            · have ⟨_, hsub2⟩ := hcs_D 2 hc2p
              have hw := hc_water s₀ 2 hc2p
              change P 2 + ((c 2 - 1 : ℕ) : ℤ) * D ≤ P s₀ + (c s₀ : ℤ) * D at hw
              rw [hsub2] at hw
              have : (d₂ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₂ : ℤ) * β s₀ - D := by
                dsimp [β]; linarith [hβs0_gt]
              linarith [hPs0_1]
          · simp [hs0_ap.symm]
            rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
            · simp [hc20]
              have hle : ((d₂ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
              have hnn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
              linarith [hd2_sub]
            · have ⟨_, hsub2⟩ := hcs_D 2 hc2p
              have hw := hc_water ap 2 hc2p
              change P 2 + ((c 2 - 1 : ℕ) : ℤ) * D ≤ P ap + (c ap : ℤ) * D at hw
              rw [hsub2] at hw
              have : (d₂ : ℤ) * β ap - w ap 1 * σ ap < (d₂ : ℤ) * β ap - D := by
                dsimp [β]; linarith [hβap_gt]
              linarith [hPap_1]
          · exact (hij rfl).elim
          · simp [hs0_3.symm, hap_3.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by linarith [hd2_sub]⟩)))))))))))
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨hDc2, hsub2⟩ := hcs_D 2 hxk
          have hw := hc_water i 2 hxk
          change P 2 + ((c 2 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
          rw [hsub2] at hw
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp; linarith [hPs0_1]
          · simp [hs0_ap.symm]; linarith [hPap_1]
          · exact (hij rfl).elim
          · simp [hs0_3.symm, hap_3.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hDc2, by linarith⟩)))))))))))))
      · -- j = 3
        simp [hs0_3.symm, hap_3.symm]
        dsimp [x] at hxk; simp [hs0_3.symm, hap_3.symm] at hxk
        fin_cases k
        · simp at hxk
        · simp at hxk ⊢
          have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
            dsimp [β]
            have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp
            rcases Nat.eq_zero_or_pos (c 3) with hc30 | hc3p
            · simp [hc30]
              have hle : ((d₃ - 1 : ℕ) : ℤ) * β s₀ ≤ ((d₁ - 1 : ℕ) : ℤ) * β s₀ :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
              linarith [hs0_lb, hd3_sub]
            · have ⟨_, hsub3⟩ := hcs_D 3 hc3p
              have hw := hc_water s₀ 3 hc3p
              change P 3 + ((c 3 - 1 : ℕ) : ℤ) * D ≤ P s₀ + (c s₀ : ℤ) * D at hw
              rw [hsub3] at hw
              have : (d₃ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₃ : ℤ) * β s₀ - D := by
                dsimp [β]; linarith [hβs0_gt]
              linarith [hPs0_3]
          · simp [hs0_ap.symm]
            rcases Nat.eq_zero_or_pos (c 3) with hc30 | hc3p
            · simp [hc30]
              have hle : ((d₃ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
              have hnn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
              linarith [hd3_sub]
            · have ⟨_, hsub3⟩ := hcs_D 3 hc3p
              have hw := hc_water ap 3 hc3p
              change P 3 + ((c 3 - 1 : ℕ) : ℤ) * D ≤ P ap + (c ap : ℤ) * D at hw
              rw [hsub3] at hw
              have : (d₃ : ℤ) * β ap - w ap 1 * σ ap < (d₃ : ℤ) * β ap - D := by
                dsimp [β]; linarith [hβap_gt]
              linarith [hPap_3]
          · simp [hs0_2.symm, hap_2.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by linarith [hd3_sub]⟩))))))))))))
          · exact (hij rfl).elim
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨hDc3, hsub3⟩ := hcs_D 3 hxk
          have hw := hc_water i 3 hxk
          change P 3 + ((c 3 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
          rw [hsub3] at hw
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp; linarith [hPs0_3]
          · simp [hs0_ap.symm]; linarith [hPap_3]
          · simp [hs0_2.symm, hap_2.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDc3, by linarith⟩)))))))))))))
          · exact (hij rfl).elim

/-- **`EFX₀`-Anchored Forced-`A` Priority Water-Filling Dichotomy**:
Selects `s₀ ∈ {0, 1}` maximizing `α s₀ + d₁ * β ap` (`ap = 1 - s₀`) and applies
`exists_forcedA_efx_priced_at`. -/
theorem exists_forcedA_efx_priced_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₁ d₁ d₂ d₃ : ℕ}
    (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd1_pos : 1 ≤ d₁)
    (hd_sum : d₁ + d₂ + d₃ = M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (s₀ ap : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      (s₀ = 0 ∨ s₀ = 1) ∧
      ap = (if s₀ = 0 then 1 else 0) ∧
      α ap + (d₁ : ℤ) * β s₀ ≤ α s₀ + (d₁ : ℤ) * β ap ∧
      P 3 = (d₃ : ℤ) * β 3 ∧
      P 2 = P 3 + ((d₂ : ℤ) - (d₃ : ℤ)) * β 2 ∧
      P s₀ = imin (P 2 + α s₀ - (d₂ : ℤ) * β s₀)
        (P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - ((d₁ - 1 : ℕ) : ℤ) * β s₀) ∧
      P ap = imin (P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap)
        (P 2 + α s₀ - (d₂ : ℤ) * β s₀ + (d₁ : ℤ) * β ap - α ap) ∧
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      (∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
        α j < α i → D ≤ (c j : ℤ) * D →
        P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) ∧
      (((c ap : ℤ) * D = 0 ∧ α s₀ + (c s₀ : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β s₀) ∨
       (D ≤ (c ap : ℤ) * D ∧ α s₀ + (c s₀ : ℤ) * D < (d₁ : ℤ) * β s₀ + (c ap : ℤ) * D - D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ (d₁ : ℤ) * β ap + (c ap : ℤ) * D < α ap + (c s₀ : ℤ) * D - D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ α ap < D ∧ (d₁ : ℤ) * β ap + (c ap : ℤ) * D < (c s₀ : ℤ) * D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < α 2 + (c s₀ : ℤ) * D - D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ α 2 < D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < (c s₀ : ℤ) * D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < α 3 + (c s₀ : ℤ) * D - D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ α 3 < D ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < (c s₀ : ℤ) * D) ∨
       ((d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 2 + (c ap : ℤ) * D) ∨
       ((d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 3 + (c ap : ℤ) * D) ∨
       (1 ≤ d₂ ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 3 + (c 2 : ℤ) * D) ∨
       (1 ≤ d₃ ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < ((d₃ - 1 : ℕ) : ℤ) * β 2 + (c 3 : ℤ) * D) ∨
       (D ≤ (c 3 : ℤ) * D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < (d₃ : ℤ) * β 2 + (c 3 : ℤ) * D - D) ∨
       (D ≤ (c 2 : ℤ) * D ∧ (d₃ : ℤ) * β 3 + (c 3 : ℤ) * D < (d₂ : ℤ) * β 3 + (c 2 : ℤ) * D - D))) := by
  intro σ D α β
  by_cases hw : α 1 + (d₁ : ℤ) * β 0 ≤ α 0 + (d₁ : ℤ) * β 1
  · rcases exists_forcedA_efx_priced_at hpos h0A h1A h2B h3B 0 (Or.inl rfl)
        hd32 hd21 hd1_pos hd_sum M₂ with hwin | ⟨ap, P, c, hap, hP3, hP2, hPs0, hPap, hwf, hat, hobs⟩
    · exact Or.inl hwin
    · right
      have hap1 : ap = 1 := by rw [hap]; rfl
      refine ⟨0, ap, P, c, Or.inl rfl, hap, ?_, hP3, hP2, hPs0, hPap, hwf, hat, hobs⟩
      rw [hap1]; exact hw
  · rcases exists_forcedA_efx_priced_at hpos h0A h1A h2B h3B 1 (Or.inr rfl)
        hd32 hd21 hd1_pos hd_sum M₂ with hwin | ⟨ap, P, c, hap, hP3, hP2, hPs0, hPap, hwf, hat, hobs⟩
    · exact Or.inl hwin
    · right
      have hap0 : ap = 0 := by rw [hap]; decide
      refine ⟨1, ap, P, c, Or.inr rfl, hap, ?_, hP3, hP2, hPs0, hPap, hwf, hat, hobs⟩
      rw [hap0]; linarith

/-- **Unified 2-Branch Forced-`B` Priority Water-Filling Dichotomy**:
For `d₃ ≤ d₂ ≤ d₁`, `1 ≤ d₂`, `d₁ + d₂ + d₃ = M₁` (`β 1 ≤ β 0`), selects `s₀ ∈ {2, 3}` maximizing
`α s₀ + d₃ * β bp` (`bp = 5 - s₀`), assigns `(0, d₁, 0)` to `0`, `(0, d₂, 0)` to `1`,
`(1, 0, 0)` to `s₀`, `(0, d₃, 0)` to `bp`, and sets closed-form prices:
`P bp = d₃ * β bp`, `P s₀ = P bp + α s₀ - d₃ * β s₀`,
`P 1 = imin (imin (P bp + (d₂ - d₃) * β 1) (P s₀ + d₂ * β 1 - α 1))
  (P s₀ + d₁ * β 0 - α 0 - (d₁ - d₂) * β 1)`,
`P 0 = P 1 + (d₁ - d₂) * β 1`.
Either this allocation is `IsTypeCountEFX0` or `WFZ` holds together with one of the pruned
`D`-scaled linear `EFX₀` obstructions. -/
theorem exists_forcedB_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    {M₁ d₁ d₂ d₃ : ℕ}
    (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd2_pos : 1 ≤ d₂)
    (hd_sum : d₁ + d₂ + d₃ = M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (s₀ bp : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      (s₀ = 2 ∨ s₀ = 3) ∧
      bp = (if s₀ = 2 then 3 else 2) ∧
      α bp + (d₃ : ℤ) * β s₀ ≤ α s₀ + (d₃ : ℤ) * β bp ∧
      P bp = (d₃ : ℤ) * β bp ∧
      P s₀ = P bp + α s₀ - (d₃ : ℤ) * β s₀ ∧
      P 1 = imin (imin (P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1) (P s₀ + (d₂ : ℤ) * β 1 - α 1))
        (P s₀ + (d₁ : ℤ) * β 0 - α 0 - ((d₁ : ℤ) - (d₂ : ℤ)) * β 1) ∧
      P 0 = P 1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ∧
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      (∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
        α j < α i → D ≤ (c j : ℤ) * D →
        P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) ∧
      (((c 0 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 1) ∨
       ((d₃ : ℤ) * β bp + (c bp : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β bp + (c 0 : ℤ) * D) ∨
       ((d₃ : ℤ) * β bp + (c bp : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β bp + (c 1 : ℤ) * D) ∨
       (α s₀ + (c s₀ : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β s₀ + (c 0 : ℤ) * D) ∨
       (α s₀ + (c s₀ : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β s₀ + (c 1 : ℤ) * D) ∨
       (1 ≤ d₃ ∧ α s₀ + (c s₀ : ℤ) * D < ((d₃ - 1 : ℕ) : ℤ) * β s₀ + (c bp : ℤ) * D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ α 0 < D ∧ (d₁ : ℤ) * β 0 + (c 0 : ℤ) * D < (c s₀ : ℤ) * D) ∨
       (D ≤ (c s₀ : ℤ) * D ∧ α 1 < D ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < (c s₀ : ℤ) * D) ∨
       (1 ≤ d₃ ∧ D ≤ (c s₀ : ℤ) * D ∧ α bp < D ∧ (d₃ : ℤ) * β bp + (c bp : ℤ) * D < (c s₀ : ℤ) * D))) := by
  intro σ D α β
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hα_pos : ∀ i : Fin 4, 0 < α i := fun i => mul_pos (hpos i 0) (hσ_pos i)
  have hβ_pos : ∀ i : Fin 4, 0 < β i := fun i => mul_pos (hpos i 1) (hσ_pos i)
  have hβ0_gt : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1_gt : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2_lt : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3_lt : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  let s₀ : Fin 4 := if α 3 + (d₃ : ℤ) * β 2 ≤ α 2 + (d₃ : ℤ) * β 3 then 2 else 3
  let bp : Fin 4 := if s₀ = 2 then 3 else 2
  have hs0_bp_pair : (s₀ = 2 ∧ bp = 3) ∨ (s₀ = 3 ∧ bp = 2) := by
    by_cases h : α 3 + (d₃ : ℤ) * β 2 ≤ α 2 + (d₃ : ℤ) * β 3
    · have hs : s₀ = 2 := by dsimp [s₀]; simp [h]
      left; exact ⟨hs, by dsimp [bp]; rw [hs]; rfl⟩
    · have hs : s₀ = 3 := by dsimp [s₀]; simp [h]
      right; exact ⟨hs, by dsimp [bp]; rw [hs]; decide⟩
  have hs0_B : s₀ = 2 ∨ s₀ = 3 := by
    rcases hs0_bp_pair with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hbp_eq : bp = (if s₀ = 2 then 3 else 2) := rfl
  have hw_s0_bp : α bp + (d₃ : ℤ) * β s₀ ≤ α s₀ + (d₃ : ℤ) * β bp := by
    rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩
    · have h : α 3 + (d₃ : ℤ) * β 2 ≤ α 2 + (d₃ : ℤ) * β 3 := by
        by_contra hgt; have : s₀ = 3 := by dsimp [s₀]; simp [hgt]
        rw [hs] at this; exact absurd this (by decide)
      rw [hs, hb]; exact h
    · have h : ¬(α 3 + (d₃ : ℤ) * β 2 ≤ α 2 + (d₃ : ℤ) * β 3) := by
        intro hle; have : s₀ = 2 := by dsimp [s₀]; simp [hle]
        rw [hs] at this; exact absurd this (by decide)
      rw [hs, hb]; linarith
  have hβs0_lt : β s₀ < D := by rcases hs0_B with h | h <;> rw [h] <;> assumption
  have hβbp_lt : β bp < D := by
    rcases hs0_bp_pair with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> assumption
  let pbp : ℤ := (d₃ : ℤ) * β bp
  let ps0 : ℤ := pbp + α s₀ - (d₃ : ℤ) * β s₀
  let p1 : ℤ := imin (imin (pbp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1) (ps0 + (d₂ : ℤ) * β 1 - α 1))
    (ps0 + (d₁ : ℤ) * β 0 - α 0 - ((d₁ : ℤ) - (d₂ : ℤ)) * β 1)
  let p0 : ℤ := p1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β 1
  let P : Fin 4 → ℤ := fun i =>
    if i = 0 then p0 else if i = 1 then p1 else if i = s₀ then ps0 else pbp
  have hdisj : (0 : Fin 4) ≠ s₀ ∧ (0 : Fin 4) ≠ bp ∧ (1 : Fin 4) ≠ s₀ ∧ (1 : Fin 4) ≠ bp ∧ s₀ ≠ bp := by
    rcases hs0_B with h | h <;> (dsimp [bp]; rw [h]; decide)
  rcases hdisj with ⟨h0_s0, h0_bp, h1_s0, h1_bp, hs0_bp⟩
  have hP0 : P 0 = p0 := rfl
  have hP1 : P 1 = p1 := rfl
  have hPs0 : P s₀ = ps0 := by dsimp [P]; simp [h0_s0.symm, h1_s0.symm]
  have hPbp : P bp = pbp := by dsimp [P]; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
  rcases exists_prio_waterfill_of_prices (w := w) 0 1 2
      (fun i => hpos i 0) (fun i => hpos i 2) P M₂ with
    ⟨c, hc_sum, hc_water, hc_prio, hc_alpha⟩
  have hwf : WFZ D (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) :=
    wfz_of_prio_waterfill h0A h1A h2B h3B hD_pos hc_sum hc_water hc_prio
  have halpha_tie : ∀ i j : Fin 4,
      ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
      α j < α i → D ≤ (c j : ℤ) * D →
      P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D := by
    intro i j hcoal hα_lt hcjD
    have hcj1 : 1 ≤ c j := by
      by_contra h0; have hcz : c j = 0 := by omega
      rw [hcz] at hcjD; simp at hcjD; omega
    have hsame : (w i 1 < w i 2 ∧ w j 1 < w j 2) ∨ (w i 2 ≤ w i 1 ∧ w j 2 ≤ w j 1) := by
      rcases hcoal with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · right
        constructor
        · rcases hi with rfl | rfl <;> exact le_of_lt ‹_›
        · rcases hj with rfl | rfl <;> exact le_of_lt ‹_›
      · left
        constructor
        · rcases hi with rfl | rfl <;> assumption
        · rcases hj with rfl | rfl <;> assumption
    have hst := hc_alpha i j hsame hα_lt hcj1
    have hsub : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
      have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
      rw [this]; ring
    change P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D at hst
    rw [hsub] at hst; linarith
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    (if j = 0 then (if k = 1 then d₁ else 0)
     else if j = 1 then (if k = 1 then d₂ else 0)
     else if j = s₀ then (if k = 0 then 1 else 0)
     else (if k = 1 then d₃ else 0)) + (if k = 2 then c j else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    have hc4 : c 0 + c 1 + c 2 + c 3 = M₂ := by rw [← hc_sum, Fin.sum_univ_four]
    rw [Fin.sum_univ_four]
    rcases hs0_bp_pair with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
      (dsimp [x]; rw [hs]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    refine ⟨s₀, bp, P, c, hs0_B, hbp_eq, hw_s0_bp, hPbp, ?_, ?_, ?_, hwf, halpha_tie, ?_⟩
    · rw [hPs0, hPbp]
    · rw [hP1, hPbp, hPs0]
    · rw [hP0, hP1]
    · by_contra hno_obs
      apply hefx
      intro i j k hxk
      have hcov : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = s₀ ∨ u = bp := by
        intro u
        rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩ <;> (rw [hs, hb]; fin_cases u <;> simp)
      have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
          (if v = 0 then (d₁ : ℤ) * β u
           else if v = 1 then (d₂ : ℤ) * β u
           else if v = s₀ then α u
           else (d₃ : ℤ) * β u) + (c v : ℤ) * D := by
        intro u v
        have hexp : typeVal (w u) (x v) * σ u =
            (x v 0 : ℤ) * α u + (x v 1 : ℤ) * β u + (x v 2 : ℤ) * D := by
          unfold typeVal; rw [Fin.sum_univ_three]; dsimp [α, β]
          calc ((x v 0 : ℤ) * w u 0 + (x v 1 : ℤ) * w u 1 + (x v 2 : ℤ) * w u 2) * σ u
              = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) +
                (x v 2 : ℤ) * (w u 2 * σ u) := by ring
            _ = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) + (x v 2 : ℤ) * D := by
                rw [hσD u]
        rw [hexp]
        rcases hcov v with rfl | rfl | rfl | rfl
        · dsimp [x]; simp
        · dsimp [x]; simp
        · dsimp [x]; simp [h0_s0.symm, h1_s0.symm]
        · dsimp [x]; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
      suffices hsc : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
        le_of_mul_le_mul_right hsc (hσ_pos i)
      rw [sub_mul, hx_sc i j, hx_sc i i]
      by_cases hij : i = j
      · subst hij
        have := mul_pos (hpos i k) (hσ_pos i)
        linarith
      have hP1_bp : P 1 ≤ P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1 := by
        rw [hP1, hPbp]; exact le_trans (eq_min_le1_z rfl) (eq_min_le1_z rfl)
      have hP1_s0 : P 1 ≤ P s₀ + (d₂ : ℤ) * β 1 - α 1 := by
        rw [hP1, hPs0]; exact le_trans (eq_min_le1_z rfl) (eq_min_le2_z rfl)
      have hP0_s0 : P 0 ≤ P s₀ + (d₁ : ℤ) * β 0 - α 0 := by
        have h3 : p1 ≤ ps0 + (d₁ : ℤ) * β 0 - α 0 - ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 :=
          eq_min_le2_z rfl
        rw [hP0, hPs0]; dsimp [p0]; linarith
      have hP0_bp : P 0 ≤ P bp + ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 := by
        have h12 : ((d₁ : ℤ) - (d₃ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 :=
          mul_le_mul_of_nonneg_left hβ10 (by omega)
        rw [hP0, hP1] at *; dsimp [p0]; linarith [hP1_bp]
      have hPbp_s0 : P bp ≤ P s₀ + (d₃ : ℤ) * β bp - α bp := by
        rw [hPs0, hPbp]; dsimp [ps0]; linarith [hw_s0_bp]
      have hcs_D : ∀ u : Fin 4, 1 ≤ c u → D ≤ (c u : ℤ) * D ∧ ((c u - 1 : ℕ) : ℤ) * D = (c u : ℤ) * D - D := by
        intro u hu
        constructor
        · have h1 := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c u : ℤ)) (le_of_lt hD_pos); linarith
        · have : ((c u - 1 : ℕ) : ℤ) = (c u : ℤ) - 1 := by omega
          rw [this]; ring
      have hd1_pos : 1 ≤ d₁ := by omega
      rcases hcov j with rfl | rfl | rfl | rfl
      · -- j = 0
        dsimp [x] at hxk; simp at hxk ⊢
        fin_cases k
        · simp at hxk
        · simp at hxk ⊢
          have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
            dsimp [β]
            have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · exact (hij rfl).elim
          · simp
            rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
            · simp [hc00]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inl ⟨by simp [hc00], by linarith [hd1_sub]⟩)
            · have ⟨_, hsub0⟩ := hcs_D 0 hc0p
              have hw := hc_water 1 0 hc0p
              change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
              rw [hsub0, hP0, hP1] at hw; dsimp [p0] at hw
              have : (d₁ : ℤ) * β 1 - w 1 1 * σ 1 < (d₁ : ℤ) * β 1 - D := by
                dsimp [β]; linarith [hβ1_gt]
              linarith
          · simp [h0_s0.symm, h1_s0.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub])))))
          · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub])))
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨_, hsub0⟩ := hcs_D 0 hxk
          have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
            have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · exact (hij rfl).elim
          · simp
            have hw := hc_water 1 0 hxk
            change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
            rw [hsub0, hP0, hP1] at hw; dsimp [p0] at hw; linarith
          · simp [h0_s0.symm, h1_s0.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβs0_lt])))))
          · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub, hβbp_lt])))
      · -- j = 1
        dsimp [x] at hxk; simp at hxk ⊢
        fin_cases k
        · simp at hxk
        · simp at hxk ⊢
          have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
            dsimp [β]
            have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp
            rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1p
            · simp [hc10]
              have hle : ((d₂ - 1 : ℕ) : ℤ) * β 0 ≤ (d₁ : ℤ) * β 0 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 0))
              have hnn : 0 ≤ (c 0 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
              linarith [hd2_sub]
            · have ⟨_, hsub1⟩ := hcs_D 1 hc1p
              have hw := hc_water 0 1 hc1p
              change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
              rw [hsub1, hP0, hP1] at hw; dsimp [p0] at hw
              have h10 : ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 :=
                mul_le_mul_of_nonneg_left hβ10 (by omega)
              have : (d₂ : ℤ) * β 0 - w 0 1 * σ 0 < (d₂ : ℤ) * β 0 - D := by
                dsimp [β]; linarith [hβ0_gt]
              linarith
          · exact (hij rfl).elim
          · simp [h0_s0.symm, h1_s0.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub]))))))
          · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub]))))
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨_, hsub1⟩ := hcs_D 1 hxk
          have hd2_sub : ((d₂ - 1 : ℕ) : ℤ) * β i = (d₂ : ℤ) * β i - β i := by
            have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp
            have hw := hc_water 0 1 hxk
            change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
            rw [hsub1, hP0, hP1] at hw; dsimp [p0] at hw
            have h10 : ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 :=
              mul_le_mul_of_nonneg_left hβ10 (by omega)
            linarith
          · exact (hij rfl).elim
          · simp [h0_s0.symm, h1_s0.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβs0_lt]))))))
          · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβbp_lt]))))
      · -- j = s₀
        have hns0 : s₀ ≠ 0 := h0_s0.symm
        have hns1 : s₀ ≠ 1 := h1_s0.symm
        simp only [hns0, hns1, ↓reduceIte]
        dsimp [x] at hxk; simp [h0_s0.symm, h1_s0.symm] at hxk
        fin_cases k
        · simp at hxk ⊢
          have hwi0 : w i 0 * σ i = α i := rfl
          rw [hwi0]
          rcases Nat.eq_zero_or_pos (c s₀) with hcs0 | hcs_pos
          · simp [hcs0]
            have hval_nn : ∀ u (d : ℕ), 0 ≤ (d : ℤ) * β u + (c u : ℤ) * D := fun u d =>
              add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos u)))
                (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp; exact hval_nn 0 d₁
            · simp; exact hval_nn 1 d₂
            · exact (hij rfl).elim
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]; exact hval_nn bp d₃
          · have ⟨hDs0, hsub0⟩ := hcs_D s₀ hcs_pos
            have hw := hc_water i s₀ hcs_pos
            change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
            rw [hsub0] at hw
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp
              by_cases ha0 : α 0 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha0, by linarith⟩)))))))
              · linarith [hP0_s0]
            · simp
              by_cases ha1 : α 1 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha1, by linarith⟩))))))))
              · linarith [hP1_s0]
            · exact (hij rfl).elim
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
              rcases Nat.eq_zero_or_pos d₃ with hd30 | hd3p
              · have hpbp0 : P bp = 0 := by rw [hPbp]; dsimp [pbp]; simp [hd30]
                have hps0_eq : P s₀ = α s₀ := by rw [hPs0]; dsimp [ps0, pbp]; simp [hd30]
                rw [hps0_eq, hpbp0] at hw
                have hltD : ((c s₀ : ℤ) - 1) * D < (c bp : ℤ) * D := by
                  have := hα_pos s₀; linarith
                have hlt_c : (c s₀ : ℤ) - 1 < (c bp : ℤ) :=
                  lt_of_mul_lt_mul_right hltD (le_of_lt hD_pos)
                have hle_c : (c s₀ : ℤ) ≤ (c bp : ℤ) := by omega
                have hm := mul_le_mul_of_nonneg_right hle_c (le_of_lt hD_pos)
                simp [hd30]; linarith
              · by_cases habp : α bp < D
                · by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd3p, hDs0, habp, by linarith⟩))))))))
                · linarith [hPbp_s0]
        · simp at hxk
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨_, hsub0⟩ := hcs_D s₀ hxk
          have hw := hc_water i s₀ hxk
          change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
          rw [hsub0] at hw
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp; linarith [hP0_s0]
          · simp; linarith [hP1_s0]
          · exact (hij rfl).elim
          · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]; linarith [hPbp_s0]
      · -- j = bp
        simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
        dsimp [x] at hxk; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm] at hxk
        fin_cases k
        · simp at hxk
        · simp at hxk ⊢
          have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
            dsimp [β]
            have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
            rw [this]; ring
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp
            rcases Nat.eq_zero_or_pos (c bp) with hcbp0 | hcbpp
            · simp [hcbp0]
              have hle : ((d₃ - 1 : ℕ) : ℤ) * β 0 ≤ (d₁ : ℤ) * β 0 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 0))
              have hnn : 0 ≤ (c 0 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
              linarith [hd3_sub]
            · have ⟨_, hsub_bp⟩ := hcs_D bp hcbpp
              have hw := hc_water 0 bp hcbpp
              change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
              rw [hsub_bp] at hw
              have : (d₃ : ℤ) * β 0 - w 0 1 * σ 0 < (d₃ : ℤ) * β 0 - D := by
                dsimp [β]; linarith [hβ0_gt]
              linarith [hP0_bp]
          · simp
            rcases Nat.eq_zero_or_pos (c bp) with hcbp0 | hcbpp
            · simp [hcbp0]
              have hle : ((d₃ - 1 : ℕ) : ℤ) * β 1 ≤ (d₂ : ℤ) * β 1 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 1))
              have hnn : 0 ≤ (c 1 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
              linarith [hd3_sub]
            · have ⟨_, hsub_bp⟩ := hcs_D bp hcbpp
              have hw := hc_water 1 bp hcbpp
              change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
              rw [hsub_bp] at hw
              have : (d₃ : ℤ) * β 1 - w 1 1 * σ 1 < (d₃ : ℤ) * β 1 - D := by
                dsimp [β]; linarith [hβ1_gt]
              linarith [hP1_bp]
          · simp [h0_s0.symm, h1_s0.symm]
            by_contra hlt; push Not at hlt
            exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by linarith [hd3_sub]⟩))))))
          · exact (hij rfl).elim
        · simp at hxk ⊢
          rw [hσD i]
          have ⟨_, hsub_bp⟩ := hcs_D bp hxk
          have hw := hc_water i bp hxk
          change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
          rw [hsub_bp] at hw
          rcases hcov i with rfl | rfl | rfl | rfl
          · simp; linarith [hP0_bp]
          · simp; linarith [hP1_bp]
          · simp [h0_s0.symm, h1_s0.symm]
            rcases Nat.eq_zero_or_pos d₃ with hd30 | hd3p
            · simp [hd30] at hPbp hPs0 hw ⊢
              dsimp [ps0, pbp] at hPs0; rw [hd30] at hPs0; simp at hPs0
              dsimp [pbp] at hPbp; rw [hd30] at hPbp; simp at hPbp
              linarith
            · have hd3_sub : ((d₃ - 1 : ℕ) : ℤ) * β s₀ = (d₃ : ℤ) * β s₀ - β s₀ := by
                have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
                rw [this]; ring
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd3p, by linarith [hd3_sub, hβs0_lt]⟩))))))
          · exact (hij rfl).elim

/-- **Master `m₀ = 1` (`1 < |N₀|`) Reduction to `β`-Sorted `|A| = 2` (`5 ≤ M₁ ≤ M₂`)**:
Combines `one_zero_reduces_to_cardA_eq_two` (`OneZeroWalk`),
`exists_one_zero_cardA2_of_M1_eq_three` (`OneZeroWalk`), and
`exists_one_zero_cardA2_of_M1_eq_four` (`OneZeroM1Eq4`) so that all `m 0 = 1` four-agent
strict-order profiles (`max_worst ≤ 2`, `1 < |N₀|`) reduce strictly to `β`-sorted `|A| = 2`
(`A = {0, 1}`, `B = {2, 3}`) with `5 ≤ M₁ ≤ M₂`, unfreezability `hunf`, and peeled low-surplus
`hlow`. -/
theorem one_zero_reduces_to_cardA2_M1_ge_five
    (hcardA2_ge5 : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      w 0 2 < w 0 1 → w 1 2 < w 1 1 → w 2 1 < w 2 2 → w 3 1 < w 3 2 →
      5 ≤ M₁ → M₁ ≤ M₂ →
      w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
        w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) →
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
        w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) →
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
        w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) →
      (∀ s : Fin 4, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - 2 : ℕ) : ℤ) * w zStar 1 + ((M₂ - 2 : ℕ) : ℤ) * w zStar 2 +
          max (w zStar 1) (w zStar 2) < 3 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y)
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  refine one_zero_reduces_to_cardA_eq_two (fun wS M₁ M₂ hposS hstrictS hmwS hN₀S h0 h1 h2 h3
    hM₁ hM₁₂ hβ32 hβ21 hβ10 hunfS hlowS => ?_) hpos hstrict hmw hm0 hm0_lt
  by_cases hM3 : M₁ = 3
  · subst hM3
    exact exists_one_zero_cardA2_of_M1_eq_three hposS h0 h1 h2 h3 hβ10 hβ32 hN₀S hM₁₂
  · by_cases hM4 : M₁ = 4
    · subst hM4
      exact exists_one_zero_cardA2_of_M1_eq_four hposS h0 h1 h2 h3 hβ10 hβ32 hN₀S hM₁₂
    · exact hcardA2_ge5 wS M₁ M₂ hposS hstrictS hmwS hN₀S h0 h1 h2 h3
        (by omega) hM₁₂ hβ32 hβ21 hβ10 hunfS hlowS

/-- **`d₂ = d₃` Parity-Shift Lemma for `EFX₀`-Anchored Forced-`A`**:
When `1 ≤ d₃`, `d₂ = d₃`, `d₂ ≤ d₁`, `d₁ + d₂ + d₃ = M₁`, and `(c 2 : ℤ) * D` differs from
`(c 3 : ℤ) * D` by `D`, shifting one item of type 2 from `max (c 2) (c 3)` to `ap` (`c' ap = c ap + 1`,
`c' 2 = c' 3 = min (c 2) (c 3)`) either yields a complete `IsTypeCountEFX0` allocation or forces one
of the nine `D`-scaled linear parity-shift obstructions. -/
theorem exists_forcedA_efx_priced_parity_shift
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₁ M₂ d₁ d₂ d₃ : ℕ}
    (_hd3_pos : 1 ≤ d₃) (hd23 : d₂ = d₃) (hd21 : d₂ ≤ d₁)
    (hd_sum : d₁ + d₂ + d₃ = M₁)
    {s₀_in ap_in : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_in : s₀_in = 0 ∨ s₀_in = 1) (hap_in : ap_in = if s₀_in = 0 then 1 else 0)
    (_hP3 : P 3 = (d₃ : ℤ) * (w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2)))
    (hPs0_ub_in : P s₀_in ≤ P 3 +
      w s₀_in 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2) -
      (d₃ : ℤ) * (w s₀_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2)))
    (hPap_ub_in : P ap_in ≤ P 3 + ((d₁ : ℤ) - (d₃ : ℤ)) *
      (w ap_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap_in, w l 2)))
    (hwf : WFZ (∏ l : Fin 4, w l 2) (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 1 : ℤ) * (∏ l : Fin 4, w l 2))
      ((c 2 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 3 : ℤ) * (∏ l : Fin 4, w l 2))
      ((M₂ : ℤ) * (∏ l : Fin 4, w l 2)))
    (hodd : (c 2 : ℤ) * (∏ l : Fin 4, w l 2) =
        (c 3 : ℤ) * (∏ l : Fin 4, w l 2) + (∏ l : Fin 4, w l 2) ∨
      (c 3 : ℤ) * (∏ l : Fin 4, w l 2) =
        (c 2 : ℤ) * (∏ l : Fin 4, w l 2) + (∏ l : Fin 4, w l 2)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    let cm : ℤ := imin ((c 2 : ℤ) * D) ((c 3 : ℤ) * D)
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    ((α s₀_in + (c s₀_in : ℤ) * D < (d₁ : ℤ) * β s₀_in + (c ap_in : ℤ) * D) ∨
     ((d₃ : ℤ) * β 2 + cm < ((d₁ - 1 : ℕ) : ℤ) * β 2 + (c ap_in : ℤ) * D + D) ∨
     ((d₃ : ℤ) * β 3 + cm < ((d₁ - 1 : ℕ) : ℤ) * β 3 + (c ap_in : ℤ) * D + D) ∨
     (D ≤ (c s₀_in : ℤ) * D ∧ (d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D + D < α ap_in + (c s₀_in : ℤ) * D - D) ∨
     (D ≤ (c s₀_in : ℤ) * D ∧ α ap_in < D ∧ (d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D + D < (c s₀_in : ℤ) * D) ∨
     (D ≤ (c s₀_in : ℤ) * D ∧ (d₃ : ℤ) * β 2 + cm < α 2 + (c s₀_in : ℤ) * D - D) ∨
     (D ≤ (c s₀_in : ℤ) * D ∧ α 2 < D ∧ (d₃ : ℤ) * β 2 + cm < (c s₀_in : ℤ) * D) ∨
     (D ≤ (c s₀_in : ℤ) * D ∧ (d₃ : ℤ) * β 3 + cm < α 3 + (c s₀_in : ℤ) * D - D) ∨
     (D ≤ (c s₀_in : ℤ) * D ∧ α 3 < D ∧ (d₃ : ℤ) * β 3 + cm < (c s₀_in : ℤ) * D)) := by
  intro σ D α β cm
  let s₀ : Fin 4 := if s₀_in = 0 then 0 else 1
  let ap : Fin 4 := if s₀ = 0 then 1 else 0
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hap_eq : ap = ap_in := by dsimp [ap]; rw [hs0_eq, hap_in]
  have hs0_A : s₀ = 0 ∨ s₀ = 1 := by rw [hs0_eq]; exact hs0_in
  have hap : ap = if s₀ = 0 then 1 else 0 := rfl
  have hPs0_ub : P s₀ ≤ P 3 + α s₀ - (d₃ : ℤ) * β s₀ := by rw [hs0_eq]; exact hPs0_ub_in
  have hPap_ub : P ap ≤ P 3 + ((d₁ : ℤ) - (d₃ : ℤ)) * β ap := by rw [hap_eq]; exact hPap_ub_in
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hβ_pos : ∀ i : Fin 4, 0 < β i := fun i => mul_pos (hpos i 1) (hσ_pos i)
  have hβ0_gt : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1_gt : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2_lt : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3_lt : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  have hs0_ap_pair : (s₀ = 0 ∧ ap = 1) ∨ (s₀ = 1 ∧ ap = 0) := by
    rcases hs0_A with hs | hs
    · left; exact ⟨hs, by rw [hap, hs]; rfl⟩
    · right; exact ⟨hs, by rw [hap, hs]; decide⟩
  have hβs0_gt : D < β s₀ := by rcases hs0_A with h | h <;> rw [h] <;> assumption
  have hβap_gt : D < β ap := by
    rcases hs0_ap_pair with ⟨_, ha⟩ | ⟨_, ha⟩ <;> rw [ha] <;> assumption
  have hdisj : s₀ ≠ ap ∧ s₀ ≠ 2 ∧ s₀ ≠ 3 ∧ ap ≠ 2 ∧ ap ≠ 3 := by
    rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; decide)
  rcases hdisj with ⟨hs0_ap, hs0_2, hs0_3, hap_2, hap_3⟩
  let m : ℕ := min (c 2) (c 3)
  have hcm_eq : (m : ℤ) * D = cm := by
    dsimp [m, cm, imin]
    rcases le_total (c 2) (c 3) with hle | hle
    · have hleD : (c 2 : ℤ) * D ≤ (c 3 : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hD_pos)
      rw [min_eq_left hle]; simp [hleD]
    · have hleD : (c 3 : ℤ) * D ≤ (c 2 : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hD_pos)
      by_cases heq : (c 2 : ℤ) * D ≤ (c 3 : ℤ) * D
      · have h23_eq : (c 2 : ℤ) * D = (c 3 : ℤ) * D := le_antisymm heq hleD
        have hc_eq : c 2 = c 3 := by
          have : (c 2 : ℤ) = (c 3 : ℤ) := mul_right_cancel₀ (ne_of_gt hD_pos) h23_eq
          omega
        rw [hc_eq, min_self]; simp
      · rw [min_eq_right hle]; simp [heq]
  have hc_par_nat : c 2 = c 3 + 1 ∨ c 3 = c 2 + 1 := by
    rcases hodd with h | h
    · left
      have hmul : (c 2 : ℤ) * D = ((c 3 : ℤ) + 1) * D := by change _ = _ + D at h; linarith
      have : (c 2 : ℤ) = (c 3 : ℤ) + 1 := mul_right_cancel₀ (ne_of_gt hD_pos) hmul
      omega
    · right
      have hmul : (c 3 : ℤ) * D = ((c 2 : ℤ) + 1) * D := by change _ = _ + D at h; linarith
      have : (c 3 : ℤ) = (c 2 : ℤ) + 1 := mul_right_cancel₀ (ne_of_gt hD_pos) hmul
      omega
  have hc_sum4 : c 0 + c 1 + c 2 + c 3 = M₂ := by
    have hsumD : (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D = (M₂ : ℤ) * D :=
      hwf.2.2.2.2.1
    have hmul : ((c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ)) * D = (M₂ : ℤ) * D := by linarith
    have : (c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ) = (M₂ : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hD_pos) hmul
    omega
  let c' : Fin 4 → ℕ := fun j =>
    if j = s₀ then c s₀ else if j = ap then c ap + 1 else m
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    (if j = s₀ then (if k = 0 then 1 else 0)
     else if j = ap then (if k = 1 then d₁ else 0)
     else (if k = 1 then d₃ else 0)) + (if k = 2 then c' j else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    have hm2 : c 2 + c 3 = 2 * m + 1 := by dsimp [m]; omega
    rw [Fin.sum_univ_four]
    rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;>
      (dsimp [x, c']; rw [hs, ha]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    rw [← hs0_eq, ← hap_eq]
    have hna0 : ap ≠ s₀ := hs0_ap.symm
    by_contra hno_obs
    apply hefx
    intro i j k hxk
    have hcov : ∀ u : Fin 4, u = s₀ ∨ u = ap ∨ u = 2 ∨ u = 3 := by
      intro u
      rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; fin_cases u <;> simp)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        (if v = s₀ then α u
         else if v = ap then (d₁ : ℤ) * β u
         else (d₃ : ℤ) * β u) + (c' v : ℤ) * D := by
      intro u v
      have hexp : typeVal (w u) (x v) * σ u =
          (x v 0 : ℤ) * α u + (x v 1 : ℤ) * β u + (x v 2 : ℤ) * D := by
        unfold typeVal; rw [Fin.sum_univ_three]; dsimp [α, β]
        calc ((x v 0 : ℤ) * w u 0 + (x v 1 : ℤ) * w u 1 + (x v 2 : ℤ) * w u 2) * σ u
            = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) +
              (x v 2 : ℤ) * (w u 2 * σ u) := by ring
          _ = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) + (x v 2 : ℤ) * D := by
              rw [hσD u]
      rw [hexp]
      rcases hcov v with rfl | rfl | rfl | rfl
      · dsimp [x]; simp
      · dsimp [x]; simp [hs0_ap.symm]
      · dsimp [x]; simp [hs0_2.symm, hap_2.symm]
      · dsimp [x]; simp [hs0_3.symm, hap_3.symm]
    suffices hsc : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hsc (hσ_pos i)
    rw [sub_mul, hx_sc i j, hx_sc i i]
    by_cases hij : i = j
    · subst hij
      have := mul_pos (hpos i k) (hσ_pos i)
      linarith
    have hd1_pos : 1 ≤ d₁ := by omega
    have hs0_ge_ap : (d₁ : ℤ) * β s₀ + (c ap : ℤ) * D ≤ α s₀ + (c s₀ : ℤ) * D := by
      by_contra hlt; push Not at hlt; exact hno_obs (Or.inl hlt)
    have hwf3 : D ≤ (c 3 : ℤ) * D →
        P 3 + (c 3 : ℤ) * D - D ≤ P s₀ + (c s₀ : ℤ) * D ∧
        P 3 + (c 3 : ℤ) * D - D ≤ P ap + (c ap : ℤ) * D := by
      intro hD3
      have h3 := hwf.2.2.2.2.2.2.2.2.2.2.2.2 hD3
      rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; exact ⟨by linarith [h3.1, h3.2.1], by linarith [h3.1, h3.2.1]⟩)
    rcases hcov j with rfl | rfl | rfl | rfl
    · -- j = s₀
      have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D := by dsimp [c']; simp
      simp only [↓reduceIte, hc's0]
      dsimp [x] at hxk
      fin_cases k
      · simp at hxk ⊢
        have hwi0 : w i 0 * σ i = α i := rfl
        rw [hwi0]
        rcases Nat.eq_zero_or_pos (c s₀) with hcs0 | hcs_pos
        · simp [hcs0]
          have hval_nn : ∀ u (d : ℕ), 0 ≤ (d : ℤ) * β u + (c' u : ℤ) * D := fun u d =>
            add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos u)))
              (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
          rcases hcov i with rfl | rfl | rfl | rfl
          · exact (hij rfl).elim
          · simp [hs0_ap.symm]; exact hval_nn ap d₁
          · simp [hs0_2.symm, hap_2.symm]; exact hval_nn 2 d₃
          · simp [hs0_3.symm, hap_3.symm]; exact hval_nn 3 d₃
        · have hDs0 : D ≤ (c s₀ : ℤ) * D := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c s₀ : ℤ)) (le_of_lt hD_pos); linarith
          rcases hcov i with rfl | rfl | rfl | rfl
          · exact (hij rfl).elim
          · have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D + D := by
              dsimp [c']; simp [hs0_ap.symm]; ring
            have hna0 : ap ≠ s₀ := hs0_ap.symm
            simp only [hna0, ↓reduceIte, hc'ap]
            by_cases ha_lt : α ap < D
            · by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha_lt, by linarith⟩)))))
            · by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩))))
          · have hc'2 : (c' 2 : ℤ) * D = cm := by
              dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
            have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
            have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
            simp only [hn20, hn2a, ↓reduceIte, hc'2]
            by_cases ha_lt : α 2 < D
            · by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha_lt, by linarith⟩)))))))
            · by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩))))))
          · have hc'3 : (c' 3 : ℤ) * D = cm := by
              dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
            have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
            have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
            simp only [hn30, hn3a, ↓reduceIte, hc'3]
            by_cases ha_lt : α 3 < D
            · by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hDs0, ha_lt, by linarith⟩))))))))
            · by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩))))))))
      · simp at hxk
      · dsimp [c'] at hxk; simp at hxk ⊢
        rw [hσD i]
        have hDs0 : D ≤ (c s₀ : ℤ) * D := by
          have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c s₀ : ℤ)) (le_of_lt hD_pos); linarith
        rcases hcov i with rfl | rfl | rfl | rfl
        · exact (hij rfl).elim
        · have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D + D := by
            dsimp [c']; simp [hs0_ap.symm]; ring
          have hna0 : ap ≠ s₀ := hs0_ap.symm
          simp only [hna0, ↓reduceIte, hc'ap]
          by_contra hlt; push Not at hlt
          exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩))))
        · have hc'2 : (c' 2 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]
          by_contra hlt; push Not at hlt
          exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩))))))
        · have hc'3 : (c' 3 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, ↓reduceIte, hc'3]
          by_contra hlt; push Not at hlt
          exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩))))))))
    · -- j = ap
      have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D + D := by
        dsimp [c']; simp [hs0_ap.symm]; ring
      have hna0 : ap ≠ s₀ := hs0_ap.symm
      simp only [hna0, ↓reduceIte, hc'ap]
      dsimp [x] at hxk; simp [hs0_ap.symm] at hxk
      fin_cases k
      · simp at hxk
      · simp at hxk ⊢
        have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
          dsimp [β]
          have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          rw [this]; ring
        rcases hcov i with rfl | rfl | rfl | rfl
        · have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D := by dsimp [c']; simp
          simp only [↓reduceIte, hc's0]
          have : (d₁ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₁ : ℤ) * β s₀ - D := by
            dsimp [β]; linarith [hβs0_gt]
          linarith [hs0_ge_ap]
        · exact (hij rfl).elim
        · have hc'2 : (c' 2 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]
          by_contra hlt; push Not at hlt
          exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub])))
        · have hc'3 : (c' 3 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, ↓reduceIte, hc'3]
          by_contra hlt; push Not at hlt
          exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub]))))
      · simp at hxk ⊢
        rw [hσD i]
        have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
          have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
          rw [this]; ring
        rcases hcov i with rfl | rfl | rfl | rfl
        · have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D := by dsimp [c']; simp
          simp only [↓reduceIte, hc's0]; linarith [hs0_ge_ap]
        · exact (hij rfl).elim
        · have hc'2 : (c' 2 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]
          by_contra hlt; push Not at hlt
          exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub, hβ2_lt])))
        · have hc'3 : (c' 3 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, ↓reduceIte, hc'3]
          by_contra hlt; push Not at hlt
          exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβ3_lt]))))
    · -- j = 2
      have hc'2 : (c' 2 : ℤ) * D = cm := by
        dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
      have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
      have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
      simp only [hn20, hn2a, ↓reduceIte, hc'2]
      dsimp [x, c'] at hxk; simp [hs0_2.symm, hap_2.symm] at hxk
      have hcm_le3 : cm ≤ (c 3 : ℤ) * D := eq_min_le2_z rfl
      fin_cases k
      · simp at hxk
      · simp at hxk ⊢
        have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
          dsimp [β]
          have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
          rw [this]; ring
        rcases hcov i with rfl | rfl | rfl | rfl
        · have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D := by dsimp [c']; simp
          simp only [↓reduceIte, hc's0]
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
            have hle : ((d₃ - 1 : ℕ) : ℤ) * β s₀ ≤ (d₁ : ℤ) * β s₀ :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
            have hc_nn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
            linarith [hs0_ge_ap, hd3_sub]
          · have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hmp; omega
            have hD3 : D ≤ (c 3 : ℤ) * D := by
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
            have hw3 := (hwf3 hD3).1
            have : (d₃ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₃ : ℤ) * β s₀ - D := by
              dsimp [β]; linarith [hβs0_gt]
            linarith [hPs0_ub]
        · have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D + D := by
            dsimp [c']; simp [hs0_ap.symm]; ring
          simp only [hna0, ↓reduceIte, hc'ap]
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
            have hle : ((d₃ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
            have hc_nn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
            linarith [hd3_sub, hD_pos]
          · have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hmp; omega
            have hD3 : D ≤ (c 3 : ℤ) * D := by
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
            have hw3 := (hwf3 hD3).2
            have : (d₃ : ℤ) * β ap - w ap 1 * σ ap < (d₃ : ℤ) * β ap - D := by
              dsimp [β]; linarith [hβap_gt]
            linarith [hPap_ub, hD_pos]
        · exact (hij rfl).elim
        · have hc'3 : (c' 3 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, ↓reduceIte, hc'3]
          have := hβ_pos 3; dsimp [β] at this; linarith
      · simp at hxk ⊢
        rw [hσD i]
        have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hxk; omega
        have hD3 : D ≤ (c 3 : ℤ) * D := by
          have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
        rcases hcov i with rfl | rfl | rfl | rfl
        · have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D := by dsimp [c']; simp
          simp only [↓reduceIte, hc's0]; linarith [(hwf3 hD3).1, hPs0_ub]
        · have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D + D := by
            dsimp [c']; simp [hs0_ap.symm]; ring
          have hna0 : ap ≠ s₀ := hs0_ap.symm
          simp only [hna0, ↓reduceIte, hc'ap]; linarith [(hwf3 hD3).2, hPap_ub, hD_pos]
        · exact (hij rfl).elim
        · have hc'3 : (c' 3 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, ↓reduceIte, hc'3]; linarith [hD_pos]
    · -- j = 3
      have hc'3 : (c' 3 : ℤ) * D = cm := by
        dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
      have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
      have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
      simp only [hn30, hn3a, ↓reduceIte, hc'3]
      dsimp [x, c'] at hxk; simp [hs0_3.symm, hap_3.symm] at hxk
      have hcm_le3 : cm ≤ (c 3 : ℤ) * D := eq_min_le2_z rfl
      fin_cases k
      · simp at hxk
      · simp at hxk ⊢
        have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
          dsimp [β]
          have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
          rw [this]; ring
        rcases hcov i with rfl | rfl | rfl | rfl
        · have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D := by dsimp [c']; simp
          simp only [↓reduceIte, hc's0]
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
            have hle : ((d₃ - 1 : ℕ) : ℤ) * β s₀ ≤ (d₁ : ℤ) * β s₀ :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
            have hc_nn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
            linarith [hs0_ge_ap, hd3_sub]
          · have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hmp; omega
            have hD3 : D ≤ (c 3 : ℤ) * D := by
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
            have hw3 := (hwf3 hD3).1
            have : (d₃ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₃ : ℤ) * β s₀ - D := by
              dsimp [β]; linarith [hβs0_gt]
            linarith [hPs0_ub]
        · have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D + D := by
            dsimp [c']; simp [hs0_ap.symm]; ring
          have hna0 : ap ≠ s₀ := hs0_ap.symm
          simp only [hna0, ↓reduceIte, hc'ap]
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
            have hle : ((d₃ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
            have hc_nn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
            linarith [hd3_sub, hD_pos]
          · have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hmp; omega
            have hD3 : D ≤ (c 3 : ℤ) * D := by
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
            have hw3 := (hwf3 hD3).2
            have : (d₃ : ℤ) * β ap - w ap 1 * σ ap < (d₃ : ℤ) * β ap - D := by
              dsimp [β]; linarith [hβap_gt]
            linarith [hPap_ub, hD_pos]
        · have hc'2 : (c' 2 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]
          have := hβ_pos 2; dsimp [β] at this; linarith
        · exact (hij rfl).elim
      · simp at hxk ⊢
        rw [hσD i]
        have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hxk; omega
        have hD3 : D ≤ (c 3 : ℤ) * D := by
          have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
        rcases hcov i with rfl | rfl | rfl | rfl
        · have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D := by dsimp [c']; simp
          simp only [↓reduceIte, hc's0]; linarith [(hwf3 hD3).1, hPs0_ub]
        · have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D + D := by
            dsimp [c']; simp [hs0_ap.symm]; ring
          have hna0 : ap ≠ s₀ := hs0_ap.symm
          simp only [hna0, ↓reduceIte, hc'ap]; linarith [(hwf3 hD3).2, hPap_ub, hD_pos]
        · have hc'2 : (c' 2 : ℤ) * D = cm := by
            dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]; linarith [hD_pos]
        · exact (hij rfl).elim

end TruthMines.AdditiveEFX
