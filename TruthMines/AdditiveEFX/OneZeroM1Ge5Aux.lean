/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroForcedA

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

/-!
# Auxiliary Closed-Form & Shift Dichotomies for `m 0 = 1, |A| = 2, 5 ≤ M₁ ≤ M₂`

This module provides the companion integer-arithmetic, Frozen-`B`, Walrasian-coupled `wA`,
and `+1` type-2 shift dichotomies complementing `OneZeroForcedA.lean` to close `5 ≤ M₁ ≤ M₂`:

1. `m2D_mod4_half_cases`, `ratio_cut_q_mul`, `q_mul_cases`: exact `D`-scaled modular and
   symbolic `M₁ = 6 * q + r` (`1 ≤ q`) linear decompositions.
2. `exists_frozenB_at`: 3-agent pure-linear Frozen-`B` (`c s₀ = 0`) priority water-filling
   for fixed `s₀ ∈ {2, 3}`.
3. `exists_wA_coupled_dichotomy`: 1-vector Walrasian-coupled `wA(d, d₂)` water-filling
   dichotomy for arbitrary `d + d₂ = M₁`, `1 ≤ d₂`.
4. `exists_forcedB_at`, `exists_forcedB_shift_bp_to_s0`, `exists_forcedB_shift_one_to_s0`:
   fixed-`s₀` Forced-`B` and its `bp → s₀` / `1 → s₀` `+1` type-2 shift lemmas.
5. `exists_forcedA_efx_priced_parity_shift_s0`, `exists_forcedA_efx_priced_step1_shift_s0`,
   `exists_forcedA_efx_priced_d3_zero_shift_s0`: companion `+1` type-2 shifts to `s₀` for
   `EFX₀`-anchored Forced-`A`.
-/

/-- Coupled `(M₂ / 2, M₂ / 4)` decomposition of `(M₂ : ℤ) * D` with non-negativity. -/
theorem m2D_mod4_half_cases (M₂ : ℕ) {D : ℤ} (hD : 0 < D) :
    let HM2 : ℤ := ((M₂ / 2 : ℕ) : ℤ) * D
    let TM2 : ℤ := ((M₂ / 3 : ℕ) : ℤ) * D
    let QM2 : ℤ := ((M₂ / 4 : ℕ) : ℤ) * D
    0 ≤ HM2 ∧ 0 ≤ TM2 ∧ 0 ≤ QM2 ∧
    ((HM2 = 2 * QM2 ∧ (M₂ : ℤ) * D = 4 * QM2) ∨
     (HM2 = 2 * QM2 ∧ (M₂ : ℤ) * D = 4 * QM2 + D) ∨
     (HM2 = 2 * QM2 + D ∧ (M₂ : ℤ) * D = 4 * QM2 + 2 * D) ∨
     (HM2 = 2 * QM2 + D ∧ (M₂ : ℤ) * D = 4 * QM2 + 3 * D)) := by
  intro HM2 TM2 QM2
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD),
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD),
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD), ?_⟩
  have hmod : M₂ % 4 = 0 ∨ M₂ % 4 = 1 ∨ M₂ % 4 = 2 ∨ M₂ % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · left
    have hq : M₂ = 4 * (M₂ / 4) := by omega
    have hh : M₂ / 2 = 2 * (M₂ / 4) := by omega
    dsimp only [HM2, QM2]; constructor <;> [rw [hh]; conv_lhs => rw [hq]] <;> push_cast <;> ring
  · right; left
    have hq : M₂ = 4 * (M₂ / 4) + 1 := by omega
    have hh : M₂ / 2 = 2 * (M₂ / 4) := by omega
    dsimp only [HM2, QM2]; constructor <;> [rw [hh]; conv_lhs => rw [hq]] <;> push_cast <;> ring
  · right; right; left
    have hq : M₂ = 4 * (M₂ / 4) + 2 := by omega
    have hh : M₂ / 2 = 2 * (M₂ / 4) + 1 := by omega
    dsimp only [HM2, QM2]; constructor <;> [rw [hh]; conv_lhs => rw [hq]] <;> push_cast <;> ring
  · right; right; right
    have hq : M₂ = 4 * (M₂ / 4) + 3 := by omega
    have hh : M₂ / 2 = 2 * (M₂ / 4) + 1 := by omega
    dsimp only [HM2, QM2]; constructor <;> [rw [hh]; conv_lhs => rw [hq]] <;> push_cast <;> ring

/-- Exact linear ratio cut tying `a * x` vs `b * D` to `a * (q * x)` vs `b * (q * D)` for `1 ≤ q`. -/
theorem ratio_cut_q_mul {q : ℕ} (hq : 1 ≤ q) (a b x D : ℤ) :
    (a * x ≤ b * D ∧ a * ((q : ℤ) * x) ≤ b * ((q : ℤ) * D)) ∨
    (b * D < a * x ∧ b * ((q : ℤ) * D) < a * ((q : ℤ) * x)) := by
  by_cases h : a * x ≤ b * D
  · left
    refine ⟨h, ?_⟩
    calc a * ((q : ℤ) * x)
        = (q : ℤ) * (a * x) := by ring
      _ ≤ (q : ℤ) * (b * D) := mul_le_mul_of_nonneg_left h (by omega)
      _ = b * ((q : ℤ) * D) := by ring
  · right
    push Not at h
    refine ⟨h, ?_⟩
    have hqp : (0 : ℤ) < (q : ℤ) := by omega
    calc b * ((q : ℤ) * D)
        = (q : ℤ) * (b * D) := by ring
      _ < (q : ℤ) * (a * x) := mul_lt_mul_of_pos_left h hqp
      _ = a * ((q : ℤ) * x) := by ring

/-- Symbolic `1 ≤ q` decomposition of `qD = (q : ℤ) * D` and `qβ i = (q : ℤ) * β i`. -/
theorem q_mul_cases {q : ℕ} (hq : 1 ≤ q) {D : ℤ} {β : Fin 4 → ℤ}
    (hb10 : β 1 ≤ β 0) (hb1 : D < β 1) (hb2 : β 2 < D) (hb32 : β 3 ≤ β 2) (hb3 : 0 < β 3) :
    let qD : ℤ := (q : ℤ) * D
    let qβ : Fin 4 → ℤ := fun i => (q : ℤ) * β i
    (qD = 1 * D ∧ qβ 0 = 1 * β 0 ∧ qβ 1 = 1 * β 1 ∧ qβ 2 = 1 * β 2 ∧ qβ 3 = 1 * β 3) ∨
    (qD = 2 * D ∧ qβ 0 = 2 * β 0 ∧ qβ 1 = 2 * β 1 ∧ qβ 2 = 2 * β 2 ∧ qβ 3 = 2 * β 3) ∨
    (3 * D ≤ qD ∧
     qβ 1 - 3 * β 1 ≤ qβ 0 - 3 * β 0 ∧
     qD - 3 * D ≤ qβ 1 - 3 * β 1 ∧
     qβ 2 - 3 * β 2 ≤ qD - 3 * D ∧
     qβ 3 - 3 * β 3 ≤ qβ 2 - 3 * β 2 ∧
     0 ≤ qβ 3 - 3 * β 3) := by
  intro qD qβ
  by_cases h1 : q = 1
  · left; dsimp [qD, qβ]; subst h1; simp
  · by_cases h2 : q = 2
    · right; left; dsimp [qD, qβ]; subst h2; norm_num
    · right; right
      have hq3 : (0 : ℤ) ≤ (q : ℤ) - 3 := by omega
      have hD_pos : 0 < D := lt_trans (lt_of_lt_of_le hb3 hb32) hb2
      dsimp [qD, qβ]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hm := mul_le_mul_of_nonneg_right (by omega : (3 : ℤ) ≤ (q : ℤ)) (le_of_lt hD_pos)
        linarith
      · have hm := mul_le_mul_of_nonneg_left hb10 hq3; linarith
      · have hm := mul_le_mul_of_nonneg_left (le_of_lt hb1) hq3; linarith
      · have hm := mul_le_mul_of_nonneg_left (le_of_lt hb2) hq3; linarith
      · have hm := mul_le_mul_of_nonneg_left hb32 hq3; linarith
      · have hm := mul_nonneg hq3 (le_of_lt hb3); linarith

/-- **3-Agent Pure-Linear Frozen-`B` (`c s₀ = 0`) Priority Water-Filling Dichotomy**:
For fixed `s₀_in ∈ {2, 3}` (`bp = 5 - s₀_in`) and `d₃ ≤ d₂ ≤ d₁`, `1 ≤ d₂`, `d₁ + d₂ + d₃ = M₁`,
assigns singleton `(1, 0, 0)` to `s₀_in` (`c s₀_in = 0`) and water-fills `M₂` across `{0, 1, bp}`
with pure-linear prices `P bp = d₃ * β bp`, `P 1 = P bp + (d₂ - d₃) * β 1`,
`P 0 = P 1 + (d₁ - d₂) * β 1`. -/
theorem exists_frozenB_at
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (s₀_in : Fin 4) (hs0_in : s₀_in = 2 ∨ s₀_in = 3)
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
    (∃ (bp : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      bp = (if s₀_in = 2 then 3 else 2) ∧
      (c s₀_in : ℤ) * D = 0 ∧
      (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c bp : ℤ) * D = (M₂ : ℤ) * D ∧
      P bp = (d₃ : ℤ) * β bp ∧
      P 1 = P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1 ∧
      P 0 = P 1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ∧
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      (∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
        α j < α i → D ≤ (c j : ℤ) * D →
        P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) ∧
      (((d₃ : ℤ) * β bp + (c bp : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β bp + (c 0 : ℤ) * D) ∨
       ((d₃ : ℤ) * β bp + (c bp : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β bp + (c 1 : ℤ) * D) ∨
       (α s₀_in < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in + (c 0 : ℤ) * D) ∨
       (α s₀_in < ((d₂ - 1 : ℕ) : ℤ) * β s₀_in + (c 1 : ℤ) * D) ∨
       (D ≤ (c bp : ℤ) * D ∧ α s₀_in < (d₃ : ℤ) * β s₀_in + (c bp : ℤ) * D - D) ∨
       ((c 0 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 1) ∨
       (1 ≤ d₃ ∧ α s₀_in < ((d₃ - 1 : ℕ) : ℤ) * β s₀_in + (c bp : ℤ) * D))) := by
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
  let s₀ : Fin 4 := if s₀_in = 2 then 2 else 3
  let bp : Fin 4 := if s₀ = 2 then 3 else 2
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hs0_B : s₀ = 2 ∨ s₀ = 3 := by rw [hs0_eq]; exact hs0_in
  have hs0_bp_pair : (s₀ = 2 ∧ bp = 3) ∨ (s₀ = 3 ∧ bp = 2) := by
    rcases hs0_B with hs | hs
    · left; exact ⟨hs, by dsimp [bp]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [bp]; rw [hs]; decide⟩
  have hbp_eq : bp = (if s₀_in = 2 then 3 else 2) := by dsimp [bp]; rw [hs0_eq]
  have hβs0_lt : β s₀ < D := by rcases hs0_B with h | h <;> rw [h] <;> assumption
  have hβbp_lt : β bp < D := by
    rcases hs0_bp_pair with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> assumption
  let pbp : ℤ := (d₃ : ℤ) * β bp
  let p1 : ℤ := pbp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1
  let p0 : ℤ := p1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β 1
  let ps0 : ℤ := pbp + (M₂ : ℤ) * D + D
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
  have hc4 : c 0 + c 1 + c 2 + c 3 = M₂ := by rw [← hc_sum, Fin.sum_univ_four]
  have hcs0_zero : c s₀ = 0 := by
    by_contra hnz
    have hc1 : 1 ≤ c s₀ := by omega
    have hw := hc_water bp s₀ hc1
    change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P bp + (c bp : ℤ) * D at hw
    rw [hPs0, hPbp] at hw; dsimp [ps0] at hw
    have hcbp_le : c bp ≤ M₂ := by
      rcases hs0_bp_pair with ⟨_, hb⟩ | ⟨_, hb⟩ <;> (rw [hb]; omega)
    have hcbpD : (c bp : ℤ) * D ≤ (M₂ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcbp_le) (le_of_lt hD_pos)
    have hnn : 0 ≤ ((c s₀ - 1 : ℕ) : ℤ) * D :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    linarith
  have hcs0D : (c s₀ : ℤ) * D = 0 := by simp [hcs0_zero]
  have hc3_sumD : (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c bp : ℤ) * D = (M₂ : ℤ) * D := by
    have hsum3 : c 0 + c 1 + c bp = M₂ := by
      rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩ <;> (rw [hs] at hcs0_zero; rw [hb]; omega)
    have : ((c 0 : ℤ) + (c 1 : ℤ) + (c bp : ℤ)) * D = (M₂ : ℤ) * D := by
      exact_mod_cast congrArg (· * D) (show (c 0 + c 1 + c bp : ℤ) = (M₂ : ℤ) by exact_mod_cast hsum3)
    linarith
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
    rw [Fin.sum_univ_four]
    rcases hs0_bp_pair with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
      (dsimp [x]; rw [hs]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    refine ⟨bp, P, c, hbp_eq, ?_, hc3_sumD, hPbp, ?_, ?_, hwf, halpha_tie, ?_⟩
    · rw [← hs0_eq]; exact hcs0D
    · rw [hP1, hPbp]
    · rw [hP0, hP1]
    · rw [← hs0_eq]
      by_contra hno_obs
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
      by_cases hij : i = j
      · subst hij
        have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i)
        linarith
      calc (typeVal (w i) (x j) - w i k) * σ i
          = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
        _ ≤ typeVal (w i) (x i) * σ i := by
          rw [hx_sc i j, hx_sc i i]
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
                dsimp [β]; have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
                rw [this]; ring
              rcases hcov i with rfl | rfl | rfl | rfl
              · exact (hij rfl).elim
              · simp
                rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
                · simp [hc00]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hc00], by linarith [hd1_sub]⟩))))))
                · have ⟨_, hsub0⟩ := hcs_D 0 hc0p
                  have hw := hc_water 1 0 hc0p
                  change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                  rw [hsub0, hP0, hP1] at hw; dsimp [p0] at hw
                  have : (d₁ : ℤ) * β 1 - w 1 1 * σ 1 < (d₁ : ℤ) * β 1 - D := by
                    dsimp [β]; linarith [hβ1_gt]
                  linarith
              · simp [h0_s0.symm, h1_s0.symm, hcs0D]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub]))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inl (by linarith [hd1_sub]))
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
              · simp [h0_s0.symm, h1_s0.symm, hcs0D]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβs0_lt]))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inl (by linarith [hd1_sub, hβbp_lt]))
          · -- j = 1
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk ⊢
              have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
                dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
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
              · simp [h0_s0.symm, h1_s0.symm, hcs0D]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub])))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inl (by linarith [hd2_sub])))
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
              · simp [h0_s0.symm, h1_s0.symm, hcs0D]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβs0_lt])))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inl (by linarith [hd2_sub, hβbp_lt])))
          · -- j = s₀ (singleton (1, 0, 0)!)
            have hns0 : s₀ ≠ 0 := h0_s0.symm
            have hns1 : s₀ ≠ 1 := h1_s0.symm
            simp only [hns0, hns1, ↓reduceIte, hcs0D]
            dsimp [x] at hxk; simp [h0_s0.symm, h1_s0.symm, hcs0_zero] at hxk
            fin_cases k
            · simp at hxk ⊢
              have hwi0 : w i 0 * σ i = α i := rfl
              rw [hwi0]
              have hval_nn : ∀ u (d : ℕ), 0 ≤ (d : ℤ) * β u + (c u : ℤ) * D := fun u d =>
                add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos u)))
                  (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
              rcases hcov i with rfl | rfl | rfl | rfl
              · simp; exact hval_nn 0 d₁
              · simp; exact hval_nn 1 d₂
              · exact (hij rfl).elim
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]; exact hval_nn bp d₃
            · simp at hxk
            · simp at hxk
          · -- j = bp
            have hnb0 : bp ≠ 0 := h0_bp.symm
            have hnb1 : bp ≠ 1 := h1_bp.symm
            have hnbs : bp ≠ s₀ := hs0_bp.symm
            simp only [hnb0, hnb1, hnbs, ↓reduceIte]
            dsimp [x] at hxk; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm] at hxk
            fin_cases k
            · simp at hxk
            · simp at hxk ⊢
              have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
                dsimp [β]; have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
                rw [this]; ring
              rcases hcov i with rfl | rfl | rfl | rfl
              · simp
                rcases Nat.eq_zero_or_pos (c bp) with hcb0 | hcbp
                · simp [hcb0]
                  have hle : ((d₃ - 1 : ℕ) : ℤ) * β 0 ≤ (d₁ : ℤ) * β 0 :=
                    mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 0))
                  have hnn : 0 ≤ (c 0 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                  linarith [hd3_sub]
                · have ⟨_, hsub_bp⟩ := hcs_D bp hcbp
                  have hw := hc_water 0 bp hcbp
                  change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
                  rw [hsub_bp, hPbp, hP0] at hw; dsimp [p0, p1, pbp] at hw
                  have h13 : ((d₁ : ℤ) - (d₃ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 :=
                    mul_le_mul_of_nonneg_left hβ10 (by omega)
                  have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                    mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
                  have : (d₃ : ℤ) * β 0 - w 0 1 * σ 0 < (d₃ : ℤ) * β 0 - D := by
                    dsimp [β]; linarith [hβ0_gt]
                  linarith
              · simp
                rcases Nat.eq_zero_or_pos (c bp) with hcb0 | hcbp
                · simp [hcb0]
                  have hle : ((d₃ - 1 : ℕ) : ℤ) * β 1 ≤ (d₂ : ℤ) * β 1 :=
                    mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 1))
                  have hnn : 0 ≤ (c 1 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                  linarith [hd3_sub]
                · have ⟨_, hsub_bp⟩ := hcs_D bp hcbp
                  have hw := hc_water 1 bp hcbp
                  change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                  rw [hsub_bp, hPbp, hP1] at hw; dsimp [p1, pbp] at hw
                  have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 1 :=
                    mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ1_gt)) (Nat.cast_nonneg _)
                  have : (d₃ : ℤ) * β 1 - w 1 1 * σ 1 < (d₃ : ℤ) * β 1 - D := by
                    dsimp [β]; linarith [hβ1_gt]
                  linarith
              · simp [h0_s0.symm, h1_s0.symm, hcs0D]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxk, by linarith [hd3_sub]⟩))))))
              · exact (hij rfl).elim
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨hDbp, hsub_bp⟩ := hcs_D bp hxk
              rcases hcov i with rfl | rfl | rfl | rfl
              · simp
                have hw := hc_water 0 bp hxk
                change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
                rw [hsub_bp, hPbp, hP0] at hw; dsimp [p0, p1, pbp] at hw
                have h13 : ((d₁ : ℤ) - (d₃ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 :=
                  mul_le_mul_of_nonneg_left hβ10 (by omega)
                have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                  mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
                linarith
              · simp
                have hw := hc_water 1 bp hxk
                change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                rw [hsub_bp, hPbp, hP1] at hw; dsimp [p1, pbp] at hw
                have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 1 :=
                  mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ1_gt)) (Nat.cast_nonneg _)
                linarith
              · simp [h0_s0.symm, h1_s0.symm, hcs0D]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDbp, by linarith⟩)))))
              · exact (hij rfl).elim

/-- **1-Vector Walrasian-Coupled `wA(d, d₂)` Water-Filling Dichotomy**:
For arbitrary `d + d₂ = M₁` with `1 ≤ d₂`, selects the welfare-winning agent `u_hi ∈ {0, 1}`
comparing `α 1 - (d₂ - d) * β 1` against `α 0 - (d₂ - d) * β 0`, defines a single price vector
`P : Fin 4 → ℤ` with `P 2 = 0`, `P 3 = 0`, and runs priority water-filling once on `P`. -/
theorem exists_wA_coupled_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    {M₁ d d₂ : ℕ} (hd2_pos : 1 ≤ d₂) (hd_sum : d + d₂ = M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      P 2 = 0 ∧ P 3 = 0 ∧
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      (∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
        α j < α i → D ≤ (c j : ℤ) * D →
        P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) ∧
      ((α 1 - ((d₂ : ℤ) - (d : ℤ)) * β 1 ≤ α 0 - ((d₂ : ℤ) - (d : ℤ)) * β 0 ∧
        P 1 = (d₂ : ℤ) * β 1 ∧
        P 0 = P 1 + α 0 + (d : ℤ) * β 0 - (d₂ : ℤ) * β 0 ∧
        (((c 1 : ℤ) * D = 0 ∧ α 0 + (d : ℤ) * β 0 + (c 0 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 0) ∨
         (D ≤ (c 0 : ℤ) * D ∧ α 1 < D ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < (d : ℤ) * β 1 + (c 0 : ℤ) * D) ∨
         (1 ≤ d ∧ (c 0 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < (d : ℤ) * β 1) ∨
         (1 ≤ d ∧ (c 0 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < α 1 + ((d - 1 : ℕ) : ℤ) * β 1) ∨
         ((c 1 : ℤ) * D = 0 ∧ (c 2 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 2) ∨
         ((c 2 : ℤ) * D < (d : ℤ) * β 2 + (c 0 : ℤ) * D) ∨
         (D ≤ (c 0 : ℤ) * D ∧ (c 2 : ℤ) * D < α 2 + (d : ℤ) * β 2 + (c 0 : ℤ) * D - D) ∨
         (1 ≤ d ∧ (c 2 : ℤ) * D < α 2 + ((d - 1 : ℕ) : ℤ) * β 2 + (c 0 : ℤ) * D) ∨
         ((c 1 : ℤ) * D = 0 ∧ (c 3 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 3) ∨
         ((c 3 : ℤ) * D < (d : ℤ) * β 3 + (c 0 : ℤ) * D) ∨
         (D ≤ (c 0 : ℤ) * D ∧ (c 3 : ℤ) * D < α 3 + (d : ℤ) * β 3 + (c 0 : ℤ) * D - D) ∨
         (1 ≤ d ∧ (c 3 : ℤ) * D < α 3 + ((d - 1 : ℕ) : ℤ) * β 3 + (c 0 : ℤ) * D))) ∨
       (α 0 - ((d₂ : ℤ) - (d : ℤ)) * β 0 < α 1 - ((d₂ : ℤ) - (d : ℤ)) * β 1 ∧
        P 1 = α 1 + (d : ℤ) * β 1 ∧
        P 0 = imin ((d₂ : ℤ) * β 0) (P 1 + (d₂ : ℤ) * β 0 - (α 0 + (d : ℤ) * β 0)) ∧
        (((c 0 : ℤ) * D = 0 ∧ α 1 + (d : ℤ) * β 1 + (c 1 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 1) ∨
         (D ≤ (c 1 : ℤ) * D ∧ α 0 < D ∧ (d₂ : ℤ) * β 0 + (c 0 : ℤ) * D < (d : ℤ) * β 0 + (c 1 : ℤ) * D) ∨
         (1 ≤ d ∧ (c 1 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 0 + (c 0 : ℤ) * D < (d : ℤ) * β 0) ∨
         (1 ≤ d ∧ (c 1 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 0 + (c 0 : ℤ) * D < α 0 + ((d - 1 : ℕ) : ℤ) * β 0) ∨
         ((c 2 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 2 + (c 0 : ℤ) * D) ∨
         ((c 2 : ℤ) * D < (d : ℤ) * β 2 + (c 1 : ℤ) * D) ∨
         (D ≤ (c 1 : ℤ) * D ∧ (c 2 : ℤ) * D < α 2 + (d : ℤ) * β 2 + (c 1 : ℤ) * D - D) ∨
         (1 ≤ d ∧ (c 2 : ℤ) * D < α 2 + ((d - 1 : ℕ) : ℤ) * β 2 + (c 1 : ℤ) * D) ∨
         ((c 3 : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β 3 + (c 0 : ℤ) * D) ∨
         ((c 3 : ℤ) * D < (d : ℤ) * β 3 + (c 1 : ℤ) * D) ∨
         (D ≤ (c 1 : ℤ) * D ∧ (c 3 : ℤ) * D < α 3 + (d : ℤ) * β 3 + (c 1 : ℤ) * D - D) ∨
         (1 ≤ d ∧ (c 3 : ℤ) * D < α 3 + ((d - 1 : ℕ) : ℤ) * β 3 + (c 1 : ℤ) * D))))) := by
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
  have hcs_D : ∀ (c : Fin 4 → ℕ) (u : Fin 4), 1 ≤ c u →
      D ≤ (c u : ℤ) * D ∧ ((c u - 1 : ℕ) : ℤ) * D = (c u : ℤ) * D - D := by
    intro c u hu
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c u : ℤ)) (le_of_lt hD_pos); linarith
    · have : ((c u - 1 : ℕ) : ℤ) = (c u : ℤ) - 1 := by omega
      rw [this]; ring
  by_cases h01 : α 1 - ((d₂ : ℤ) - (d : ℤ)) * β 1 ≤ α 0 - ((d₂ : ℤ) - (d : ℤ)) * β 0
  · -- Branch u_hi = 0, u_lo = 1
    let p1 : ℤ := (d₂ : ℤ) * β 1
    let p0 : ℤ := p1 + α 0 + (d : ℤ) * β 0 - (d₂ : ℤ) * β 0
    let P : Fin 4 → ℤ := fun i => if i = 0 then p0 else if i = 1 then p1 else 0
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
        · right; constructor <;> [rcases hi with rfl | rfl; rcases hj with rfl | rfl] <;> exact le_of_lt ‹_›
        · left; constructor <;> [rcases hi with rfl | rfl; rcases hj with rfl | rfl] <;> assumption
      have hst := hc_alpha i j hsame hα_lt hcj1
      have ⟨_, hsub⟩ := hcs_D c j hcj1
      change P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D at hst
      rw [hsub] at hst; linarith
    let x : Fin 4 → Fin 3 → ℕ := fun j k =>
      (if j = 0 then (if k = 0 then 1 else if k = 1 then d else 0)
       else if j = 1 then (if k = 1 then d₂ else 0)
       else 0) + (if k = 2 then c j else 0)
    have hx_alloc : IsTypeCountAlloc
        (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
      intro k
      have hc4 : c 0 + c 1 + c 2 + c 3 = M₂ := by rw [← hc_sum, Fin.sum_univ_four]
      rw [Fin.sum_univ_four]; dsimp [x]; fin_cases k <;> simp <;> omega
    by_cases hefx : IsTypeCountEFX0 w x
    · exact Or.inl ⟨x, hx_alloc, hefx⟩
    · right
      refine ⟨P, c, rfl, rfl, hwf, halpha_tie, Or.inl ⟨h01, rfl, rfl, ?_⟩⟩
      by_contra hno_obs
      apply hefx
      intro i j k hxk
      have hp0_ub : p0 ≤ α 0 + (d : ℤ) * β 0 := by
        have hm : (d₂ : ℤ) * β 1 ≤ (d₂ : ℤ) * β 0 :=
          mul_le_mul_of_nonneg_left hβ10 (Nat.cast_nonneg _)
        dsimp [p0, p1]; linarith
      have hp1_ub : p1 ≤ p0 + (d₂ : ℤ) * β 1 - (α 1 + (d : ℤ) * β 1) := by
        dsimp [p0, p1]; linarith
      have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
          (if v = 0 then α u + (d : ℤ) * β u
           else if v = 1 then (d₂ : ℤ) * β u
           else 0) + (c v : ℤ) * D := by
        intro u v
        have hexp : typeVal (w u) (x v) * σ u =
            (x v 0 : ℤ) * α u + (x v 1 : ℤ) * β u + (x v 2 : ℤ) * D := by
          unfold typeVal; rw [Fin.sum_univ_three]; dsimp [α, β]
          calc ((x v 0 : ℤ) * w u 0 + (x v 1 : ℤ) * w u 1 + (x v 2 : ℤ) * w u 2) * σ u
              = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) +
                (x v 2 : ℤ) * (w u 2 * σ u) := by ring
            _ = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) + (x v 2 : ℤ) * D := by
                rw [hσD u]
        rw [hexp]; fin_cases v <;> (dsimp [x]; simp)
      suffices hsc : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
        le_of_mul_le_mul_right hsc (hσ_pos i)
      by_cases hij : i = j
      · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
      calc (typeVal (w i) (x j) - w i k) * σ i
          = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
        _ ≤ typeVal (w i) (x i) * σ i := by
          rw [hx_sc i j, hx_sc i i]
          fin_cases j
          · -- j = 0
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk ⊢
              have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
              fin_cases i
              · exact (hij rfl).elim
              · simp
                rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
                · simp [hc00]
                  rcases Nat.eq_zero_or_pos d with hd0 | hdp
                  · simp [hd0]
                    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 1)))
                      (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
                  · by_contra hlt; push Not at hlt
                    exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hdp, by simp [hc00], by linarith⟩)))
                · have ⟨hDc0, hsub0⟩ := hcs_D c 0 hc0p
                  have hw := hc_water 1 0 hc0p
                  change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                  dsimp [P] at hw; rw [hsub0] at hw
                  by_cases ha1 : α 1 < D
                  · by_contra hlt; push Not at hlt
                    exact hno_obs (Or.inr (Or.inl ⟨hDc0, ha1, by linarith⟩))
                  · linarith [hp1_ub]
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
            · simp at hxk ⊢
              have hd_sub : ∀ u : Fin 4, (d : ℤ) * β u - w u 1 * σ u = ((d - 1 : ℕ) : ℤ) * β u := fun u => by
                dsimp [β]; have : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
                rw [this]; ring
              fin_cases i
              · exact (hij rfl).elim
              · simp
                rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
                · simp [hc00]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by simp [hc00], by linarith [hd_sub 1]⟩))))
                · have ⟨_, hsub0⟩ := hcs_D c 0 hc0p
                  have hw := hc_water 1 0 hc0p
                  change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                  dsimp [P] at hw; rw [hsub0] at hw
                  have : (d : ℤ) * β 1 - w 1 1 * σ 1 < (d : ℤ) * β 1 - D := by
                    dsimp [β]; linarith [hβ1_gt]
                  linarith [hp1_ub]
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by linarith [hd_sub 2]⟩))))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxk, by linarith [hd_sub 3]⟩)))))))))))
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨hDc0, hsub0⟩ := hcs_D c 0 hxk
              have hw := hc_water i 0 hxk
              change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              rw [hsub0] at hw
              fin_cases i
              · exact (hij rfl).elim
              · dsimp [P] at hw; simp; linarith [hp1_ub]
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDc0, by linarith⟩)))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDc0, by linarith⟩)))))))))))
          · -- j = 1
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk ⊢
              have hd2_sub : ∀ u : Fin 4, (d₂ : ℤ) * β u - w u 1 * σ u = ((d₂ - 1 : ℕ) : ℤ) * β u := fun u => by
                dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
                rw [this]; ring
              fin_cases i
              · simp
                rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1p
                · simp [hc10]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inl ⟨by simp [hc10], by linarith [hd2_sub 0]⟩)
                · have ⟨_, hsub1⟩ := hcs_D c 1 hc1p
                  have hw := hc_water 0 1 hc1p
                  change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
                  dsimp [P, p0, p1] at hw; rw [hsub1] at hw
                  have : (d₂ : ℤ) * β 0 - w 0 1 * σ 0 < (d₂ : ℤ) * β 0 - D := by
                    dsimp [β]; linarith [hβ0_gt]
                  linarith
              · exact (hij rfl).elim
              · simp
                rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1p
                · simp [hc10]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hc10], by linarith [hd2_sub 2]⟩)))))
                · have ⟨_, hsub1⟩ := hcs_D c 1 hc1p
                  have hw := hc_prio 2 1 h2B (le_of_lt h1A) hc1p
                  change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D + 1 ≤ P 2 + (c 2 : ℤ) * D at hw
                  dsimp [P, p1] at hw; rw [hsub1] at hw
                  have hle1 : ((d₂ - 1 : ℕ) : ℤ) * β 2 ≤ ((d₂ - 1 : ℕ) : ℤ) * D :=
                    mul_le_mul_of_nonneg_left (le_of_lt hβ2_lt) (Nat.cast_nonneg _)
                  have hle2 : ((d₂ - 1 : ℕ) : ℤ) * D = (d₂ : ℤ) * D - D := by
                    have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
                    rw [this]; ring
                  have hle3 : (d₂ : ℤ) * D < (d₂ : ℤ) * β 1 :=
                    mul_lt_mul_of_pos_left hβ1_gt (by omega)
                  linarith [hd2_sub 2]
              · simp
                rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1p
                · simp [hc10]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hc10], by linarith [hd2_sub 3]⟩)))))))))
                · have ⟨_, hsub1⟩ := hcs_D c 1 hc1p
                  have hw := hc_prio 3 1 h3B (le_of_lt h1A) hc1p
                  change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D + 1 ≤ P 3 + (c 3 : ℤ) * D at hw
                  dsimp [P, p1] at hw; rw [hsub1] at hw
                  have hle1 : ((d₂ - 1 : ℕ) : ℤ) * β 3 ≤ ((d₂ - 1 : ℕ) : ℤ) * D :=
                    mul_le_mul_of_nonneg_left (le_of_lt hβ3_lt) (Nat.cast_nonneg _)
                  have hle2 : ((d₂ - 1 : ℕ) : ℤ) * D = (d₂ : ℤ) * D - D := by
                    have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
                    rw [this]; ring
                  have hle3 : (d₂ : ℤ) * D < (d₂ : ℤ) * β 1 :=
                    mul_lt_mul_of_pos_left hβ1_gt (by omega)
                  linarith [hd2_sub 3]
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨_, hsub1⟩ := hcs_D c 1 hxk
              fin_cases i
              · have hw := hc_water 0 1 hxk
                change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
                dsimp [P, p0, p1] at hw; rw [hsub1] at hw; simp; linarith
              · exact (hij rfl).elim
              · have hw := hc_prio 2 1 h2B (le_of_lt h1A) hxk
                change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D + 1 ≤ P 2 + (c 2 : ℤ) * D at hw
                dsimp [P, p1] at hw; rw [hsub1] at hw
                have hle : (d₂ : ℤ) * β 2 < (d₂ : ℤ) * β 1 :=
                  mul_lt_mul_of_pos_left (lt_trans hβ2_lt hβ1_gt) (by omega)
                simp; linarith
              · have hw := hc_prio 3 1 h3B (le_of_lt h1A) hxk
                change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D + 1 ≤ P 3 + (c 3 : ℤ) * D at hw
                dsimp [P, p1] at hw; rw [hsub1] at hw
                have hle : (d₂ : ℤ) * β 3 < (d₂ : ℤ) * β 1 :=
                  mul_lt_mul_of_pos_left (lt_trans hβ3_lt hβ1_gt) (by omega)
                simp; linarith
          · -- j = 2
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨_, hsub2⟩ := hcs_D c 2 hxk
              have hw := hc_water i 2 hxk
              change P 2 + ((c 2 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              dsimp [P] at hw; rw [hsub2] at hw
              fin_cases i
              · simp at hw ⊢; linarith [hp0_ub]
              · simp at hw ⊢
                have : 0 ≤ (d₂ : ℤ) * β 1 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 1))
                dsimp [p1] at hw; linarith
              · exact (hij rfl).elim
              · simp at hw ⊢; linarith
          · -- j = 3
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨_, hsub3⟩ := hcs_D c 3 hxk
              have hw := hc_water i 3 hxk
              change P 3 + ((c 3 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              dsimp [P] at hw; rw [hsub3] at hw
              fin_cases i
              · simp at hw ⊢; linarith [hp0_ub]
              · simp at hw ⊢
                have : 0 ≤ (d₂ : ℤ) * β 1 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 1))
                dsimp [p1] at hw; linarith
              · simp at hw ⊢; linarith
              · exact (hij rfl).elim
  · -- Branch u_hi = 1, u_lo = 0
    push Not at h01
    let p1 : ℤ := α 1 + (d : ℤ) * β 1
    let p0 : ℤ := imin ((d₂ : ℤ) * β 0) (p1 + (d₂ : ℤ) * β 0 - (α 0 + (d : ℤ) * β 0))
    let P : Fin 4 → ℤ := fun i => if i = 0 then p0 else if i = 1 then p1 else 0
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
        · right; constructor <;> [rcases hi with rfl | rfl; rcases hj with rfl | rfl] <;> exact le_of_lt ‹_›
        · left; constructor <;> [rcases hi with rfl | rfl; rcases hj with rfl | rfl] <;> assumption
      have hst := hc_alpha i j hsame hα_lt hcj1
      have ⟨_, hsub⟩ := hcs_D c j hcj1
      change P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D at hst
      rw [hsub] at hst; linarith
    let x : Fin 4 → Fin 3 → ℕ := fun j k =>
      (if j = 1 then (if k = 0 then 1 else if k = 1 then d else 0)
       else if j = 0 then (if k = 1 then d₂ else 0)
       else 0) + (if k = 2 then c j else 0)
    have hx_alloc : IsTypeCountAlloc
        (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
      intro k
      have hc4 : c 0 + c 1 + c 2 + c 3 = M₂ := by rw [← hc_sum, Fin.sum_univ_four]
      rw [Fin.sum_univ_four]; dsimp [x]; fin_cases k <;> simp <;> omega
    by_cases hefx : IsTypeCountEFX0 w x
    · exact Or.inl ⟨x, hx_alloc, hefx⟩
    · right
      refine ⟨P, c, rfl, rfl, hwf, halpha_tie, Or.inr ⟨h01, rfl, rfl, ?_⟩⟩
      by_contra hno_obs
      apply hefx
      intro i j k hxk
      have hp0_ub1 : p0 ≤ (d₂ : ℤ) * β 0 := eq_min_le1_z rfl
      have hp0_ub2 : p0 ≤ p1 + (d₂ : ℤ) * β 0 - (α 0 + (d : ℤ) * β 0) := eq_min_le2_z rfl
      have hp1_ub : p1 ≤ p0 + α 1 + (d : ℤ) * β 1 - (d₂ : ℤ) * β 1 := by
        rcases eq_min_or_z (rfl : p0 = imin ((d₂ : ℤ) * β 0) (p1 + (d₂ : ℤ) * β 0 - (α 0 + (d : ℤ) * β 0))) with h | h
        · have hm : (d₂ : ℤ) * β 1 ≤ (d₂ : ℤ) * β 0 :=
            mul_le_mul_of_nonneg_left hβ10 (Nat.cast_nonneg _)
          dsimp [p1] at h ⊢; linarith
        · dsimp [p1] at h ⊢; linarith
      have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
          (if v = 1 then α u + (d : ℤ) * β u
           else if v = 0 then (d₂ : ℤ) * β u
           else 0) + (c v : ℤ) * D := by
        intro u v
        have hexp : typeVal (w u) (x v) * σ u =
            (x v 0 : ℤ) * α u + (x v 1 : ℤ) * β u + (x v 2 : ℤ) * D := by
          unfold typeVal; rw [Fin.sum_univ_three]; dsimp [α, β]
          calc ((x v 0 : ℤ) * w u 0 + (x v 1 : ℤ) * w u 1 + (x v 2 : ℤ) * w u 2) * σ u
              = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) +
                (x v 2 : ℤ) * (w u 2 * σ u) := by ring
            _ = (x v 0 : ℤ) * (w u 0 * σ u) + (x v 1 : ℤ) * (w u 1 * σ u) + (x v 2 : ℤ) * D := by
                rw [hσD u]
        rw [hexp]; fin_cases v <;> (dsimp [x]; simp)
      suffices hsc : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
        le_of_mul_le_mul_right hsc (hσ_pos i)
      by_cases hij : i = j
      · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
      calc (typeVal (w i) (x j) - w i k) * σ i
          = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
        _ ≤ typeVal (w i) (x i) * σ i := by
          rw [hx_sc i j, hx_sc i i]
          fin_cases j
          · -- j = 0 (u_lo)
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk ⊢
              have hd2_sub : ∀ u : Fin 4, (d₂ : ℤ) * β u - w u 1 * σ u = ((d₂ - 1 : ℕ) : ℤ) * β u := fun u => by
                dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
                rw [this]; ring
              fin_cases i
              · exact (hij rfl).elim
              · simp
                rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
                · simp [hc00]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inl ⟨by simp [hc00], by linarith [hd2_sub 1]⟩)
                · have ⟨_, hsub0⟩ := hcs_D c 0 hc0p
                  have hw := hc_water 1 0 hc0p
                  change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                  dsimp [P] at hw; rw [hsub0] at hw
                  have : (d₂ : ℤ) * β 1 - w 1 1 * σ 1 < (d₂ : ℤ) * β 1 - D := by
                    dsimp [β]; linarith [hβ1_gt]
                  linarith [hp1_ub]
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub 2]))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub 3]))))))))))
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨_, hsub0⟩ := hcs_D c 0 hxk
              have hd2_sub : ∀ u : Fin 4, ((d₂ - 1 : ℕ) : ℤ) * β u = (d₂ : ℤ) * β u - β u := fun u => by
                have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
                rw [this]; ring
              fin_cases i
              · exact (hij rfl).elim
              · have hw := hc_water 1 0 hxk
                change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                dsimp [P] at hw; rw [hsub0] at hw; simp; linarith [hp1_ub]
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub 2, hβ2_lt]))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub 3, hβ3_lt]))))))))))
          · -- j = 1 (u_hi)
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk ⊢
              have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
              fin_cases i
              · simp
                rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1p
                · simp [hc10]
                  rcases Nat.eq_zero_or_pos d with hd0 | hdp
                  · simp [hd0]
                    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 0)))
                      (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
                  · by_contra hlt; push Not at hlt
                    exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hdp, by simp [hc10], by linarith⟩)))
                · have ⟨hDc1, hsub1⟩ := hcs_D c 1 hc1p
                  have hw := hc_water 0 1 hc1p
                  change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
                  dsimp [P] at hw; rw [hsub1] at hw
                  by_cases ha0 : α 0 < D
                  · by_contra hlt; push Not at hlt
                    exact hno_obs (Or.inr (Or.inl ⟨hDc1, ha0, by linarith [hp0_ub1]⟩))
                  · linarith [hp0_ub2]
              · exact (hij rfl).elim
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
            · simp at hxk ⊢
              have hd_sub : ∀ u : Fin 4, (d : ℤ) * β u - w u 1 * σ u = ((d - 1 : ℕ) : ℤ) * β u := fun u => by
                dsimp [β]; have : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
                rw [this]; ring
              fin_cases i
              · simp
                rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1p
                · simp [hc10]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by simp [hc10], by linarith [hd_sub 0]⟩))))
                · have ⟨_, hsub1⟩ := hcs_D c 1 hc1p
                  have hw := hc_water 0 1 hc1p
                  change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
                  dsimp [P] at hw; rw [hsub1] at hw
                  have : (d : ℤ) * β 0 - w 0 1 * σ 0 < (d : ℤ) * β 0 - D := by
                    dsimp [β]; linarith [hβ0_gt]
                  linarith [hp0_ub2]
              · exact (hij rfl).elim
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by linarith [hd_sub 2]⟩))))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxk, by linarith [hd_sub 3]⟩)))))))))))
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨hDc1, hsub1⟩ := hcs_D c 1 hxk
              have hw := hc_water i 1 hxk
              change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              rw [hsub1] at hw
              fin_cases i
              · dsimp [P] at hw; simp; linarith [hp0_ub2]
              · exact (hij rfl).elim
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDc1, by linarith⟩)))))))
              · simp
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDc1, by linarith⟩)))))))))))
          · -- j = 2
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨_, hsub2⟩ := hcs_D c 2 hxk
              have hw := hc_water i 2 hxk
              change P 2 + ((c 2 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              dsimp [P] at hw; rw [hsub2] at hw
              fin_cases i
              · simp at hw ⊢; linarith [hp0_ub1]
              · simp at hw ⊢
                have : 0 ≤ α 1 + (d : ℤ) * β 1 := add_nonneg (le_of_lt (hα_pos 1))
                  (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 1)))
                dsimp [p1] at hw; linarith
              · exact (hij rfl).elim
              · simp at hw ⊢; linarith
          · -- j = 3
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨_, hsub3⟩ := hcs_D c 3 hxk
              have hw := hc_water i 3 hxk
              change P 3 + ((c 3 - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              dsimp [P] at hw; rw [hsub3] at hw
              fin_cases i
              · simp at hw ⊢; linarith [hp0_ub1]
              · simp at hw ⊢
                have : 0 ≤ α 1 + (d : ℤ) * β 1 := add_nonneg (le_of_lt (hα_pos 1))
                  (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 1)))
                dsimp [p1] at hw; linarith
              · simp at hw ⊢; linarith
              · exact (hij rfl).elim

/-- **Fixed-`s₀` Forced-`B` Priority Water-Filling Dichotomy**:
For fixed `s₀_in ∈ {2, 3}` (`bp = 5 - s₀_in`) and `d₃ ≤ d₂ ≤ d₁`, `1 ≤ d₂`, `d₁ + d₂ + d₃ = M₁`,
runs priority water-filling on `P bp = d₃ * β bp`, `P s₀ = P bp + α s₀ - d₃ * β s₀`,
`P 1 = imin (imin (P bp + (d₂ - d₃) * β 1) (P s₀ + d₂ * β 1 - α 1))
  (P s₀ + d₁ * β 0 - α 0 - (d₁ - d₂) * β 1)`, `P 0 = P 1 + (d₁ - d₂) * β 1`. -/
theorem exists_forcedB_at
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (s₀_in : Fin 4) (hs0_in : s₀_in = 2 ∨ s₀_in = 3)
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
    (∃ (bp : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      bp = (if s₀_in = 2 then 3 else 2) ∧
      P bp = (d₃ : ℤ) * β bp ∧
      P s₀_in = P bp + α s₀_in - (d₃ : ℤ) * β s₀_in ∧
      P 1 = imin (imin (P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1) (P s₀_in + (d₂ : ℤ) * β 1 - α 1))
        (P s₀_in + (d₁ : ℤ) * β 0 - α 0 - ((d₁ : ℤ) - (d₂ : ℤ)) * β 1) ∧
      P 0 = P 1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ∧
      WFZ D (P 0) (P 1) (P 2) (P 3)
        ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) ((M₂ : ℤ) * D) ∧
      (∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∨ (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3)) →
        α j < α i → D ≤ (c j : ℤ) * D →
        P j + (c j : ℤ) * D - D < P i + (c i : ℤ) * D) ∧
      (((d₃ : ℤ) * β bp + (c bp : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β bp + (c 0 : ℤ) * D) ∨
       ((d₃ : ℤ) * β bp + (c bp : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β bp + (c 1 : ℤ) * D) ∨
       (α s₀_in + (c s₀_in : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in + (c 0 : ℤ) * D) ∨
       (α s₀_in + (c s₀_in : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β s₀_in + (c 1 : ℤ) * D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ α 0 < D ∧ (d₁ : ℤ) * β 0 + (c 0 : ℤ) * D < (c s₀_in : ℤ) * D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ α 1 < D ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < (c s₀_in : ℤ) * D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ (d₃ : ℤ) * β bp + (c bp : ℤ) * D < α bp + (c s₀_in : ℤ) * D - D) ∨
       (D ≤ (c s₀_in : ℤ) * D ∧ α bp < D ∧ (d₃ : ℤ) * β bp + (c bp : ℤ) * D < (c s₀_in : ℤ) * D) ∨
       ((c 0 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 1) ∨
       (1 ≤ d₃ ∧ α s₀_in + (c s₀_in : ℤ) * D < ((d₃ - 1 : ℕ) : ℤ) * β s₀_in + (c bp : ℤ) * D))) := by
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
  let s₀ : Fin 4 := if s₀_in = 2 then 2 else 3
  let bp : Fin 4 := if s₀ = 2 then 3 else 2
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hs0_B : s₀ = 2 ∨ s₀ = 3 := by rw [hs0_eq]; exact hs0_in
  have hs0_bp_pair : (s₀ = 2 ∧ bp = 3) ∨ (s₀ = 3 ∧ bp = 2) := by
    rcases hs0_B with hs | hs
    · left; exact ⟨hs, by dsimp [bp]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [bp]; rw [hs]; decide⟩
  have hbp_eq : bp = (if s₀_in = 2 then 3 else 2) := by dsimp [bp]; rw [hs0_eq]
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
      · right; constructor <;> [rcases hi with rfl | rfl; rcases hj with rfl | rfl] <;> exact le_of_lt ‹_›
      · left; constructor <;> [rcases hi with rfl | rfl; rcases hj with rfl | rfl] <;> assumption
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
    refine ⟨bp, P, c, hbp_eq, hPbp, ?_, ?_, ?_, hwf, halpha_tie, ?_⟩
    · rw [← hs0_eq, hPs0, hPbp]
    · rw [← hs0_eq, hP1, hPbp, hPs0]
    · rw [hP0, hP1]
    · rw [← hs0_eq]
      by_contra hno_obs
      apply hefx
      intro i j k hxk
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
      by_cases hij : i = j
      · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
      calc (typeVal (w i) (x j) - w i k) * σ i
          = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
        _ ≤ typeVal (w i) (x i) * σ i := by
          rw [hx_sc i j, hx_sc i i]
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
                dsimp [β]; have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
                rw [this]; ring
              rcases hcov i with rfl | rfl | rfl | rfl
              · exact (hij rfl).elim
              · simp
                rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
                · simp [hc00]
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hc00], by linarith [hd1_sub]⟩)))))))))
                · have ⟨_, hsub0⟩ := hcs_D 0 hc0p
                  have hw := hc_water 1 0 hc0p
                  change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                  rw [hsub0, hP0, hP1] at hw; dsimp [p0] at hw
                  have : (d₁ : ℤ) * β 1 - w 1 1 * σ 1 < (d₁ : ℤ) * β 1 - D := by
                    dsimp [β]; linarith [hβ1_gt]
                  linarith
              · simp [h0_s0.symm, h1_s0.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub]))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inl (by linarith [hd1_sub]))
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
                exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβs0_lt]))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inl (by linarith [hd1_sub, hβbp_lt]))
          · -- j = 1
            dsimp [x] at hxk; simp at hxk ⊢
            fin_cases k
            · simp at hxk
            · simp at hxk ⊢
              have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
                dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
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
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub])))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inl (by linarith [hd2_sub])))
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
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβs0_lt])))))
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inl (by linarith [hd2_sub, hβbp_lt])))
          · -- j = s₀
            have hns0 : s₀ ≠ 0 := h0_s0.symm
            have hns1 : s₀ ≠ 1 := h1_s0.symm
            simp only [hns0, hns1, ↓reduceIte]
            dsimp [x] at hxk; simp [h0_s0.symm, h1_s0.symm] at hxk
            fin_cases k
            · simp at hxk ⊢
              have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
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
                    exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha0, by linarith⟩)))))
                  · linarith [hP0_s0]
                · simp
                  by_cases ha1 : α 1 < D
                  · by_contra hlt; push Not at hlt
                    exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, ha1, by linarith⟩))))))
                  · linarith [hP1_s0]
                · exact (hij rfl).elim
                · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                  by_cases habp : α bp < D
                  · by_contra hlt; push Not at hlt
                    exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, habp, by linarith⟩))))))))
                  · by_contra hlt; push Not at hlt
                    exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))))))
            · simp at hxk
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨hDs0, hsub0⟩ := hcs_D s₀ hxk
              have hw := hc_water i s₀ hxk
              change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              rw [hsub0] at hw
              rcases hcov i with rfl | rfl | rfl | rfl
              · simp; linarith [hP0_s0]
              · simp; linarith [hP1_s0]
              · exact (hij rfl).elim
              · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDs0, by linarith⟩)))))))
          · -- j = bp
            have hnb0 : bp ≠ 0 := h0_bp.symm
            have hnb1 : bp ≠ 1 := h1_bp.symm
            have hnbs : bp ≠ s₀ := hs0_bp.symm
            simp only [hnb0, hnb1, hnbs, ↓reduceIte]
            dsimp [x] at hxk; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm] at hxk
            fin_cases k
            · simp at hxk
            · simp at hxk ⊢
              have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
                dsimp [β]; have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
                rw [this]; ring
              rcases hcov i with rfl | rfl | rfl | rfl
              · simp
                rcases Nat.eq_zero_or_pos (c bp) with hcb0 | hcbp
                · simp [hcb0]
                  have hle : ((d₃ - 1 : ℕ) : ℤ) * β 0 ≤ (d₁ : ℤ) * β 0 :=
                    mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 0))
                  have hnn : 0 ≤ (c 0 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                  linarith [hd3_sub]
                · have ⟨_, hsub_bp⟩ := hcs_D bp hcbp
                  have hw := hc_water 0 bp hcbp
                  change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 0 + (c 0 : ℤ) * D at hw
                  rw [hsub_bp] at hw
                  have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                    mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
                  have : (d₃ : ℤ) * β 0 - w 0 1 * σ 0 < (d₃ : ℤ) * β 0 - D := by
                    dsimp [β]; linarith [hβ0_gt]
                  linarith [hP0_bp, hPbp]
              · simp
                rcases Nat.eq_zero_or_pos (c bp) with hcb0 | hcbp
                · simp [hcb0]
                  have hle : ((d₃ - 1 : ℕ) : ℤ) * β 1 ≤ (d₂ : ℤ) * β 1 :=
                    mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 1))
                  have hnn : 0 ≤ (c 1 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                  linarith [hd3_sub]
                · have ⟨_, hsub_bp⟩ := hcs_D bp hcbp
                  have hw := hc_water 1 bp hcbp
                  change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P 1 + (c 1 : ℤ) * D at hw
                  rw [hsub_bp] at hw
                  have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 1 :=
                    mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ1_gt)) (Nat.cast_nonneg _)
                  have : (d₃ : ℤ) * β 1 - w 1 1 * σ 1 < (d₃ : ℤ) * β 1 - D := by
                    dsimp [β]; linarith [hβ1_gt]
                  linarith [hP1_bp, hPbp]
              · simp [h0_s0.symm, h1_s0.symm]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxk, by linarith [hd3_sub]⟩)))))))))
              · exact (hij rfl).elim
            · simp at hxk ⊢
              rw [hσD i]
              have ⟨_, hsub_bp⟩ := hcs_D bp hxk
              have hw := hc_water i bp hxk
              change P bp + ((c bp - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D at hw
              rw [hsub_bp] at hw
              rcases hcov i with rfl | rfl | rfl | rfl
              · simp
                have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                  mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
                linarith [hP0_bp, hPbp]
              · simp
                have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 1 :=
                  mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ1_gt)) (Nat.cast_nonneg _)
                linarith [hP1_bp, hPbp]
              · simp [h0_s0.symm, h1_s0.symm]
                rw [hPs0, hPbp] at hw; dsimp [ps0, pbp] at hw; linarith
              · exact (hij rfl).elim

/-- **Companion `bp → s₀` `+1` Type-2 Shift Lemma for Fixed-`s₀` Forced-`B`**:
Given the water-filling output `(P, c)` of `exists_forcedB_at`, either `c bp = 0`, shifting one
type-2 item from `bp` to `s₀` yields a complete `IsTypeCountEFX0` allocation, or one of the
shifted `D`-scaled linear obstructions holds. -/
theorem exists_forcedB_shift_bp_to_s0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    {M₁ M₂ d₁ d₂ d₃ : ℕ}
    (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd2_pos : 1 ≤ d₂)
    (hd_sum : d₁ + d₂ + d₃ = M₁)
    {s₀_in bp_in : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_in : s₀_in = 2 ∨ s₀_in = 3) (hbp_in : bp_in = if s₀_in = 2 then 3 else 2)
    (hPbp_in : P bp_in = (d₃ : ℤ) * (w bp_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bp_in, w l 2)))
    (hPs0_in : P s₀_in = P bp_in +
      w s₀_in 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2) -
      (d₃ : ℤ) * (w s₀_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2)))
    (hP1_in : P 1 = imin
      (imin (P bp_in + ((d₂ : ℤ) - (d₃ : ℤ)) * (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)))
        (P s₀_in + (d₂ : ℤ) * (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)) -
          w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)))
      (P s₀_in + (d₁ : ℤ) * (w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)) -
        w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) -
        ((d₁ : ℤ) - (d₂ : ℤ)) * (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2))))
    (hP0_in : P 0 = P 1 + ((d₁ : ℤ) - (d₂ : ℤ)) *
      (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)))
    (hwf : WFZ (∏ l : Fin 4, w l 2) (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 1 : ℤ) * (∏ l : Fin 4, w l 2))
      ((c 2 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 3 : ℤ) * (∏ l : Fin 4, w l 2))
      ((M₂ : ℤ) * (∏ l : Fin 4, w l 2))) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (((c bp_in : ℤ) * D = 0) ∨
     ((d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D - D < ((d₁ - 1 : ℕ) : ℤ) * β bp_in + (c 0 : ℤ) * D) ∨
     ((d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D - D < ((d₂ - 1 : ℕ) : ℤ) * β bp_in + (c 1 : ℤ) * D) ∨
     (α s₀_in + (c s₀_in : ℤ) * D + D < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in + (c 0 : ℤ) * D) ∨
     (α s₀_in + (c s₀_in : ℤ) * D + D < ((d₂ - 1 : ℕ) : ℤ) * β s₀_in + (c 1 : ℤ) * D) ∨
     ((d₁ : ℤ) * β 0 + (c 0 : ℤ) * D < α 0 + (c s₀_in : ℤ) * D) ∨
     (α 0 < D ∧ (d₁ : ℤ) * β 0 + (c 0 : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < α 1 + (c s₀_in : ℤ) * D) ∨
     (α 1 < D ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D - D < α bp_in + (c s₀_in : ℤ) * D) ∨
     (α bp_in < D ∧ (d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D - D < (c s₀_in : ℤ) * D + D) ∨
     ((c 0 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 1) ∨
     (1 ≤ d₃ ∧ α s₀_in + (c s₀_in : ℤ) * D + D < ((d₃ - 1 : ℕ) : ℤ) * β s₀_in + (c bp_in : ℤ) * D - D)) := by
  intro σ D α β
  rcases Nat.eq_zero_or_pos (c bp_in) with hcb0 | hcbp_in
  · exact Or.inr (Or.inl (by simp [hcb0]))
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
  let s₀ : Fin 4 := if s₀_in = 2 then 2 else 3
  let bp : Fin 4 := if s₀ = 2 then 3 else 2
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hbp_eq : bp = bp_in := by dsimp [bp]; rw [hs0_eq, hbp_in]
  have hs0_B : s₀ = 2 ∨ s₀ = 3 := by rw [hs0_eq]; exact hs0_in
  have hs0_bp_pair : (s₀ = 2 ∧ bp = 3) ∨ (s₀ = 3 ∧ bp = 2) := by
    rcases hs0_B with hs | hs
    · left; exact ⟨hs, by dsimp [bp]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [bp]; rw [hs]; decide⟩
  have hβs0_lt : β s₀ < D := by rcases hs0_B with h | h <;> rw [h] <;> assumption
  have hβbp_lt : β bp < D := by
    rcases hs0_bp_pair with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> assumption
  have hdisj : (0 : Fin 4) ≠ s₀ ∧ (0 : Fin 4) ≠ bp ∧ (1 : Fin 4) ≠ s₀ ∧ (1 : Fin 4) ≠ bp ∧ s₀ ≠ bp := by
    rcases hs0_B with h | h <;> (dsimp [bp]; rw [h]; decide)
  rcases hdisj with ⟨h0_s0, h0_bp, h1_s0, h1_bp, hs0_bp⟩
  have hcbp : 1 ≤ c bp := by rw [hbp_eq]; exact hcbp_in
  have hPbp : P bp = (d₃ : ℤ) * β bp := by rw [hbp_eq]; exact hPbp_in
  have hPs0 : P s₀ = P bp + α s₀ - (d₃ : ℤ) * β s₀ := by rw [hs0_eq, hbp_eq]; exact hPs0_in
  have hP1 : P 1 = imin (imin (P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1) (P s₀ + (d₂ : ℤ) * β 1 - α 1))
      (P s₀ + (d₁ : ℤ) * β 0 - α 0 - ((d₁ : ℤ) - (d₂ : ℤ)) * β 1) := by
    rw [hs0_eq, hbp_eq]; exact hP1_in
  have hP0 : P 0 = P 1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 := hP0_in
  have hc_sum4 : c 0 + c 1 + c 2 + c 3 = M₂ := by
    have hsumD : (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D = (M₂ : ℤ) * D :=
      hwf.2.2.2.2.1
    have hmul : ((c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ)) * D = (M₂ : ℤ) * D := by linarith
    have : (c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ) = (M₂ : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hD_pos) hmul
    omega
  let c' : Fin 4 → ℕ := fun j =>
    if j = s₀ then c s₀ + 1 else if j = bp then c bp - 1 else c j
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    (if j = 0 then (if k = 1 then d₁ else 0)
     else if j = 1 then (if k = 1 then d₂ else 0)
     else if j = s₀ then (if k = 0 then 1 else 0)
     else (if k = 1 then d₃ else 0)) + (if k = 2 then c' j else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    rw [Fin.sum_univ_four]
    rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩ <;>
      (dsimp [x, c']; rw [hb] at hcbp; rw [hs, hb]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    rw [← hs0_eq, ← hbp_eq]
    by_contra hno_obs
    apply hefx
    intro i j k hxk
    have hP1_bp : P 1 ≤ P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1 := by
      rw [hP1]; exact le_trans (eq_min_le1_z rfl) (eq_min_le1_z rfl)
    have hP0_bp : P 0 ≤ P bp + ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 := by
      have h12 : ((d₁ : ℤ) - (d₃ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 :=
        mul_le_mul_of_nonneg_left hβ10 (by omega)
      rw [hP0]; linarith [hP1_bp]
    have hwf0 : D ≤ (c 0 : ℤ) * D →
        P 0 + (c 0 : ℤ) * D - D ≤ P 1 + (c 1 : ℤ) * D := fun h => by
      rcases wfz_c0_or hwf with h0 | ⟨_, h01, _, _⟩
      · exfalso; linarith
      · exact h01
    have hwf1 : D ≤ (c 1 : ℤ) * D →
        P 1 + (c 1 : ℤ) * D - D ≤ P 0 + (c 0 : ℤ) * D := fun h => by
      rcases wfz_c1_or hwf with h0 | ⟨_, h10, _, _⟩
      · exfalso; linarith
      · exact h10
    have hDbp : D ≤ (c bp : ℤ) * D := by
      have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c bp : ℤ)) (le_of_lt hD_pos); linarith
    have hwfbp : P bp + (c bp : ℤ) * D - D ≤ P 0 + (c 0 : ℤ) * D ∧
        P bp + (c bp : ℤ) * D - D ≤ P 1 + (c 1 : ℤ) * D ∧
        P bp + (c bp : ℤ) * D - D ≤ P s₀ + (c s₀ : ℤ) * D := by
      rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩
      · rw [hb] at hDbp; rw [hs, hb]
        rcases wfz_c3_or hwf with h0 | ⟨_, h30, h31, h32⟩
        · exfalso; linarith
        · exact ⟨h30, h31, h32⟩
      · rw [hb] at hDbp; rw [hs, hb]
        rcases wfz_c2_or hwf with h0 | ⟨_, h20, h21, h23⟩
        · exfalso; linarith
        · exact ⟨h20, h21, h23⟩
    have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D + D := by
      dsimp [c']; simp; ring
    have hc'bp : (c' bp : ℤ) * D = (c bp : ℤ) * D - D := by
      dsimp [c']; simp [hs0_bp.symm]
      have : ((c bp - 1 : ℕ) : ℤ) = (c bp : ℤ) - 1 := by omega
      rw [this]; ring
    have hc'0 : (c' 0 : ℤ) * D = (c 0 : ℤ) * D := by dsimp [c']; simp [h0_s0, h0_bp]
    have hc'1 : (c' 1 : ℤ) * D = (c 1 : ℤ) * D := by dsimp [c']; simp [h1_s0, h1_bp]
    have hcov : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = s₀ ∨ u = bp := by
      intro u
      rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩ <;> (rw [hs, hb]; fin_cases u <;> simp)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        (if v = 0 then (d₁ : ℤ) * β u
         else if v = 1 then (d₂ : ℤ) * β u
         else if v = s₀ then α u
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
      · dsimp [x]; simp
      · dsimp [x]; simp [h0_s0.symm, h1_s0.symm]
      · dsimp [x]; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
    suffices hsc : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hsc (hσ_pos i)
    by_cases hij : i = j
    · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
    calc (typeVal (w i) (x j) - w i k) * σ i
        = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
      _ ≤ typeVal (w i) (x i) * σ i := by
        rw [hx_sc i j, hx_sc i i]
        have hd1_pos : 1 ≤ d₁ := by omega
        rcases hcov j with rfl | rfl | rfl | rfl
        · -- j = 0
          simp only [↓reduceIte, hc'0]
          dsimp [x, c'] at hxk; simp [h0_s0, h0_bp] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hc'1]
              rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
              · simp [hc00]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hc00], by linarith [hd1_sub]⟩))))))))))))
              · have hD0 : D ≤ (c 0 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 0 : ℤ)) (le_of_lt hD_pos); linarith
                have hw := hwf0 hD0
                have : (d₁ : ℤ) * β 1 - w 1 1 * σ 1 < (d₁ : ℤ) * β 1 - D := by
                  dsimp [β]; linarith [hβ1_gt]
                linarith [hP0]
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub])))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub])))
          · simp at hxk ⊢
            rw [hσD i]
            have hD0 : D ≤ (c 0 : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 0 : ℤ)) (le_of_lt hD_pos); linarith
            have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
              have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hc'1]; linarith [hwf0 hD0, hP0]
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβs0_lt])))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub, hβbp_lt])))
        · -- j = 1
          simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, hc'1]
          dsimp [x, c'] at hxk; simp [h1_s0, h1_bp] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1p
              · simp [hc10]
                have hle : ((d₂ - 1 : ℕ) : ℤ) * β 0 ≤ (d₁ : ℤ) * β 0 :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 0))
                have hnn : 0 ≤ (c 0 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                linarith [hd2_sub]
              · have hD1 : D ≤ (c 1 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 1 : ℤ)) (le_of_lt hD_pos); linarith
                have hw := hwf1 hD1
                have h10 : ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 :=
                  mul_le_mul_of_nonneg_left hβ10 (by omega)
                have : (d₂ : ℤ) * β 0 - w 0 1 * σ 0 < (d₂ : ℤ) * β 0 - D := by
                  dsimp [β]; linarith [hβ0_gt]
                linarith [hP0]
            · exact (hij rfl).elim
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub]))))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub]))))
          · simp at hxk ⊢
            rw [hσD i]
            have hD1 : D ≤ (c 1 : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 1 : ℤ)) (le_of_lt hD_pos); linarith
            have hd2_sub : ((d₂ - 1 : ℕ) : ℤ) * β i = (d₂ : ℤ) * β i - β i := by
              have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              have h10 : ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 :=
                mul_le_mul_of_nonneg_left hβ10 (by omega)
              linarith [hwf1 hD1, hP0]
            · exact (hij rfl).elim
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβs0_lt]))))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβbp_lt]))))
        · -- j = s₀
          have hns0 : s₀ ≠ 0 := h0_s0.symm
          have hns1 : s₀ ≠ 1 := h1_s0.symm
          simp only [hns0, hns1, ↓reduceIte, hc's0]
          dsimp [x, c'] at hxk; simp [h0_s0.symm, h1_s0.symm] at hxk
          fin_cases k
          · simp at hxk ⊢
            have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              by_cases ha0 : α 0 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, by linarith⟩)))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hc'1]
              by_cases ha1 : α 1 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, by linarith⟩)))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
            · exact (hij rfl).elim
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_cases habp : α bp < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨habp, by linarith⟩)))))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
          · simp at hxk
          · simp at hxk ⊢
            rw [hσD i]
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hc'1]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
            · exact (hij rfl).elim
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
        · -- j = bp
          have hnb0 : bp ≠ 0 := h0_bp.symm
          have hnb1 : bp ≠ 1 := h1_bp.symm
          have hnbs : bp ≠ s₀ := hs0_bp.symm
          simp only [hnb0, hnb1, hnbs, ↓reduceIte, hc'bp]
          dsimp [x, c'] at hxk; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
              have : (d₃ : ℤ) * β 0 - w 0 1 * σ 0 < (d₃ : ℤ) * β 0 - D := by
                dsimp [β]; linarith [hβ0_gt]
              linarith [hwfbp.1, hP0_bp, hPbp, hD_pos]
            · simp [hc'1]
              have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ1_gt)) (Nat.cast_nonneg _)
              have : (d₃ : ℤ) * β 1 - w 1 1 * σ 1 < (d₃ : ℤ) * β 1 - D := by
                dsimp [β]; linarith [hβ1_gt]
              linarith [hwfbp.2.1, hP1_bp, hPbp, hD_pos]
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxk, by linarith [hd3_sub]⟩))))))))))))
            · exact (hij rfl).elim
          · simp at hxk ⊢
            rw [hσD i]
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
              linarith [hwfbp.1, hP0_bp, hPbp, hD_pos]
            · simp [hc'1]
              have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ1_gt)) (Nat.cast_nonneg _)
              linarith [hwfbp.2.1, hP1_bp, hPbp, hD_pos]
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              linarith [hwfbp.2.2, hPs0, hPbp, hD_pos]
            · exact (hij rfl).elim

/-- **Companion `1 → s₀` `+1` Type-2 Shift Lemma for Fixed-`s₀` Forced-`B`**:
Given the water-filling output `(P, c)` of `exists_forcedB_at`, either `c 1 = 0`, shifting one
type-2 item from `1` to `s₀` yields a complete `IsTypeCountEFX0` allocation, or one of the
shifted `D`-scaled linear obstructions holds. -/
theorem exists_forcedB_shift_one_to_s0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    {M₁ M₂ d₁ d₂ d₃ : ℕ}
    (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd2_pos : 1 ≤ d₂)
    (hd_sum : d₁ + d₂ + d₃ = M₁)
    {s₀_in bp_in : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_in : s₀_in = 2 ∨ s₀_in = 3) (hbp_in : bp_in = if s₀_in = 2 then 3 else 2)
    (hPbp_in : P bp_in = (d₃ : ℤ) * (w bp_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bp_in, w l 2)))
    (_hPs0_in : P s₀_in = P bp_in +
      w s₀_in 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2) -
      (d₃ : ℤ) * (w s₀_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2)))
    (hP1_in : P 1 = imin
      (imin (P bp_in + ((d₂ : ℤ) - (d₃ : ℤ)) * (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)))
        (P s₀_in + (d₂ : ℤ) * (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)) -
          w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)))
      (P s₀_in + (d₁ : ℤ) * (w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)) -
        w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) -
        ((d₁ : ℤ) - (d₂ : ℤ)) * (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2))))
    (hP0_in : P 0 = P 1 + ((d₁ : ℤ) - (d₂ : ℤ)) *
      (w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2)))
    (hwf : WFZ (∏ l : Fin 4, w l 2) (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 1 : ℤ) * (∏ l : Fin 4, w l 2))
      ((c 2 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 3 : ℤ) * (∏ l : Fin 4, w l 2))
      ((M₂ : ℤ) * (∏ l : Fin 4, w l 2))) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (((c 1 : ℤ) * D = 0) ∨
     ((d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β bp_in + (c 0 : ℤ) * D) ∨
     ((d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D < ((d₂ - 1 : ℕ) : ℤ) * β bp_in + (c 1 : ℤ) * D - D) ∨
     (α s₀_in + (c s₀_in : ℤ) * D + D < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in + (c 0 : ℤ) * D) ∨
     (α s₀_in + (c s₀_in : ℤ) * D + D < ((d₂ - 1 : ℕ) : ℤ) * β s₀_in + (c 1 : ℤ) * D - D) ∨
     ((d₁ : ℤ) * β 0 + (c 0 : ℤ) * D < α 0 + (c s₀_in : ℤ) * D) ∨
     (α 0 < D ∧ (d₁ : ℤ) * β 0 + (c 0 : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₂ : ℤ) * β 1 + (c 1 : ℤ) * D - D < α 1 + (c s₀_in : ℤ) * D) ∨
     (α 1 < D ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D - D < (c s₀_in : ℤ) * D + D) ∨
     ((d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D < α bp_in + (c s₀_in : ℤ) * D) ∨
     (α bp_in < D ∧ (d₃ : ℤ) * β bp_in + (c bp_in : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((c 0 : ℤ) * D = 0 ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D - D < ((d₁ - 1 : ℕ) : ℤ) * β 1) ∨
     (D ≤ (c 0 : ℤ) * D ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < (d₁ : ℤ) * β 1 + (c 0 : ℤ) * D) ∨
     (D ≤ (c bp_in : ℤ) * D ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D < (d₃ : ℤ) * β 1 + (c bp_in : ℤ) * D) ∨
     (1 ≤ d₃ ∧ α s₀_in + (c s₀_in : ℤ) * D + D < ((d₃ - 1 : ℕ) : ℤ) * β s₀_in + (c bp_in : ℤ) * D) ∨
     (1 ≤ d₃ ∧ (d₂ : ℤ) * β 1 + (c 1 : ℤ) * D - D < ((d₃ - 1 : ℕ) : ℤ) * β 1 + (c bp_in : ℤ) * D)) := by
  intro σ D α β
  rcases Nat.eq_zero_or_pos (c 1) with hc10 | hc1_pos
  · exact Or.inr (Or.inl (by simp [hc10]))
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
  let s₀ : Fin 4 := if s₀_in = 2 then 2 else 3
  let bp : Fin 4 := if s₀ = 2 then 3 else 2
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hbp_eq : bp = bp_in := by dsimp [bp]; rw [hs0_eq, hbp_in]
  have hs0_B : s₀ = 2 ∨ s₀ = 3 := by rw [hs0_eq]; exact hs0_in
  have hs0_bp_pair : (s₀ = 2 ∧ bp = 3) ∨ (s₀ = 3 ∧ bp = 2) := by
    rcases hs0_B with hs | hs
    · left; exact ⟨hs, by dsimp [bp]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [bp]; rw [hs]; decide⟩
  have hβs0_lt : β s₀ < D := by rcases hs0_B with h | h <;> rw [h] <;> assumption
  have hβbp_lt : β bp < D := by
    rcases hs0_bp_pair with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rw [hb] <;> assumption
  have hdisj : (0 : Fin 4) ≠ s₀ ∧ (0 : Fin 4) ≠ bp ∧ (1 : Fin 4) ≠ s₀ ∧ (1 : Fin 4) ≠ bp ∧ s₀ ≠ bp := by
    rcases hs0_B with h | h <;> (dsimp [bp]; rw [h]; decide)
  rcases hdisj with ⟨h0_s0, h0_bp, h1_s0, h1_bp, hs0_bp⟩
  have hPbp : P bp = (d₃ : ℤ) * β bp := by rw [hbp_eq]; exact hPbp_in
  have hP1 : P 1 = imin (imin (P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1) (P s₀ + (d₂ : ℤ) * β 1 - α 1))
      (P s₀ + (d₁ : ℤ) * β 0 - α 0 - ((d₁ : ℤ) - (d₂ : ℤ)) * β 1) := by
    rw [hs0_eq, hbp_eq]; exact hP1_in
  have hP0 : P 0 = P 1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 := hP0_in
  have hc_sum4 : c 0 + c 1 + c 2 + c 3 = M₂ := by
    have hsumD : (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D = (M₂ : ℤ) * D :=
      hwf.2.2.2.2.1
    have hmul : ((c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ)) * D = (M₂ : ℤ) * D := by linarith
    have : (c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ) = (M₂ : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hD_pos) hmul
    omega
  let c' : Fin 4 → ℕ := fun j =>
    if j = s₀ then c s₀ + 1 else if j = 1 then c 1 - 1 else c j
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    (if j = 0 then (if k = 1 then d₁ else 0)
     else if j = 1 then (if k = 1 then d₂ else 0)
     else if j = s₀ then (if k = 0 then 1 else 0)
     else (if k = 1 then d₃ else 0)) + (if k = 2 then c' j else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    rw [Fin.sum_univ_four]
    rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩ <;>
      (dsimp [x, c']; rw [hs]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    rw [← hs0_eq, ← hbp_eq]
    by_contra hno_obs
    apply hefx
    intro i j k hxk
    have hP1_bp : P 1 ≤ P bp + ((d₂ : ℤ) - (d₃ : ℤ)) * β 1 := by
      rw [hP1]; exact le_trans (eq_min_le1_z rfl) (eq_min_le1_z rfl)
    have hP0_bp : P 0 ≤ P bp + ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 := by
      have h12 : ((d₁ : ℤ) - (d₃ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₃ : ℤ)) * β 0 :=
        mul_le_mul_of_nonneg_left hβ10 (by omega)
      rw [hP0]; linarith [hP1_bp]
    have hD1 : D ≤ (c 1 : ℤ) * D := by
      have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 1 : ℤ)) (le_of_lt hD_pos); linarith
    have hwf1_0 : P 1 + (c 1 : ℤ) * D - D ≤ P 0 + (c 0 : ℤ) * D := by
      rcases wfz_c1_or hwf with h0 | ⟨_, h10, _, _⟩
      · exfalso; linarith
      · exact h10
    have hwfbp_0 : D ≤ (c bp : ℤ) * D → P bp + (c bp : ℤ) * D - D ≤ P 0 + (c 0 : ℤ) * D := fun hDbp => by
      rcases hs0_bp_pair with ⟨_, hb⟩ | ⟨_, hb⟩
      · rw [hb] at hDbp ⊢
        rcases wfz_c3_or hwf with h0 | ⟨_, h30, _, _⟩
        · exfalso; linarith
        · exact h30
      · rw [hb] at hDbp ⊢
        rcases wfz_c2_or hwf with h0 | ⟨_, h20, _, _⟩
        · exfalso; linarith
        · exact h20
    have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D + D := by dsimp [c']; simp; ring
    have hc'1 : (c' 1 : ℤ) * D = (c 1 : ℤ) * D - D := by
      dsimp [c']; simp [h1_s0]
      have : ((c 1 - 1 : ℕ) : ℤ) = (c 1 : ℤ) - 1 := by omega
      rw [this]; ring
    have hc'0 : (c' 0 : ℤ) * D = (c 0 : ℤ) * D := by dsimp [c']; simp [h0_s0]
    have hc'bp : (c' bp : ℤ) * D = (c bp : ℤ) * D := by dsimp [c']; simp [hs0_bp.symm, h1_bp.symm]
    have hcov : ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = s₀ ∨ u = bp := by
      intro u
      rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩ <;> (rw [hs, hb]; fin_cases u <;> simp)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        (if v = 0 then (d₁ : ℤ) * β u
         else if v = 1 then (d₂ : ℤ) * β u
         else if v = s₀ then α u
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
      · dsimp [x]; simp
      · dsimp [x]; simp [h0_s0.symm, h1_s0.symm]
      · dsimp [x]; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm]
    suffices hsc : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hsc (hσ_pos i)
    by_cases hij : i = j
    · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
    calc (typeVal (w i) (x j) - w i k) * σ i
        = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
      _ ≤ typeVal (w i) (x i) * σ i := by
        rw [hx_sc i j, hx_sc i i]
        have hd1_pos : 1 ≤ d₁ := by omega
        rcases hcov j with rfl | rfl | rfl | rfl
        · -- j = 0
          simp only [↓reduceIte, hc'0]
          dsimp [x, c'] at hxk; simp [h0_s0] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hc'1]
              rcases Nat.eq_zero_or_pos (c 0) with hc00 | hc0p
              · simp [hc00]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hc00], by linarith [hd1_sub]⟩))))))))))))
              · have hD0 : D ≤ (c 0 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 0 : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₁ : ℤ) * β 1 - w 1 1 * σ 1 < (d₁ : ℤ) * β 1 - D := by
                  dsimp [β]; linarith [hβ1_gt]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hD0, by linarith⟩)))))))))))))
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub])))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub])))
          · simp at hxk ⊢
            rw [hσD i]
            have hD0 : D ≤ (c 0 : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 0 : ℤ)) (le_of_lt hD_pos); linarith
            have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
              have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hc'1]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hD0, by linarith⟩)))))))))))))
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβs0_lt])))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inl (by linarith [hd1_sub, hβbp_lt])))
        · -- j = 1
          simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, hc'1]
          dsimp [x, c'] at hxk; simp [h1_s0] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              have h10 : ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 :=
                mul_le_mul_of_nonneg_left hβ10 (by omega)
              have : (d₂ : ℤ) * β 0 - w 0 1 * σ 0 < (d₂ : ℤ) * β 0 - D := by
                dsimp [β]; linarith [hβ0_gt]
              linarith [hwf1_0, hP0, hD_pos]
            · exact (hij rfl).elim
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub]))))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub]))))
          · simp at hxk ⊢
            rw [hσD i]
            have hd2_sub : ((d₂ - 1 : ℕ) : ℤ) * β i = (d₂ : ℤ) * β i - β i := by
              have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              have h10 : ((d₁ : ℤ) - (d₂ : ℤ)) * β 1 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β 0 :=
                mul_le_mul_of_nonneg_left hβ10 (by omega)
              linarith [hwf1_0, hP0, hD_pos]
            · exact (hij rfl).elim
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβs0_lt]))))))
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inl (by linarith [hd2_sub, hβbp_lt]))))
        · -- j = s₀
          have hns0 : s₀ ≠ 0 := h0_s0.symm
          have hns1 : s₀ ≠ 1 := h1_s0.symm
          simp only [hns0, hns1, ↓reduceIte, hc's0]
          dsimp [x, c'] at hxk; simp [h0_s0.symm, h1_s0.symm] at hxk
          fin_cases k
          · simp at hxk ⊢
            have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              by_cases ha0 : α 0 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, by linarith⟩)))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hc'1]
              by_cases ha1 : α 1 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, by linarith⟩)))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
            · exact (hij rfl).elim
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_cases habp : α bp < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨habp, by linarith⟩)))))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
          · simp at hxk
          · simp at hxk ⊢
            rw [hσD i]
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hc'1]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
            · exact (hij rfl).elim
            · simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm, hc'bp]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))))
        · -- j = bp
          have hnb0 : bp ≠ 0 := h0_bp.symm
          have hnb1 : bp ≠ 1 := h1_bp.symm
          have hnbs : bp ≠ s₀ := hs0_bp.symm
          simp only [hnb0, hnb1, hnbs, ↓reduceIte, hc'bp]
          dsimp [x, c'] at hxk; simp [h0_bp.symm, h1_bp.symm, hs0_bp.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              rcases Nat.eq_zero_or_pos (c bp) with hcb0 | hcbp
              · simp [hcb0]
                have hle : ((d₃ - 1 : ℕ) : ℤ) * β 0 ≤ (d₁ : ℤ) * β 0 :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 0))
                have hnn : 0 ≤ (c 0 : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                linarith [hd3_sub]
              · have hDbp : D ≤ (c bp : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c bp : ℤ)) (le_of_lt hD_pos); linarith
                have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                  mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
                have : (d₃ : ℤ) * β 0 - w 0 1 * σ 0 < (d₃ : ℤ) * β 0 - D := by
                  dsimp [β]; linarith [hβ0_gt]
                linarith [hwfbp_0 hDbp, hP0_bp, hPbp]
            · simp [hc'1]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxk, by linarith [hd3_sub]⟩)))))))))))))))
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxk, by linarith [hd3_sub]⟩)))))))))))))))
            · exact (hij rfl).elim
          · simp at hxk ⊢
            rw [hσD i]
            have hDbp : D ≤ (c bp : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c bp : ℤ)) (le_of_lt hD_pos); linarith
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc'0]
              have h3b : (d₃ : ℤ) * β bp ≤ (d₃ : ℤ) * β 0 :=
                mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβbp_lt hβ0_gt)) (Nat.cast_nonneg _)
              linarith [hwfbp_0 hDbp, hP0_bp, hPbp]
            · simp [hc'1]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDbp, by linarith⟩))))))))))))))
            · simp [h0_s0.symm, h1_s0.symm, hc's0]
              have hwfbp_s0 : P bp + (c bp : ℤ) * D - D ≤ P s₀ + (c s₀ : ℤ) * D := by
                rcases hs0_bp_pair with ⟨hs, hb⟩ | ⟨hs, hb⟩
                · rw [hb] at hDbp; rw [hs, hb]
                  rcases wfz_c3_or hwf with h0 | ⟨_, _, _, h32⟩
                  · exfalso; linarith
                  · exact h32
                · rw [hb] at hDbp; rw [hs, hb]
                  rcases wfz_c2_or hwf with h0 | ⟨_, _, _, h23⟩
                  · exfalso; linarith
                  · exact h23
              have hPs0 : P s₀ = P bp + α s₀ - (d₃ : ℤ) * β s₀ := by rw [hs0_eq, hbp_eq]; exact _hPs0_in
              have h3s : 0 ≤ (d₃ : ℤ) * β s₀ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos s₀))
              linarith [hwfbp_s0, hPs0, hPbp, hD_pos]
            · exact (hij rfl).elim

/-- Water-filling balance for `P 2 = P 3`: `c 2` and `c 3` differ by at most `1`. -/
theorem forcedA_equal_d23_cm_cases
    {D P0 P1 P2 P3 M2D : ℤ} {c : Fin 4 → ℕ}
    (hD : 0 < D) (hP23 : P2 = P3)
    (hwf : WFZ D P0 P1 P2 P3 ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) M2D) :
    let cm : ℤ := imin ((c 2 : ℤ) * D) ((c 3 : ℤ) * D)
    cm ≤ (c 2 : ℤ) * D ∧ cm ≤ (c 3 : ℤ) * D ∧
    (((c 2 : ℤ) * D = (c 3 : ℤ) * D ∧ cm = (c 2 : ℤ) * D) ∨
     ((c 2 : ℤ) * D = (c 3 : ℤ) * D + D ∧ cm = (c 3 : ℤ) * D) ∨
     ((c 3 : ℤ) * D = (c 2 : ℤ) * D + D ∧ cm = (c 2 : ℤ) * D)) := by
  intro cm
  refine ⟨eq_min_le1_z rfl, eq_min_le2_z rfl, ?_⟩
  rcases lt_trichotomy (c 2) (c 3) with hlt | heq | hgt
  · right; right
    have hc3_pos : 1 ≤ c 3 := by omega
    have hD3 : D ≤ (c 3 : ℤ) * D := by
      have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD); linarith
    rcases wfz_c3_or hwf with h0 | ⟨_, _, _, h32⟩
    · exfalso; linarith
    · have hleD : ((c 3 : ℤ) - (c 2 : ℤ)) * D ≤ D := by linarith
      have hge1 : (1 : ℤ) * D ≤ ((c 3 : ℤ) - (c 2 : ℤ)) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
      have heq1 : ((c 3 : ℤ) - (c 2 : ℤ)) * D = D := by linarith
      have hc23 : (c 2 : ℤ) * D ≤ (c 3 : ℤ) * D := by linarith
      exact ⟨by linarith, by dsimp [cm, imin]; simp [hc23]⟩
  · left
    dsimp [cm, imin]; rw [heq]; simp
  · right; left
    have hc2_pos : 1 ≤ c 2 := by omega
    have hD2 : D ≤ (c 2 : ℤ) * D := by
      have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD); linarith
    rcases wfz_c2_or hwf with h0 | ⟨_, _, _, h23⟩
    · exfalso; linarith
    · have hleD : ((c 2 : ℤ) - (c 3 : ℤ)) * D ≤ D := by linarith
      have hge1 : (1 : ℤ) * D ≤ ((c 2 : ℤ) - (c 3 : ℤ)) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
      have heq1 : ((c 2 : ℤ) - (c 3 : ℤ)) * D = D := by linarith
      have hnot : ¬((c 2 : ℤ) * D ≤ (c 3 : ℤ) * D) := by linarith
      exact ⟨by linarith, by dsimp [cm, imin]; simp [hnot]⟩

/-- Water-filling balance for `P 2 = P 3 + β₂` with `0 < β₂ < D`: either `c 3 = c 2` or `c 3 = c 2 + 1`. -/
theorem forcedA_step1_c23_cases
    {D P0 P1 P2 P3 b2 M2D : ℤ} {c : Fin 4 → ℕ}
    (hD : 0 < D) (hb2_pos : 0 < b2) (hb2_lt : b2 < D) (hP23 : P2 = P3 + b2)
    (hwf : WFZ D P0 P1 P2 P3 ((c 0 : ℤ) * D) ((c 1 : ℤ) * D) ((c 2 : ℤ) * D) ((c 3 : ℤ) * D) M2D) :
    (c 3 : ℤ) * D = (c 2 : ℤ) * D ∨ (c 3 : ℤ) * D = (c 2 : ℤ) * D + D := by
  have hc2_le : c 2 ≤ c 3 := by
    by_contra hgt
    have hc2_pos : 1 ≤ c 2 := by omega
    have hD2 : D ≤ (c 2 : ℤ) * D := by
      have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD); linarith
    rcases wfz_c2_or hwf with h0 | ⟨_, _, _, h23⟩
    · linarith
    · have hge1 : (1 : ℤ) * D ≤ ((c 2 : ℤ) - (c 3 : ℤ)) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD)
      linarith
  by_cases heq : c 3 = c 2
  · left; rw [heq]
  · right
    have hc3_pos : 1 ≤ c 3 := by omega
    have hD3 : D ≤ (c 3 : ℤ) * D := by
      have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD); linarith
    rcases wfz_c3_or hwf with h0 | ⟨_, _, _, h32⟩
    · exfalso; linarith
    · have hlt2 : ((c 3 : ℤ) - (c 2 : ℤ)) * D < 2 * D := by linarith
      have hnot2 : ¬((2 : ℤ) ≤ (c 3 : ℤ) - (c 2 : ℤ)) := by
        intro h2
        have := mul_le_mul_of_nonneg_right h2 (le_of_lt hD)
        linarith
      have h1 : (c 3 : ℤ) = (c 2 : ℤ) + 1 := by omega
      rw [h1]; ring

/-- **`d₂ = d₃` Shift-to-`s₀` Parity Lemma for `EFX₀`-Anchored Forced-`A`** (Shift B):
When `1 ≤ d₃`, `d₂ = d₃`, `d₂ ≤ d₁`, `d₁ + d₂ + d₃ = M₁`, and `(c 2 : ℤ) * D` differs from
`(c 3 : ℤ) * D` by `D`, shifting one type-2 item from `max (c 2) (c 3)` to `s₀`
(`c' s₀ = c s₀ + 1`, `c' 2 = c' 3 = min (c 2) (c 3)`) either yields a complete
`IsTypeCountEFX0` allocation or forces one of the twelve `D`-scaled linear obstructions. -/
theorem exists_forcedA_efx_priced_parity_shift_s0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₁ M₂ d₁ d₂ d₃ : ℕ}
    (_hd3_pos : 1 ≤ d₃) (hd23 : d₂ = d₃) (hd21 : d₂ ≤ d₁)
    (hd_sum : d₁ + d₂ + d₃ = M₁)
    {s₀_in ap_in : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_in : s₀_in = 0 ∨ s₀_in = 1) (hap_in : ap_in = if s₀_in = 0 then 1 else 0)
    (_hP3 : P 3 = (d₃ : ℤ) * (w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2)))
    (_hPs0_ub_in : P s₀_in ≤ P 3 +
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
    (((c ap_in : ℤ) * D = 0 ∧ α s₀_in + (c s₀_in : ℤ) * D + D < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in) ∨
     (D ≤ (c ap_in : ℤ) * D ∧ α s₀_in + (c s₀_in : ℤ) * D + D < (d₁ : ℤ) * β s₀_in + (c ap_in : ℤ) * D - D) ∨
     (cm = 0 ∧ α s₀_in + (c s₀_in : ℤ) * D + D < ((d₃ - 1 : ℕ) : ℤ) * β s₀_in) ∨
     (D ≤ cm ∧ α s₀_in + (c s₀_in : ℤ) * D + D < (d₃ : ℤ) * β s₀_in + cm - D) ∨
     ((d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D < α ap_in + (c s₀_in : ℤ) * D) ∨
     (α ap_in < D ∧ (d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₃ : ℤ) * β 2 + cm < α 2 + (c s₀_in : ℤ) * D) ∨
     (α 2 < D ∧ (d₃ : ℤ) * β 2 + cm < (c s₀_in : ℤ) * D + D) ∨
     ((d₃ : ℤ) * β 3 + cm < α 3 + (c s₀_in : ℤ) * D) ∨
     (α 3 < D ∧ (d₃ : ℤ) * β 3 + cm < (c s₀_in : ℤ) * D + D) ∨
     ((d₃ : ℤ) * β 2 + cm < ((d₁ - 1 : ℕ) : ℤ) * β 2 + (c ap_in : ℤ) * D) ∨
     ((d₃ : ℤ) * β 3 + cm < ((d₁ - 1 : ℕ) : ℤ) * β 3 + (c ap_in : ℤ) * D)) := by
  intro σ D α β cm
  let s₀ : Fin 4 := if s₀_in = 0 then 0 else 1
  let ap : Fin 4 := if s₀ = 0 then 1 else 0
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hap_eq : ap = ap_in := by dsimp [ap]; rw [hs0_eq, hap_in]
  have hs0_A : s₀ = 0 ∨ s₀ = 1 := by rw [hs0_eq]; exact hs0_in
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
    · left; exact ⟨hs, by dsimp [ap]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [ap]; rw [hs]; decide⟩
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
    if j = s₀ then c s₀ + 1 else if j = ap then c ap else m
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
    by_contra hno_obs
    apply hefx
    intro i j k hxk
    have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D + D := by dsimp [c']; simp; ring
    have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D := by dsimp [c']; simp [hs0_ap.symm]
    have hc'2 : (c' 2 : ℤ) * D = cm := by dsimp [c']; simp [hs0_2.symm, hap_2.symm, hcm_eq]
    have hc'3 : (c' 3 : ℤ) * D = cm := by dsimp [c']; simp [hs0_3.symm, hap_3.symm, hcm_eq]
    have hwf3_ap : D ≤ (c 3 : ℤ) * D → P 3 + (c 3 : ℤ) * D - D ≤ P ap + (c ap : ℤ) * D := fun hD3 => by
      rcases wfz_c3_or hwf with h0 | ⟨_, h30, h31, _⟩
      · exfalso; linarith
      · rcases hs0_ap_pair with ⟨_, ha⟩ | ⟨_, ha⟩ <;> [rw [ha]; rw [ha]] <;> assumption
    have hcm_le3 : cm ≤ (c 3 : ℤ) * D := eq_min_le2_z rfl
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
    by_cases hij : i = j
    · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
    calc (typeVal (w i) (x j) - w i k) * σ i
        = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
      _ ≤ typeVal (w i) (x i) * σ i := by
        rw [hx_sc i j, hx_sc i i]
        have hd1_pos : 1 ≤ d₁ := by omega
        rcases hcov j with rfl | rfl | rfl | rfl
        · -- j = s₀
          simp only [↓reduceIte, hc's0]
          dsimp [x, c'] at hxk; simp at hxk
          fin_cases k
          · simp at hxk ⊢
            have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm, hc'ap]
              by_cases ha : α ap < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_cases ha : α 2 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_cases ha : α 3 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩))))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
          · simp at hxk
          · simp at hxk ⊢
            rw [hσD i]
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm, hc'ap]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))))))))
        · -- j = ap
          have hna0 : ap ≠ s₀ := hs0_ap.symm
          simp only [hna0, ↓reduceIte, hc'ap]
          dsimp [x, c'] at hxk; simp [hs0_ap.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos (c ap) with hca0 | hcap
              · simp [hca0]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inl ⟨by simp [hca0], by linarith [hd1_sub]⟩)
              · have hDap : D ≤ (c ap : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₁ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₁ : ℤ) * β s₀ - D := by
                  dsimp [β]; linarith [hβs0_gt]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inl ⟨hDap, by linarith⟩))
            · exact (hij rfl).elim
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub]))))))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith [hd1_sub]))))))))))))
          · simp at hxk ⊢
            rw [hσD i]
            have hDap : D ≤ (c ap : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
            have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
              have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inl ⟨hDap, by linarith⟩))
            · exact (hij rfl).elim
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβ2_lt]))))))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith [hd1_sub, hβ3_lt]))))))))))))
        · -- j = 2
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]
          dsimp [x, c'] at hxk; simp [hs0_2.symm, hap_2.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos m with hm0 | hmp
              · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hcm0, by linarith [hd3_sub, hcm0]⟩)))
              · have hDm : D ≤ cm := by
                  rw [← hcm_eq]
                  have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (m : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₃ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₃ : ℤ) * β s₀ - D := by
                  dsimp [β]; linarith [hβs0_gt]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDm, by linarith⟩))))
            · simp [hs0_ap.symm, hc'ap]
              rcases Nat.eq_zero_or_pos m with hm0 | hmp
              · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
                have hle : ((d₃ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
                have hnn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                linarith [hd3_sub, hcm0]
              · have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hmp; omega
                have hD3 : D ≤ (c 3 : ℤ) * D := by
                  have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₃ : ℤ) * β ap - w ap 1 * σ ap < (d₃ : ℤ) * β ap - D := by
                  dsimp [β]; linarith [hβap_gt]
                linarith [hwf3_ap hD3, hPap_ub, hcm_le3]
            · exact (hij rfl).elim
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              have := hβ_pos 3; dsimp [β] at this; linarith
          · simp at hxk ⊢
            rw [hσD i]
            have hDm : D ≤ cm := by
              rw [← hcm_eq]
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (m : ℤ)) (le_of_lt hD_pos); linarith
            have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hxk; omega
            have hD3 : D ≤ (c 3 : ℤ) * D := by
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDm, by linarith⟩))))
            · simp [hs0_ap.symm, hc'ap]; linarith [hwf3_ap hD3, hPap_ub, hcm_le3]
            · exact (hij rfl).elim
            · simp [hs0_3.symm, hap_3.symm, hc'3]; linarith [hD_pos]
        · -- j = 3
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, ↓reduceIte, hc'3]
          dsimp [x, c'] at hxk; simp [hs0_3.symm, hap_3.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos m with hm0 | hmp
              · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hcm0, by linarith [hd3_sub, hcm0]⟩)))
              · have hDm : D ≤ cm := by
                  rw [← hcm_eq]
                  have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (m : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₃ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₃ : ℤ) * β s₀ - D := by
                  dsimp [β]; linarith [hβs0_gt]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDm, by linarith⟩))))
            · simp [hs0_ap.symm, hc'ap]
              rcases Nat.eq_zero_or_pos m with hm0 | hmp
              · have hcm0 : cm = 0 := by rw [← hcm_eq]; simp [hm0]
                have hle : ((d₃ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
                have hnn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                linarith [hd3_sub, hcm0]
              · have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hmp; omega
                have hD3 : D ≤ (c 3 : ℤ) * D := by
                  have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₃ : ℤ) * β ap - w ap 1 * σ ap < (d₃ : ℤ) * β ap - D := by
                  dsimp [β]; linarith [hβap_gt]
                linarith [hwf3_ap hD3, hPap_ub, hcm_le3]
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              have := hβ_pos 2; dsimp [β] at this; linarith
            · exact (hij rfl).elim
          · simp at hxk ⊢
            rw [hσD i]
            have hDm : D ≤ cm := by
              rw [← hcm_eq]
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (m : ℤ)) (le_of_lt hD_pos); linarith
            have hc3_pos : 1 ≤ c 3 := by dsimp [m] at hxk; omega
            have hD3 : D ≤ (c 3 : ℤ) * D := by
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl ⟨hDm, by linarith⟩))))
            · simp [hs0_ap.symm, hc'ap]; linarith [hwf3_ap hD3, hPap_ub, hcm_le3]
            · simp [hs0_2.symm, hap_2.symm, hc'2]; linarith [hD_pos]
            · exact (hij rfl).elim

/-- **`d₂ = d₃ + 1` Shift-from-`3`-to-`s₀` Lemma for `EFX₀`-Anchored Forced-`A`** (Shift C):
When `1 ≤ d₃`, `d₂ = d₃ + 1`, `d₂ ≤ d₁`, and `d₁ + d₂ + d₃ = M₁`, either `(c 3 : ℤ) * D = (c 2 : ℤ) * D`,
shifting one type-2 item from `3` (`c 3 = c 2 + 1`) to `s₀` yields a complete `IsTypeCountEFX0`
allocation, or one of the ten `D`-scaled linear Shift-C obstructions holds. -/
theorem exists_forcedA_efx_priced_step1_shift_s0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₁ M₂ d₁ d₂ d₃ : ℕ}
    (hd3_pos : 1 ≤ d₃) (hd23 : d₂ = d₃ + 1) (hd21 : d₂ ≤ d₁)
    (hd_sum : d₁ + d₂ + d₃ = M₁)
    {s₀_in ap_in : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_in : s₀_in = 0 ∨ s₀_in = 1) (hap_in : ap_in = if s₀_in = 0 then 1 else 0)
    (hP2_in : P 2 = P 3 +
      (w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2)))
    (hPs0_ub_in : P s₀_in ≤ P 2 +
      w s₀_in 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2) -
      (d₂ : ℤ) * (w s₀_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2)))
    (hPap_ub_in : P ap_in ≤ P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) *
      (w ap_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap_in, w l 2)))
    (hwf : WFZ (∏ l : Fin 4, w l 2) (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 1 : ℤ) * (∏ l : Fin 4, w l 2))
      ((c 2 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 3 : ℤ) * (∏ l : Fin 4, w l 2))
      ((M₂ : ℤ) * (∏ l : Fin 4, w l 2))) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (((c 3 : ℤ) * D = (c 2 : ℤ) * D) ∨
     ((c ap_in : ℤ) * D = 0 ∧ α s₀_in + (c s₀_in : ℤ) * D + D < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in) ∨
     (D ≤ (c ap_in : ℤ) * D ∧ α s₀_in + (c s₀_in : ℤ) * D + D < (d₁ : ℤ) * β s₀_in + (c ap_in : ℤ) * D - D) ∨
     ((d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D < α ap_in + (c s₀_in : ℤ) * D) ∨
     (α ap_in < D ∧ (d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < α 2 + (c s₀_in : ℤ) * D) ∨
     (α 2 < D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₃ : ℤ) * β 3 + (c 2 : ℤ) * D < α 3 + (c s₀_in : ℤ) * D) ∨
     (α 3 < D ∧ (d₃ : ℤ) * β 3 + (c 2 : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 2 + (c ap_in : ℤ) * D) ∨
     ((d₃ : ℤ) * β 3 + (c 2 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 3 + (c ap_in : ℤ) * D)) := by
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
  rcases forcedA_step1_c23_cases hD_pos (hβ_pos 2) hβ2_lt hP2_in hwf with heq23 | hstep
  · exact Or.inr (Or.inl heq23)
  let s₀ : Fin 4 := if s₀_in = 0 then 0 else 1
  let ap : Fin 4 := if s₀ = 0 then 1 else 0
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hap_eq : ap = ap_in := by dsimp [ap]; rw [hs0_eq, hap_in]
  have hs0_A : s₀ = 0 ∨ s₀ = 1 := by rw [hs0_eq]; exact hs0_in
  have hPs0_ub : P s₀ ≤ P 2 + α s₀ - (d₂ : ℤ) * β s₀ := by rw [hs0_eq]; exact hPs0_ub_in
  have hPap_ub : P ap ≤ P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := by rw [hap_eq]; exact hPap_ub_in
  have hs0_ap_pair : (s₀ = 0 ∧ ap = 1) ∨ (s₀ = 1 ∧ ap = 0) := by
    rcases hs0_A with hs | hs
    · left; exact ⟨hs, by dsimp [ap]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [ap]; rw [hs]; decide⟩
  have hβs0_gt : D < β s₀ := by rcases hs0_A with h | h <;> rw [h] <;> assumption
  have hβap_gt : D < β ap := by
    rcases hs0_ap_pair with ⟨_, ha⟩ | ⟨_, ha⟩ <;> rw [ha] <;> assumption
  have hdisj : s₀ ≠ ap ∧ s₀ ≠ 2 ∧ s₀ ≠ 3 ∧ ap ≠ 2 ∧ ap ≠ 3 := by
    rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; decide)
  rcases hdisj with ⟨hs0_ap, hs0_2, hs0_3, hap_2, hap_3⟩
  have hc3_nat : c 3 = c 2 + 1 := by
    have hmul : (c 3 : ℤ) * D = ((c 2 : ℤ) + 1) * D := by linarith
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
    if j = s₀ then c s₀ + 1 else if j = ap then c ap else c 2
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    (if j = s₀ then (if k = 0 then 1 else 0)
     else if j = ap then (if k = 1 then d₁ else 0)
     else if j = 2 then (if k = 1 then d₂ else 0)
     else (if k = 1 then d₃ else 0)) + (if k = 2 then c' j else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    rw [Fin.sum_univ_four]
    rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;>
      (dsimp [x, c']; rw [hs, ha]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    rw [← hs0_eq, ← hap_eq]
    by_contra hno_obs
    apply hefx
    intro i j k hxk
    have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D + D := by dsimp [c']; simp; ring
    have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D := by dsimp [c']; simp [hs0_ap.symm]
    have hc'2 : (c' 2 : ℤ) * D = (c 2 : ℤ) * D := by dsimp [c']; simp [hs0_2.symm, hap_2.symm]
    have hc'3 : (c' 3 : ℤ) * D = (c 2 : ℤ) * D := by dsimp [c']; simp [hs0_3.symm, hap_3.symm]
    have hwf2 : D ≤ (c 2 : ℤ) * D →
        P 2 + (c 2 : ℤ) * D - D ≤ P s₀ + (c s₀ : ℤ) * D ∧
        P 2 + (c 2 : ℤ) * D - D ≤ P ap + (c ap : ℤ) * D := fun hD2 => by
      rcases wfz_c2_or hwf with h0 | ⟨_, h20, h21, _⟩
      · exfalso; linarith
      · rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; exact ⟨by assumption, by assumption⟩)
    have hcov : ∀ u : Fin 4, u = s₀ ∨ u = ap ∨ u = 2 ∨ u = 3 := by
      intro u
      rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; fin_cases u <;> simp)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        (if v = s₀ then α u
         else if v = ap then (d₁ : ℤ) * β u
         else if v = 2 then (d₂ : ℤ) * β u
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
    by_cases hij : i = j
    · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
    calc (typeVal (w i) (x j) - w i k) * σ i
        = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
      _ ≤ typeVal (w i) (x i) * σ i := by
        rw [hx_sc i j, hx_sc i i]
        have hd1_pos : 1 ≤ d₁ := by omega
        have hd2_pos : 1 ≤ d₂ := by omega
        rcases hcov j with rfl | rfl | rfl | rfl
        · -- j = s₀
          simp only [↓reduceIte, hc's0]
          dsimp [x, c'] at hxk; simp at hxk
          fin_cases k
          · simp at hxk ⊢
            have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm, hc'ap]
              by_cases ha : α ap < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩)))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_cases ha : α 2 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩)))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_cases ha : α 3 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩)))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
          · simp at hxk
          · simp at hxk ⊢
            rw [hσD i]
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm, hc'ap]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
        · -- j = ap
          have hna0 : ap ≠ s₀ := hs0_ap.symm
          simp only [hna0, ↓reduceIte, hc'ap]
          dsimp [x, c'] at hxk; simp [hs0_ap.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos (c ap) with hca0 | hcap
              · simp [hca0]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inl ⟨by simp [hca0], by linarith [hd1_sub]⟩))
              · have hDap : D ≤ (c ap : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₁ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₁ : ℤ) * β s₀ - D := by
                  dsimp [β]; linarith [hβs0_gt]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDap, by linarith⟩)))
            · exact (hij rfl).elim
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub])))))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith [hd1_sub])))))))))))
          · simp at hxk ⊢
            rw [hσD i]
            have hDap : D ≤ (c ap : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
            have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
              have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDap, by linarith⟩)))
            · exact (hij rfl).elim
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβ2_lt])))))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith [hd1_sub, hβ3_lt])))))))))))
        · -- j = 2
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]
          dsimp [x, c'] at hxk; simp [hs0_2.symm, hap_2.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
              · simp [hc20]
                have hle : ((d₂ - 1 : ℕ) : ℤ) * β s₀ ≤ ((d₁ - 1 : ℕ) : ℤ) * β s₀ :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
                rcases Nat.eq_zero_or_pos (c ap) with hca0 | hcap
                · by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inl ⟨by simp [hca0], by linarith [hd2_sub]⟩))
                · have hDap : D ≤ (c ap : ℤ) * D := by
                    have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
                  have hle2 : ((d₁ - 1 : ℕ) : ℤ) * β s₀ ≤ (d₁ : ℤ) * β s₀ :=
                    mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDap, by linarith [hd2_sub]⟩)))
              · have hD2 : D ≤ (c 2 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
                have : 0 < w s₀ 1 * σ s₀ := hβ_pos s₀
                linarith [(hwf2 hD2).1, hPs0_ub]
            · simp [hs0_ap.symm, hc'ap]
              rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
              · simp [hc20]
                have hle : ((d₂ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
                have hnn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                linarith [hd2_sub]
              · have hD2 : D ≤ (c 2 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₂ : ℤ) * β ap - w ap 1 * σ ap < (d₂ : ℤ) * β ap - D := by
                  dsimp [β]; linarith [hβap_gt]
                linarith [(hwf2 hD2).2, hPap_ub]
            · exact (hij rfl).elim
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              have : (d₂ - 1 : ℕ) = d₃ := by omega
              rw [this] at hd2_sub; linarith
          · simp at hxk ⊢
            rw [hσD i]
            have hD2 : D ≤ (c 2 : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]; linarith [(hwf2 hD2).1, hPs0_ub, hD_pos]
            · simp [hs0_ap.symm, hc'ap]; linarith [(hwf2 hD2).2, hPap_ub]
            · exact (hij rfl).elim
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              have hd23z : (d₂ : ℤ) = (d₃ : ℤ) + 1 := by omega
              rw [hd23z]; linarith [hβ3_lt]
        · -- j = 3
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, hc'3]
          dsimp [x, c'] at hxk; simp [hs0_3.symm, hap_3.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd3_sub : (d₃ : ℤ) * β i - w i 1 * σ i = ((d₃ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₃ - 1 : ℕ) : ℤ) = (d₃ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
              · simp [hc20]
                have hle : ((d₃ - 1 : ℕ) : ℤ) * β s₀ ≤ ((d₁ - 1 : ℕ) : ℤ) * β s₀ :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
                rcases Nat.eq_zero_or_pos (c ap) with hca0 | hcap
                · by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inl ⟨by simp [hca0], by linarith [hd3_sub]⟩))
                · have hDap : D ≤ (c ap : ℤ) * D := by
                    have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
                  have hle2 : ((d₁ - 1 : ℕ) : ℤ) * β s₀ ≤ (d₁ : ℤ) * β s₀ :=
                    mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDap, by linarith [hd3_sub]⟩)))
              · have hD2 : D ≤ (c 2 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
                have hle32 : (d₃ : ℤ) * β s₀ ≤ (d₂ : ℤ) * β s₀ :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
                have : 0 < w s₀ 1 * σ s₀ := hβ_pos s₀
                linarith [(hwf2 hD2).1, hPs0_ub]
            · simp [hs0_ap.symm, hc'ap]
              rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
              · simp [hc20]
                have hle : ((d₃ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
                have hnn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                linarith [hd3_sub]
              · have hD2 : D ≤ (c 2 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
                have hle32 : (d₃ : ℤ) * β ap ≤ (d₂ : ℤ) * β ap :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
                have : 0 < w ap 1 * σ ap := hβ_pos ap
                linarith [(hwf2 hD2).2, hPap_ub, hD_pos]
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              have hle32 : (d₃ : ℤ) * β 2 ≤ (d₂ : ℤ) * β 2 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 2))
              have : 0 < w 2 1 * σ 2 := hβ_pos 2
              linarith
            · exact (hij rfl).elim
          · simp at hxk ⊢
            rw [hσD i]
            have hD2 : D ≤ (c 2 : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              have hle32 : (d₃ : ℤ) * β s₀ ≤ (d₂ : ℤ) * β s₀ :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
              linarith [(hwf2 hD2).1, hPs0_ub, hD_pos]
            · simp [hs0_ap.symm, hc'ap]
              have hle32 : (d₃ : ℤ) * β ap ≤ (d₂ : ℤ) * β ap :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
              linarith [(hwf2 hD2).2, hPap_ub]
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              have hle32 : (d₃ : ℤ) * β 2 ≤ (d₂ : ℤ) * β 2 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos 2))
              linarith [hD_pos]
            · exact (hij rfl).elim

/-- **`d₃ = 0` Shift-from-`3`-to-`s₀` Lemma for `EFX₀`-Anchored Forced-`A`**:
When `d₃ = 0`, `d₂ ≤ d₁`, `1 ≤ d₁`, and `d₁ + d₂ = M₁`, either `(c 3 : ℤ) * D = 0`,
shifting one type-2 item from `3` (`(0, 0, c 3)`) to `s₀` yields a complete `IsTypeCountEFX0`
allocation, or one of the twelve `D`-scaled linear `d₃ = 0` shift obstructions holds. -/
theorem exists_forcedA_efx_priced_d3_zero_shift_s0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₁ M₂ d₁ d₂ : ℕ}
    (hd21 : d₂ ≤ d₁) (hd1_pos : 1 ≤ d₁)
    (hd_sum : d₁ + d₂ = M₁)
    {s₀_in ap_in : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_in : s₀_in = 0 ∨ s₀_in = 1) (hap_in : ap_in = if s₀_in = 0 then 1 else 0)
    (hP3 : P 3 = 0)
    (hP2 : P 2 = (d₂ : ℤ) * (w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2)))
    (hPs0_ub_in : P s₀_in ≤ P 2 +
      w s₀_in 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2) -
      (d₂ : ℤ) * (w s₀_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀_in, w l 2)))
    (hPap_ub_in : P ap_in ≤ P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) *
      (w ap_in 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase ap_in, w l 2)))
    (hwf : WFZ (∏ l : Fin 4, w l 2) (P 0) (P 1) (P 2) (P 3)
      ((c 0 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 1 : ℤ) * (∏ l : Fin 4, w l 2))
      ((c 2 : ℤ) * (∏ l : Fin 4, w l 2)) ((c 3 : ℤ) * (∏ l : Fin 4, w l 2))
      ((M₂ : ℤ) * (∏ l : Fin 4, w l 2))) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (((c 3 : ℤ) * D = 0) ∨
     ((c ap_in : ℤ) * D = 0 ∧ α s₀_in + (c s₀_in : ℤ) * D + D < ((d₁ - 1 : ℕ) : ℤ) * β s₀_in) ∨
     (D ≤ (c ap_in : ℤ) * D ∧ α s₀_in + (c s₀_in : ℤ) * D + D < (d₁ : ℤ) * β s₀_in + (c ap_in : ℤ) * D - D) ∨
     ((d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D < α ap_in + (c s₀_in : ℤ) * D) ∨
     (α ap_in < D ∧ (d₁ : ℤ) * β ap_in + (c ap_in : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < α 2 + (c s₀_in : ℤ) * D) ∨
     (α 2 < D ∧ (d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < (c s₀_in : ℤ) * D + D) ∨
     ((c 3 : ℤ) * D - D < α 3 + (c s₀_in : ℤ) * D) ∨
     (α 3 < D ∧ (c 3 : ℤ) * D - D < (c s₀_in : ℤ) * D + D) ∨
     ((d₂ : ℤ) * β 2 + (c 2 : ℤ) * D < ((d₁ - 1 : ℕ) : ℤ) * β 2 + (c ap_in : ℤ) * D) ∨
     ((c 3 : ℤ) * D - D < ((d₁ - 1 : ℕ) : ℤ) * β 3 + (c ap_in : ℤ) * D) ∨
     (D ≤ (c 2 : ℤ) * D ∧ (c 3 : ℤ) * D < (d₂ : ℤ) * β 3 + (c 2 : ℤ) * D) ∨
     (1 ≤ d₂ ∧ (c 3 : ℤ) * D - D < ((d₂ - 1 : ℕ) : ℤ) * β 3 + (c 2 : ℤ) * D)) := by
  intro σ D α β
  rcases Nat.eq_zero_or_pos (c 3) with hc30 | hc3_pos
  · exact Or.inr (Or.inl (by simp [hc30]))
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
  let s₀ : Fin 4 := if s₀_in = 0 then 0 else 1
  let ap : Fin 4 := if s₀ = 0 then 1 else 0
  have hs0_eq : s₀ = s₀_in := by rcases hs0_in with rfl | rfl <;> rfl
  have hap_eq : ap = ap_in := by dsimp [ap]; rw [hs0_eq, hap_in]
  have hs0_A : s₀ = 0 ∨ s₀ = 1 := by rw [hs0_eq]; exact hs0_in
  have hPs0_ub : P s₀ ≤ P 2 + α s₀ - (d₂ : ℤ) * β s₀ := by rw [hs0_eq]; exact hPs0_ub_in
  have hPap_ub : P ap ≤ P 2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := by rw [hap_eq]; exact hPap_ub_in
  have hs0_ap_pair : (s₀ = 0 ∧ ap = 1) ∨ (s₀ = 1 ∧ ap = 0) := by
    rcases hs0_A with hs | hs
    · left; exact ⟨hs, by dsimp [ap]; rw [hs]; rfl⟩
    · right; exact ⟨hs, by dsimp [ap]; rw [hs]; decide⟩
  have hβs0_gt : D < β s₀ := by rcases hs0_A with h | h <;> rw [h] <;> assumption
  have hβap_gt : D < β ap := by
    rcases hs0_ap_pair with ⟨_, ha⟩ | ⟨_, ha⟩ <;> rw [ha] <;> assumption
  have hdisj : s₀ ≠ ap ∧ s₀ ≠ 2 ∧ s₀ ≠ 3 ∧ ap ≠ 2 ∧ ap ≠ 3 := by
    rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; decide)
  rcases hdisj with ⟨hs0_ap, hs0_2, hs0_3, hap_2, hap_3⟩
  have hc_sum4 : c 0 + c 1 + c 2 + c 3 = M₂ := by
    have hsumD : (c 0 : ℤ) * D + (c 1 : ℤ) * D + (c 2 : ℤ) * D + (c 3 : ℤ) * D = (M₂ : ℤ) * D :=
      hwf.2.2.2.2.1
    have hmul : ((c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ)) * D = (M₂ : ℤ) * D := by linarith
    have : (c 0 : ℤ) + (c 1 : ℤ) + (c 2 : ℤ) + (c 3 : ℤ) = (M₂ : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hD_pos) hmul
    omega
  let c' : Fin 4 → ℕ := fun j =>
    if j = s₀ then c s₀ + 1 else if j = 3 then c 3 - 1 else c j
  let x : Fin 4 → Fin 3 → ℕ := fun j k =>
    (if j = s₀ then (if k = 0 then 1 else 0)
     else if j = ap then (if k = 1 then d₁ else 0)
     else if j = 2 then (if k = 1 then d₂ else 0)
     else 0) + (if k = 2 then c' j else 0)
  have hx_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    rw [Fin.sum_univ_four]
    rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;>
      (dsimp [x, c']; rw [hs, ha]; fin_cases k <;> simp <;> omega)
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  · right
    rw [← hs0_eq, ← hap_eq]
    by_contra hno_obs
    apply hefx
    intro i j k hxk
    have hc's0 : (c' s₀ : ℤ) * D = (c s₀ : ℤ) * D + D := by dsimp [c']; simp; ring
    have hc'ap : (c' ap : ℤ) * D = (c ap : ℤ) * D := by dsimp [c']; simp [hs0_ap.symm, hap_3]
    have hc'2 : (c' 2 : ℤ) * D = (c 2 : ℤ) * D := by dsimp [c']; simp [hs0_2.symm]
    have hc'3 : (c' 3 : ℤ) * D = (c 3 : ℤ) * D - D := by
      dsimp [c']; simp [hs0_3.symm]
      have : ((c 3 - 1 : ℕ) : ℤ) = (c 3 : ℤ) - 1 := by omega
      rw [this]; ring
    have hD3 : D ≤ (c 3 : ℤ) * D := by
      have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 3 : ℤ)) (le_of_lt hD_pos); linarith
    have hwf3 : P 3 + (c 3 : ℤ) * D - D ≤ P s₀ + (c s₀ : ℤ) * D ∧
        P 3 + (c 3 : ℤ) * D - D ≤ P ap + (c ap : ℤ) * D ∧
        P 3 + (c 3 : ℤ) * D - D ≤ P 2 + (c 2 : ℤ) * D := by
      rcases wfz_c3_or hwf with h0 | ⟨_, h30, h31, h32⟩
      · exfalso; linarith
      · rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;>
          (rw [hs, ha]; exact ⟨by assumption, by assumption, h32⟩)
    have hwf2 : D ≤ (c 2 : ℤ) * D →
        P 2 + (c 2 : ℤ) * D - D ≤ P s₀ + (c s₀ : ℤ) * D ∧
        P 2 + (c 2 : ℤ) * D - D ≤ P ap + (c ap : ℤ) * D := fun hD2 => by
      rcases wfz_c2_or hwf with h0 | ⟨_, h20, h21, _⟩
      · exfalso; linarith
      · rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;>
          (rw [hs, ha]; exact ⟨by assumption, by assumption⟩)
    have hP2_le_d2 : ∀ u : Fin 4, (u = s₀ ∨ u = ap) → P 2 ≤ (d₂ : ℤ) * β u := by
      intro u hu
      have hbu : D < β u := by rcases hu with rfl | rfl <;> assumption
      rw [hP2]; exact mul_le_mul_of_nonneg_left (le_of_lt (lt_trans hβ2_lt hbu)) (Nat.cast_nonneg _)
    have hcov : ∀ u : Fin 4, u = s₀ ∨ u = ap ∨ u = 2 ∨ u = 3 := by
      intro u
      rcases hs0_ap_pair with ⟨hs, ha⟩ | ⟨hs, ha⟩ <;> (rw [hs, ha]; fin_cases u <;> simp)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        (if v = s₀ then α u
         else if v = ap then (d₁ : ℤ) * β u
         else if v = 2 then (d₂ : ℤ) * β u
         else 0) + (c' v : ℤ) * D := by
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
    by_cases hij : i = j
    · subst hij; have hk_pos : 0 < w i k * σ i := mul_pos (hpos i k) (hσ_pos i); linarith
    calc (typeVal (w i) (x j) - w i k) * σ i
        = typeVal (w i) (x j) * σ i - w i k * σ i := by ring
      _ ≤ typeVal (w i) (x i) * σ i := by
        rw [hx_sc i j, hx_sc i i]
        rcases hcov j with rfl | rfl | rfl | rfl
        · -- j = s₀
          simp only [↓reduceIte, hc's0]
          dsimp [x, c'] at hxk; simp at hxk
          fin_cases k
          · simp at hxk ⊢
            have hwi0 : w i 0 * σ i = α i := rfl; rw [hwi0]
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm, hc'ap]
              by_cases ha : α ap < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩)))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_cases ha : α 2 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩)))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_cases ha : α 3 < D
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by linarith⟩)))))))))
              · by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
          · simp at hxk
          · simp at hxk ⊢
            rw [hσD i]
            rcases hcov i with rfl | rfl | rfl | rfl
            · exact (hij rfl).elim
            · simp [hs0_ap.symm, hc'ap]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))))))
        · -- j = ap
          have hna0 : ap ≠ s₀ := hs0_ap.symm
          simp only [hna0, ↓reduceIte, hc'ap]
          dsimp [x, c'] at hxk; simp [hs0_ap.symm, hap_3] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd1_sub : (d₁ : ℤ) * β i - w i 1 * σ i = ((d₁ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos (c ap) with hca0 | hcap
              · simp [hca0]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inl ⟨by simp [hca0], by linarith [hd1_sub]⟩))
              · have hDap : D ≤ (c ap : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₁ : ℤ) * β s₀ - w s₀ 1 * σ s₀ < (d₁ : ℤ) * β s₀ - D := by
                  dsimp [β]; linarith [hβs0_gt]
                by_contra hlt; push Not at hlt
                exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDap, by linarith⟩)))
            · exact (hij rfl).elim
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub])))))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub]))))))))))))
          · simp at hxk ⊢
            rw [hσD i]
            have hDap : D ≤ (c ap : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
            have hd1_sub : ((d₁ - 1 : ℕ) : ℤ) * β i = (d₁ : ℤ) * β i - β i := by
              have : ((d₁ - 1 : ℕ) : ℤ) = (d₁ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDap, by linarith⟩)))
            · exact (hij rfl).elim
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβ2_lt])))))))))))
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith [hd1_sub, hβ3_lt]))))))))))))
        · -- j = 2
          have hn20 : (2 : Fin 4) ≠ s₀ := hs0_2.symm
          have hn2a : (2 : Fin 4) ≠ ap := hap_2.symm
          simp only [hn20, hn2a, ↓reduceIte, hc'2]
          dsimp [x, c'] at hxk; simp [hs0_2.symm, hap_2.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk ⊢
            have hd2_sub : (d₂ : ℤ) * β i - w i 1 * σ i = ((d₂ - 1 : ℕ) : ℤ) * β i := by
              dsimp [β]; have : ((d₂ - 1 : ℕ) : ℤ) = (d₂ : ℤ) - 1 := by omega
              rw [this]; ring
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
              · simp [hc20]
                have hle : ((d₂ - 1 : ℕ) : ℤ) * β s₀ ≤ ((d₁ - 1 : ℕ) : ℤ) * β s₀ :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
                rcases Nat.eq_zero_or_pos (c ap) with hca0 | hcap
                · by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inl ⟨by simp [hca0], by linarith [hd2_sub]⟩))
                · have hDap : D ≤ (c ap : ℤ) * D := by
                    have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c ap : ℤ)) (le_of_lt hD_pos); linarith
                  have hle2 : ((d₁ - 1 : ℕ) : ℤ) * β s₀ ≤ (d₁ : ℤ) * β s₀ :=
                    mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos s₀))
                  by_contra hlt; push Not at hlt
                  exact hno_obs (Or.inr (Or.inr (Or.inl ⟨hDap, by linarith [hd2_sub]⟩)))
              · have hD2 : D ≤ (c 2 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
                have : 0 < w s₀ 1 * σ s₀ := hβ_pos s₀
                linarith [(hwf2 hD2).1, hPs0_ub]
            · simp [hs0_ap.symm, hc'ap]
              rcases Nat.eq_zero_or_pos (c 2) with hc20 | hc2p
              · simp [hc20]
                have hle : ((d₂ - 1 : ℕ) : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                  mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
                have hnn : 0 ≤ (c ap : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
                linarith [hd2_sub]
              · have hD2 : D ≤ (c 2 : ℤ) * D := by
                  have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
                have : (d₂ : ℤ) * β ap - w ap 1 * σ ap < (d₂ : ℤ) * β ap - D := by
                  dsimp [β]; linarith [hβap_gt]
                linarith [(hwf2 hD2).2, hPap_ub]
            · exact (hij rfl).elim
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxk, by linarith [hd2_sub]⟩))))))))))))
          · simp at hxk ⊢
            rw [hσD i]
            have hD2 : D ≤ (c 2 : ℤ) * D := by
              have hm := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (c 2 : ℤ)) (le_of_lt hD_pos); linarith
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]; linarith [(hwf2 hD2).1, hPs0_ub, hD_pos]
            · simp [hs0_ap.symm, hc'ap]; linarith [(hwf2 hD2).2, hPap_ub]
            · exact (hij rfl).elim
            · simp [hs0_3.symm, hap_3.symm, hc'3]
              by_contra hlt; push Not at hlt
              exact hno_obs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hD2, by linarith⟩))))))))))))
        · -- j = 3
          have hn30 : (3 : Fin 4) ≠ s₀ := hs0_3.symm
          have hn3a : (3 : Fin 4) ≠ ap := hap_3.symm
          simp only [hn30, hn3a, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, hc'3]
          dsimp [x, c'] at hxk; simp [hs0_3.symm, hap_3.symm] at hxk
          fin_cases k
          · simp at hxk
          · simp at hxk
          · simp at hxk ⊢
            rw [hσD i]
            rcases hcov i with rfl | rfl | rfl | rfl
            · simp [hc's0]
              have hp2_le := hP2_le_d2 s₀ (Or.inl rfl)
              linarith [hwf3.1, hP3, hPs0_ub, hD_pos]
            · simp [hs0_ap.symm, hc'ap]
              have hp2_le := hP2_le_d2 ap (Or.inr rfl)
              have hd21b : (d₂ : ℤ) * β ap ≤ (d₁ : ℤ) * β ap :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hβ_pos ap))
              have hp2_nn : 0 ≤ P 2 := by
                rw [hP2]; exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 2))
              linarith [hwf3.2.1, hP3, hPap_ub, hD_pos]
            · simp [hs0_2.symm, hap_2.symm, hc'2]
              have hp2_nn : 0 ≤ P 2 := by
                rw [hP2]; exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hβ_pos 2))
              rw [hP2] at hwf3
              linarith [hwf3.2.2, hP3, hD_pos]
            · exact (hij rfl).elim

end TruthMines.AdditiveEFX
