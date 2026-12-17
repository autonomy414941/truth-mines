/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroComplete
public import TruthMines.AdditiveEFX.OneZeroSkewed
public import TruthMines.AdditiveEFX.TwoCoalitionSpillover

/-!
# 1D Discrete Walk, Two-Coalition Splits, and `1 ↔ 2` Symmetry Closure for `m₀ = 1` (`|A| = 2`)

Builds the discrete threshold-walk, two-coalition split, and `1 ↔ 2` reversed-sorted duality
infrastructure connecting `OneZeroComplete`, `OneZeroSkewed`, `SubfavSymmetryWaterfill`, and
`TwoCoalitionSpillover` on `β`-sorted `|A| = 2` four-agent profiles:

1. **`pair_s0A_no_obs_cap0`**: At the balanced two-slot endpoint `pair(M₁) = (⌈M₁/2⌉, ⌊M₁/2⌋, 0)`
   with `2 ≤ M₁ ≤ M₂`, the `s₀ ∈ A` branch of `b2_s0A_dichotomy` never triggers `obs_cap0`.
2. **`bal_top_s0A_no_obs_cap0`**: At the near-balanced three-slot endpoint `bal(M₁) = (d₁, d₂, d₃)`
   (`1 ≤ d₃ ≤ d₂ ≤ d₁ ≤ d₃ + 1`) with `d₃ ≤ M₂`, the `s₀ ∈ A` branch of `b2_s0A_dichotomy`
   never triggers `obs_cap0`.
3. **`exists_conc_cap0_exit_threshold`**: Discrete 1D threshold induction along
   `conc(d₂) = (M₁ - d₂, d₂, 0)` (`0 ≤ d₂ ≤ M₁ / 2`) extracting the first index `d₂*` where
   `obs_cap0` turns off.
4. **`swap12_rev_sorted_cardA_two`**: Reversed-agent `1 ↔ 2` good-type swap preserving all
   `β`-sorted `|A| = 2` invariants while swapping `(M₁, M₂) ↔ (M₂, M₁)` and `A ↔ B`.
5. **`twoCoal_AB_efx0_or_cross_obs`** & **`twoCoal_BA_efx0_or_cross_obs`**: Pure `2`-vs-`2`
   coalition splits on `{0, 1} ⊔ {2, 3}` wrapping `isTypeCountEFX0_twoAgentOneZeroAlloc`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section OneZeroWalk

/-- **Balanced-Pair (`pair(M₁) = (⌈M₁/2⌉, ⌊M₁/2⌋, 0)`) `s₀ ∈ A` No-`obs_cap0` Theorem**:
Whenever `1 ≤ d₂ ≤ d₁ ≤ d₂ + 1` and `d₁ + d₂ ≤ M₂` on `d₃ = 0`, `obs_cap0` (`c ap = 0` with some
agent strictly envying `(0, d₁ - 1, 0)`) is impossible in the `s₀ ∈ A` branch of `b2_s0A_dichotomy`. -/
theorem pair_s0A_no_obs_cap0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {d₁ d₂ M₂ : ℕ} (hd2_pos : 1 ≤ d₂) (hd21 : d₂ ≤ d₁) (hd1_le : d₁ ≤ d₂ + 1)
    (hM : d₁ + d₂ ≤ M₂)
    {s₀ ap b₁ b₂ : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hb1_B : w b₁ 1 < w b₁ 2) (hb2_B : w b₂ 1 < w b₂ 2)
    (hβ_b21 : w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) ≤
      w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2))
    (hc_sum : c s₀ + c ap + c b₁ + c b₂ = M₂)
    (hPb2 : P b₂ = 0)
    (hPb1 : P b₁ = (d₂ : ℤ) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hPs0_ge_αb2 : w b₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) ≤ P s₀)
    (hPs0_ub_b1 : P s₀ ≤ P b₁ +
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) -
      (d₂ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)))
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤
        P i + (c i : ℤ) * (∏ l : Fin 4, w l 2)) :
    ¬ (c ap = 0 ∧
      ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
       ((d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1) ∨
       (((0 : ℕ) : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1))) := by
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβb1_lt : w b₁ 1 * σ b₁ < D := by
    rw [← hσD b₁]; exact mul_lt_mul_of_pos_right hb1_B (hσ_pos b₁)
  have hβb2_lt : w b₂ 1 * σ b₂ < D := by
    rw [← hσD b₂]; exact mul_lt_mul_of_pos_right hb2_B (hσ_pos b₂)
  have hPs0_pos : 0 < P s₀ := lt_of_lt_of_le (mul_pos (hpos b₂ 0) (hσ_pos b₂)) hPs0_ge_αb2
  have hd1m1_le : ((d₁ - 1 : ℕ) : ℤ) ≤ (d₂ : ℤ) := by omega
  rintro ⟨hcap0, hobs⟩
  rcases hobs with hs0_env | hb1_env | hb2_env
  · -- `s₀` envies `(0, d₁ - 1, 0)`:
    have hm := mul_lt_mul_of_pos_right hs0_env (hσ_pos s₀)
    have hlhs : (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2) * σ s₀ = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * D := by
      calc (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2) * σ s₀
          = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * (w s₀ 2 * σ s₀) := by ring
        _ = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * D := by rw [hσD s₀]
    have hrhs : ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 * σ s₀ ≤ (d₂ : ℤ) * (w s₀ 1 * σ s₀) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hd1m1_le (le_of_lt (mul_pos (hpos s₀ 1) (hσ_pos s₀)))
    rw [hlhs] at hm
    have hPs0_lt_Pb1 : P s₀ + (c s₀ : ℤ) * D < P b₁ := by
      dsimp [σ, D] at hm hrhs ⊢; linarith [hPs0_ub_b1]
    have hPb1_lt : P b₁ < (d₂ : ℤ) * D := by
      rw [hPb1]; exact mul_lt_mul_of_pos_left hβb1_lt (by omega)
    have hcb1_0 : c b₁ = 0 := by
      by_contra hne
      have hwt := hc_water s₀ b₁ (by omega)
      have hnn : 0 ≤ ((c b₁ - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      dsimp [D] at hwt hnn hPs0_lt_Pb1; linarith
    have hcs0_lt : c s₀ < d₂ := by
      have hlt : (c s₀ : ℤ) * D < (d₂ : ℤ) * D := by linarith
      have := (mul_lt_mul_iff_left₀ hD_pos).mp hlt; omega
    have hcb2_le : c b₂ ≤ d₂ := by
      by_cases hcb2_pos : 1 ≤ c b₂
      · have hwt := hc_water s₀ b₂ hcb2_pos
        rw [hPb2, zero_add] at hwt
        have hlt : ((c b₂ - 1 : ℕ) : ℤ) * D < (d₂ : ℤ) * D := by
          dsimp [D] at hwt ⊢; linarith
        have := (mul_lt_mul_iff_left₀ hD_pos).mp hlt; omega
      · omega
    omega
  · -- `b₁` envies `(0, d₁ - 1, 0)`:
    have h1 : ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1 ≤ (d₂ : ℤ) * w b₁ 1 :=
      mul_le_mul_of_nonneg_right hd1m1_le (le_of_lt (hpos b₁ 1))
    have h2 : 0 ≤ (c b₁ : ℤ) * w b₁ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₁ 2))
    linarith
  · -- `b₂` envies `(0, d₁ - 1, 0)`:
    have hm := mul_lt_mul_of_pos_right hb2_env (hσ_pos b₂)
    simp only [Nat.cast_zero, zero_mul, zero_add] at hm
    rw [mul_assoc, hσD b₂] at hm
    have hub : (c b₂ : ℤ) * D < (d₂ : ℤ) * (w b₁ 1 * σ b₁) := by
      have h1 : ((d₁ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) ≤ (d₂ : ℤ) * (w b₂ 1 * σ b₂) :=
        mul_le_mul_of_nonneg_right hd1m1_le (le_of_lt (mul_pos (hpos b₂ 1) (hσ_pos b₂)))
      have h2 : (d₂ : ℤ) * (w b₂ 1 * σ b₂) ≤ (d₂ : ℤ) * (w b₁ 1 * σ b₁) :=
        mul_le_mul_of_nonneg_left hβ_b21 (Nat.cast_nonneg _)
      rw [mul_assoc] at hm; linarith
    have hcb1_0 : c b₁ = 0 := by
      by_contra hne
      have hwt := hc_water b₂ b₁ (by omega)
      rw [hPb2, zero_add, hPb1] at hwt
      have hnn : 0 ≤ ((c b₁ - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      dsimp [σ, D] at hwt hub hnn; linarith
    have hcs0_le_cb2 : c s₀ ≤ c b₂ := by
      by_cases hcs0_pos : 1 ≤ c s₀
      · have hwt := hc_water b₂ s₀ hcs0_pos
        rw [hPb2, zero_add] at hwt
        have hlt : ((c s₀ - 1 : ℕ) : ℤ) * D < (c b₂ : ℤ) * D := by
          dsimp [D] at hwt ⊢; linarith
        have := (mul_lt_mul_iff_left₀ hD_pos).mp hlt; omega
      · omega
    have hcb2_ge : d₂ ≤ c b₂ := by omega
    have h1 : ((d₁ - 1 : ℕ) : ℤ) * (w b₂ 1 * σ b₂) ≤ ((d₁ - 1 : ℕ) : ℤ) * D :=
      mul_le_mul_of_nonneg_left (le_of_lt hβb2_lt) (Nat.cast_nonneg _)
    have h2 : ((d₁ - 1 : ℕ) : ℤ) * D ≤ (c b₂ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
    rw [mul_assoc] at hm; linarith

/-- **Near-Balanced Three-Slot (`bal(M₁)`) `s₀ ∈ A` No-`obs_cap0` Theorem**:
Whenever `1 ≤ d₃ ≤ d₂ ≤ d₁ ≤ d₃ + 1` and `d₃ ≤ M₂`, `obs_cap0` (`c ap = 0` with some agent
strictly envying `(0, d₁ - 1, 0)`) is impossible in the `s₀ ∈ A` branch of `b2_s0A_dichotomy`. -/
theorem bal_top_s0A_no_obs_cap0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {d₁ d₂ d₃ M₂ : ℕ} (hd3_pos : 1 ≤ d₃) (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd13 : d₁ ≤ d₃ + 1)
    (hM2 : d₃ ≤ M₂)
    {s₀ ap b₁ b₂ : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hb2_B : w b₂ 1 < w b₂ 2)
    (hc_sum : c s₀ + c ap + c b₁ + c b₂ = M₂)
    (hPb2 : P b₂ = (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)))
    (hPb1 : P b₁ = P b₂ +
      ((d₂ : ℤ) - (d₃ : ℤ)) * (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hPs0_ge_αb2 : w b₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) ≤ P s₀)
    (hPs0_ub_b2 : P s₀ ≤ P b₂ +
      w s₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2) -
      (d₃ : ℤ) * (w s₀ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase s₀, w l 2)))
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤
        P i + (c i : ℤ) * (∏ l : Fin 4, w l 2)) :
    ¬ (c ap = 0 ∧
      ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
       ((d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1) ∨
       ((d₃ : ℤ) * w b₂ 1 + (c b₂ : ℤ) * w b₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1))) := by
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβb2_lt : w b₂ 1 * σ b₂ < D := by
    rw [← hσD b₂]; exact mul_lt_mul_of_pos_right hb2_B (hσ_pos b₂)
  have hPs0_pos : 0 < P s₀ := lt_of_lt_of_le (mul_pos (hpos b₂ 0) (hσ_pos b₂)) hPs0_ge_αb2
  have hd1m1_le_d3 : ((d₁ - 1 : ℕ) : ℤ) ≤ (d₃ : ℤ) := by omega
  have hd1m1_le_d2 : ((d₁ - 1 : ℕ) : ℤ) ≤ (d₂ : ℤ) := by omega
  rintro ⟨hcap0, hobs⟩
  rcases hobs with hs0_env | hb1_env | hb2_env
  · -- `s₀` envies `(0, d₁ - 1, 0)`:
    have hm := mul_lt_mul_of_pos_right hs0_env (hσ_pos s₀)
    have hlhs : (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2) * σ s₀ = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * D := by
      calc (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2) * σ s₀
          = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * (w s₀ 2 * σ s₀) := by ring
        _ = w s₀ 0 * σ s₀ + (c s₀ : ℤ) * D := by rw [hσD s₀]
    have hrhs : ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 * σ s₀ ≤ (d₃ : ℤ) * (w s₀ 1 * σ s₀) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hd1m1_le_d3 (le_of_lt (mul_pos (hpos s₀ 1) (hσ_pos s₀)))
    rw [hlhs] at hm
    have hPs0_lt_Pb2 : P s₀ + (c s₀ : ℤ) * D < P b₂ := by
      dsimp [σ, D] at hm hrhs ⊢; linarith [hPs0_ub_b2]
    have hPb2_le_Pb1 : P b₂ ≤ P b₁ := by
      have hstep : 0 ≤ ((d₂ : ℤ) - (d₃ : ℤ)) * (w b₁ 1 * σ b₁) :=
        mul_nonneg (by omega) (le_of_lt (mul_pos (hpos b₁ 1) (hσ_pos b₁)))
      dsimp [σ] at hstep; linarith [hPb1]
    have hPb2_lt : P b₂ < (d₃ : ℤ) * D := by
      rw [hPb2]; exact mul_lt_mul_of_pos_left hβb2_lt (by omega)
    have hcb1_0 : c b₁ = 0 := by
      by_contra hne
      have hwt := hc_water s₀ b₁ (by omega)
      have hnn : 0 ≤ ((c b₁ - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      dsimp [D] at hwt hnn hPs0_lt_Pb2; linarith
    have hcb2_0 : c b₂ = 0 := by
      by_contra hne
      have hwt := hc_water s₀ b₂ (by omega)
      have hnn : 0 ≤ ((c b₂ - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      dsimp [D] at hwt hnn hPs0_lt_Pb2; linarith
    have hcs0_eq : c s₀ = M₂ := by omega
    have hlt : (M₂ : ℤ) * D < (d₃ : ℤ) * D := by rw [← hcs0_eq]; linarith
    have := (mul_lt_mul_iff_left₀ hD_pos).mp hlt
    omega
  · have h1 : ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1 ≤ (d₂ : ℤ) * w b₁ 1 :=
      mul_le_mul_of_nonneg_right hd1m1_le_d2 (le_of_lt (hpos b₁ 1))
    have h2 : 0 ≤ (c b₁ : ℤ) * w b₁ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₁ 2))
    linarith
  · have h1 : ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1 ≤ (d₃ : ℤ) * w b₂ 1 :=
      mul_le_mul_of_nonneg_right hd1m1_le_d3 (le_of_lt (hpos b₂ 1))
    have h2 : 0 ≤ (c b₂ : ℤ) * w b₂ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos b₂ 2))
    linarith

/-- Cross-multiplication characterization of `β j ≤ β i` avoiding explicit `Fin 4` product expansion. -/
lemma beta_le_iff_cross_mul
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w) (i j : Fin 4) :
    w j 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase j, w l 2) ≤
      w i 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) ↔
    w j 1 * w i 2 ≤ w i 1 * w j 2 := by
  let σ : Fin 4 → ℤ := fun l => ∏ m ∈ (Finset.univ : Finset (Fin 4)).erase l, w m 2
  let D : ℤ := ∏ m : Fin 4, w m 2
  have hD_pos : 0 < D :=
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσD : ∀ l : Fin 4, w l 2 * σ l = D := fun l =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun m => w m 2) (Finset.mem_univ l)
  have hwij : 0 < w i 2 * w j 2 := mul_pos (hpos i 2) (hpos j 2)
  have hL : (w j 1 * σ j) * (w i 2 * w j 2) = (w j 1 * w i 2) * D := by
    calc (w j 1 * σ j) * (w i 2 * w j 2) = (w j 1 * w i 2) * (w j 2 * σ j) := by ring
      _ = (w j 1 * w i 2) * D := by rw [hσD j]
  have hR : (w i 1 * σ i) * (w i 2 * w j 2) = (w i 1 * w j 2) * D := by
    calc (w i 1 * σ i) * (w i 2 * w j 2) = (w i 1 * w j 2) * (w i 2 * σ i) := by ring
      _ = (w i 1 * w j 2) * D := by rw [hσD i]
  change w j 1 * σ j ≤ w i 1 * σ i ↔ _
  rw [← mul_le_mul_iff_left₀ hwij, hL, hR, mul_le_mul_iff_left₀ hD_pos]

/-- Reversed-agent (`0 ↔ 3, 1 ↔ 2`) + swapped-sub-favorite (`1 ↔ 2`) profile constructor on `Fin 4`. -/
def swap12RevProfile (w : Fin 4 → Fin 3 → ℤ) : Fin 4 → Fin 3 → ℤ :=
  fun i k => w ⟨3 - i.val, by omega⟩ (if k = 0 then 0 else if k = 1 then 2 else 1)

/-- **Reversed-Sorted `1 ↔ 2` Duality Theorem on `|A| = 2`**:
For any `β`-sorted `|A| = 2` profile `w` (`A = {0, 1}`, `B = {2, 3}`), `w' = swap12RevProfile w`
is again a `β'`-sorted `|A'| = 2` profile (`A' = {0, 1}`, `B' = {2, 3}`) preserving strict positivity,
strict type orders, `max_worst ≤ 2`, `1 < |N₀|`, `hunf`, and `hlow` with `(M₁, M₂)` swapped to
`(M₂, M₁)`, and any `IsTypeCountEFX0 w'` allocation of `(1, M₂, M₁)` transfers to an
`IsTypeCountEFX0 w` allocation of `(1, M₁, M₂)`. -/
theorem swap12_rev_sorted_cardA_two
    {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hβ21 : w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2) ≤
      w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2))
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hunf : ∀ s : Fin 4, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2)
    (hlow : ∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
      ((M₁ - 2 : ℕ) : ℤ) * w zStar 1 + ((M₂ - 2 : ℕ) : ℤ) * w zStar 2 +
        max (w zStar 1) (w zStar 2) < 3 * w zStar 0) :
    let w' := swap12RevProfile w
    IsPosTypeProfile w' ∧
    IsStrictTypeOrder w' ∧
    (∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)).card ≤ 2) ∧
    1 < (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card ∧
    w' 0 2 < w' 0 1 ∧ w' 1 2 < w' 1 1 ∧ w' 2 1 < w' 2 2 ∧ w' 3 1 < w' 3 2 ∧
    w' 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w' l 2) ≤
      w' 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w' l 2) ∧
    w' 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w' l 2) ≤
      w' 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w' l 2) ∧
    w' 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w' l 2) ≤
      w' 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w' l 2) ∧
    (∀ s : Fin 4, w' s 0 < (M₂ : ℤ) * w' s 1 + (M₁ : ℤ) * w' s 2) ∧
    (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0),
      ((M₂ - 2 : ℕ) : ℤ) * w' zStar 1 + ((M₁ - 2 : ℕ) : ℤ) * w' zStar 2 +
        max (w' zStar 1) (w' zStar 2) < 3 * w' zStar 0) ∧
    ((∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₂ else M₁) y ∧
        IsTypeCountEFX0 w' y) →
     (∃ x : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
        IsTypeCountEFX0 w x)) := by
  intro w'
  let rev : Equiv.Perm (Fin 4) :=
    { toFun := fun i => ⟨3 - i.val, by omega⟩
      invFun := fun i => ⟨3 - i.val, by omega⟩
      left_inv := fun i => by ext; dsimp; omega
      right_inv := fun i => by ext; dsimp; omega }
  let sw : Fin 3 → Fin 3 := fun k => if k = 0 then 0 else if k = 1 then 2 else 1
  have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
  have hw'_def : ∀ i k, w' i k = w (rev i) (sw k) := fun _ _ => rfl
  have hpos' : IsPosTypeProfile w' := fun i k => hpos (rev i) (sw k)
  have hstrict' : IsStrictTypeOrder w' := by
    intro i a b hab
    exact hstrict (rev i) (fun hEq => hab (by
      have := congrArg sw hEq; rwa [hsw_inv, hsw_inv] at this))
  have hmw' : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)).card ≤ 2 := by
    intro c
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)).card =
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i (sw c) ≤ w i k)).card := by
      rw [← Finset.card_map rev.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        intro k
        have hk := hi (sw k)
        rw [hw'_def, hw'_def, hsw_inv] at hk
        exact hk
      · intro hj
        refine ⟨rev.symm j, ?_, rev.apply_symm_apply j⟩
        intro k
        rw [hw'_def, hw'_def, rev.apply_symm_apply]
        exact hj (sw k)
    rw [hcard_eq]; exact hmw (sw c)
  have hN₀' : 1 < (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card =
        (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card := by
      rw [← Finset.card_map rev.toEmbedding]; congr 1; ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        simpa [hw'_def, sw] using And.intro h2 h1
      · rintro ⟨h1, h2⟩
        refine ⟨rev.symm j, ?_, rev.apply_symm_apply j⟩
        rw [hw'_def, hw'_def, hw'_def, rev.apply_symm_apply]
        exact ⟨h2, h1⟩
    rw [hcard_eq]; exact hN₀
  have hβ32' : w' 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w' l 2) ≤
      w' 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w' l 2) := by
    rw [beta_le_iff_cross_mul hpos']
    have hc := (beta_le_iff_cross_mul hpos 0 1).mp hβ10
    change w 0 2 * w 1 1 ≤ w 1 2 * w 0 1; linarith
  have hβ21' : w' 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w' l 2) ≤
      w' 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w' l 2) := by
    rw [beta_le_iff_cross_mul hpos']
    have hc := (beta_le_iff_cross_mul hpos 1 2).mp hβ21
    change w 1 2 * w 2 1 ≤ w 2 2 * w 1 1; linarith
  have hβ10' : w' 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w' l 2) ≤
      w' 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w' l 2) := by
    rw [beta_le_iff_cross_mul hpos']
    have hc := (beta_le_iff_cross_mul hpos 2 3).mp hβ32
    change w 2 2 * w 3 1 ≤ w 3 2 * w 2 1; linarith
  refine ⟨hpos', hstrict', hmw', hN₀', h3B, h2B, h1A, h0A, hβ32', hβ21', hβ10', ?_, ?_, ?_⟩
  · intro s
    have hs := hunf (rev s)
    change w (rev s) 0 < (M₂ : ℤ) * w (rev s) 2 + (M₁ : ℤ) * w (rev s) 1
    linarith
  · rcases hlow with ⟨z, hz_mem, hz_lt⟩
    have hz0 := (Finset.mem_filter.mp hz_mem).2
    refine ⟨rev.symm z, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hw'_def, hw'_def, hw'_def, rev.apply_symm_apply]
      exact ⟨hz0.2, hz0.1⟩
    · rw [hw'_def, hw'_def, hw'_def, rev.apply_symm_apply]
      change ((M₂ - 2 : ℕ) : ℤ) * w z 2 + ((M₁ - 2 : ℕ) : ℤ) * w z 1 +
        max (w z 2) (w z 1) < 3 * w z 0
      rw [max_comm]; linarith
  · rintro ⟨y, hy_alloc, hy_efx⟩
    apply exists_one_zero_of_swap12
    refine ⟨fun i => y (rev.symm i), ?_, ?_⟩
    · intro k
      have hk := hy_alloc k
      change (∑ i : Fin 4, y (rev.symm i) k) = _
      have hsum : (∑ i : Fin 4, y (rev.symm i) k) = ∑ i : Fin 4, y i k :=
        Equiv.Perm.sum_comp rev.symm Finset.univ (fun i => y i k) (by simp)
      rw [hsum]; exact hk
    · intro i j k hxk
      have he := hy_efx (rev.symm i) (rev.symm j) k hxk
      have hwi : (fun r => w i (if r = 0 then 0 else if r = 1 then 2 else 1)) =
          w' (rev.symm i) := by
        ext r; rw [hw'_def, rev.apply_symm_apply]
      change typeVal (fun r => w i (if r = 0 then 0 else if r = 1 then 2 else 1))
          (y (rev.symm j)) -
        (fun r => w i (if r = 0 then 0 else if r = 1 then 2 else 1)) k ≤
        typeVal (fun r => w i (if r = 0 then 0 else if r = 1 then 2 else 1))
          (y (rev.symm i))
      rwa [hwi]

/-- **Pure 2-vs-2 Coalition Split (`2coal_AB`: `A` gets `(1, M₁, 0)`, `B` gets `(0, 0, M₂)`)**:
Let `{u_hi, u_lo} = {0, 1}` with `w u_lo 0 * w u_hi 1 ≤ w u_hi 0 * w u_lo 1` and
`{b_hi, b_lo} = {2, 3}`. Then `d_sell ≤ d_buy`, `2 * d_buy ≤ M₁`, and for every
`d ∈ [d_sell, d_buy]`, either assigning `(1, d, 0)` to `u_hi`, `(0, M₁ - d, 0)` to `u_lo`,
`(0, 0, (M₂ + 1) / 2)` to `b_hi`, and `(0, 0, M₂ / 2)` to `b_lo` is `IsTypeCountEFX0 w`, or
an explicit `A → B` or `B → A` cross-coalition envy inequality holds. -/
theorem twoCoal_AB_efx0_or_cross_obs
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {u_hi u_lo b_hi b_lo : Fin 4}
    (hu_pair : (u_hi = 0 ∧ u_lo = 1) ∨ (u_hi = 1 ∧ u_lo = 0))
    (hb_pair : (b_hi = 2 ∧ b_lo = 3) ∨ (b_hi = 3 ∧ b_lo = 2))
    (hratio : w u_lo 0 * w u_hi 1 ≤ w u_hi 0 * w u_lo 1)
    (M₁ M₂ : ℕ) :
    let t_hi : ℕ := (w u_hi 0 / w u_hi 1).toNat
    let t_lo : ℕ := (w u_lo 0 / w u_lo 1).toNat
    let d_sell : ℕ := (M₁ - min M₁ t_hi) / 2
    let d_buy : ℕ := (M₁ - min M₁ t_lo) / 2
    d_sell ≤ d_buy ∧ 2 * d_buy ≤ M₁ ∧
    ∀ d : ℕ, d_sell ≤ d → d ≤ d_buy →
      (∃ x : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
        IsTypeCountEFX0 w x) ∨
      ((1 ≤ (M₂ + 1) / 2 ∧
        (w u_hi 0 + (d : ℤ) * w u_hi 1 < (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_hi 2 ∨
         ((M₁ - d : ℕ) : ℤ) * w u_lo 1 < (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_lo 2)) ∨
       (∃ b : Fin 4, (b = b_hi ∨ b = b_lo) ∧
        let cb : ℕ := if b = b_hi then (M₂ + 1) / 2 else M₂ / 2
        (1 ≤ M₁ - d ∧ (cb : ℤ) * w b 2 < ((M₁ - d - 1 : ℕ) : ℤ) * w b 1) ∨
        ((cb : ℤ) * w b 2 < (d : ℤ) * w b 1) ∨
        (1 ≤ d ∧ (cb : ℤ) * w b 2 < w b 0 + ((d - 1 : ℕ) : ℤ) * w b 1))) := by
  intro t_hi t_lo d_sell d_buy
  let αA := {i : Fin 4 // i = 0 ∨ i = 1}
  let wA : αA → Fin 3 → ℤ := fun a k => w a.1 k
  have hwA_nn : IsNonnegTypeProfile wA := fun a k => le_of_lt (hpos a.1 k)
  have hu_hi_mem : u_hi = 0 ∨ u_hi = 1 := by
    rcases hu_pair with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hu_lo_mem : u_lo = 0 ∨ u_lo = 1 := by
    rcases hu_pair with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  let a_hi : αA := ⟨u_hi, hu_hi_mem⟩
  let a_lo : αA := ⟨u_lo, hu_lo_mem⟩
  have ha_ne : a_hi ≠ a_lo := by
    intro h
    have hv : u_hi = u_lo := congrArg Subtype.val h
    rcases hu_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hv; exact absurd hv (by decide))
  have ha_cov : ∀ a : αA, a = a_hi ∨ a = a_lo := by
    rintro ⟨i, hi⟩
    rcases hu_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi with rfl | rfl
    · left; apply Subtype.ext; exact h1.symm
    · right; apply Subtype.ext; exact h2.symm
    · right; apply Subtype.ext; exact h2.symm
    · left; apply Subtype.ext; exact h1.symm
  obtain ⟨hds_le, h2db, hA_efx⟩ := isTypeCountEFX0_twoAgentOneZeroAlloc hwA_nn ha_ne ha_cov
    (typ := 1) (by decide) (hpos u_hi 1) (hpos u_lo 1) hratio M₁
  refine ⟨hds_le, h2db, ?_⟩
  intro d hd_lo hd_hi
  have hd_le_M1 : d ≤ M₁ := by omega
  have hu_ne : u_hi ≠ u_lo := fun h => ha_ne (Subtype.ext h)
  have hb_ne : b_hi ≠ b_lo := by
    rcases hb_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; decide)
  let c_hi : ℕ := (M₂ + 1) / 2
  let c_lo : ℕ := M₂ / 2
  have hc2_sum : c_hi + c_lo = M₂ := by dsimp [c_hi, c_lo]; omega
  have hclo_le_chi : c_lo ≤ c_hi := by dsimp [c_hi, c_lo]; omega
  have hchi_le_clo1 : c_hi ≤ c_lo + 1 := by dsimp [c_hi, c_lo]; omega
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = u_hi then (if k = 0 then 1 else if k = 1 then d else 0)
    else if i = u_lo then (if k = 1 then M₁ - d else 0)
    else if i = b_hi then (if k = 2 then c_hi else 0)
    else (if k = 2 then c_lo else 0)
  have hcov4 : ∀ i : Fin 4, i = u_hi ∨ i = u_lo ∨ i = b_hi ∨ i = b_lo := by
    intro i
    rcases hu_pair with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
      rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      (rw [hu1, hu2, hb1, hb2]; fin_cases i <;> simp)
  have hu_not_b : u_hi ≠ b_hi ∧ u_hi ≠ b_lo ∧ u_lo ≠ b_hi ∧ u_lo ≠ b_lo := by
    rcases hu_pair with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
      rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      (rw [hu1, hu2, hb1, hb2]; decide)
  have hx_uhi : x u_hi = fun k => if k = 0 then 1 else if k = 1 then d else 0 := by
    ext k; simp [x]
  have hx_ulo : x u_lo = fun k => if k = 1 then M₁ - d else 0 := by
    ext k; simp [x, Ne.symm hu_ne]
  have hx_bhi : x b_hi = fun k => if k = 2 then c_hi else 0 := by
    ext k; simp [x, Ne.symm hu_not_b.1, Ne.symm hu_not_b.2.2.1]
  have hx_blo : x b_lo = fun k => if k = 2 then c_lo else 0 := by
    ext k; simp [x, Ne.symm hu_not_b.2.1, Ne.symm hu_not_b.2.2.2, Ne.symm hb_ne]
  have hx_alloc :
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    have hsum4 : ∀ f : Fin 4 → ℕ, ∑ i : Fin 4, f i = f u_hi + f u_lo + f b_hi + f b_lo := by
      intro f
      rcases hu_pair with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
        rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
        (rw [hu1, hu2, hb1, hb2, Fin.sum_univ_four]; try omega)
    change ∑ i : Fin 4, x i k = _
    rw [hsum4, hx_uhi, hx_ulo, hx_bhi, hx_blo]
    fin_cases k
    · simp
    · dsimp; omega
    · dsimp; omega
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, hx_alloc, hefx⟩
  right
  have hnot : ∃ i j : Fin 4, ∃ k : Fin 3, 1 ≤ x j k ∧
      typeVal (w i) (x i) < typeVal (w i) (x j) - w i k := by
    by_contra hall; push Not at hall
    exact hefx (fun i j k hxk => hall i j k hxk)
  rcases hnot with ⟨i, j, k, hxk, hlt⟩
  have hAA_efx := hA_efx d hd_lo hd_hi
  have hx_match_A : ∀ a : αA, x a.1 = twoAgentOneZeroAlloc a_hi 1 M₁ d a := by
    intro a
    rcases ha_cov a with rfl | rfl
    · rw [hx_uhi]; ext r; simp [twoAgentOneZeroAlloc]
    · rw [hx_ulo]; ext r; simp [twoAgentOneZeroAlloc, Ne.symm ha_ne]
  rcases hcov4 i with hi | hi | hi | hi <;> rcases hcov4 j with hj | hj | hj | hj
  · rw [hi, hj] at hlt; linarith [hpos u_hi k]
  · exfalso
    have hxk' : 1 ≤ twoAgentOneZeroAlloc a_hi 1 M₁ d a_lo k := by
      rw [← hx_match_A a_lo]; dsimp [a_lo]; rw [← hj]; exact hxk
    have he := hAA_efx a_hi a_lo k hxk'
    change typeVal (w u_hi) (twoAgentOneZeroAlloc a_hi 1 M₁ d a_lo) - w u_hi k ≤
      typeVal (w u_hi) (twoAgentOneZeroAlloc a_hi 1 M₁ d a_hi) at he
    rw [← hx_match_A a_lo, ← hx_match_A a_hi] at he
    dsimp [a_lo, a_hi] at he
    rw [hi, hj] at hlt; linarith
  · -- `u_hi → b_hi`:
    left
    rw [hj, hx_bhi] at hxk
    rw [hi, hj, hx_uhi, hx_bhi] at hlt
    fin_cases k <;> simp at hxk
    refine ⟨hxk, Or.inl ?_⟩
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hc : ((c_hi - 1 : ℕ) : ℤ) = (c_hi : ℤ) - 1 := by omega
    dsimp [c_hi] at hc hlt; rw [hc]; nlinarith
  · -- `u_hi → b_lo`:
    left
    rw [hj, hx_blo] at hxk
    rw [hi, hj, hx_uhi, hx_blo] at hlt
    fin_cases k <;> simp at hxk
    have hhi_pos : 1 ≤ c_hi := by omega
    refine ⟨hhi_pos, Or.inl ?_⟩
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hle : (c_lo : ℤ) - 1 ≤ ((c_hi - 1 : ℕ) : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (hpos u_hi 2))
    dsimp [c_hi] at hm; nlinarith
  · exfalso
    have hxk' : 1 ≤ twoAgentOneZeroAlloc a_hi 1 M₁ d a_hi k := by
      rw [← hx_match_A a_hi]; dsimp [a_hi]; rw [← hj]; exact hxk
    have he := hAA_efx a_lo a_hi k hxk'
    change typeVal (w u_lo) (twoAgentOneZeroAlloc a_hi 1 M₁ d a_hi) - w u_lo k ≤
      typeVal (w u_lo) (twoAgentOneZeroAlloc a_hi 1 M₁ d a_lo) at he
    rw [← hx_match_A a_hi, ← hx_match_A a_lo] at he
    dsimp [a_hi, a_lo] at he
    rw [hi, hj] at hlt; linarith
  · rw [hi, hj] at hlt; linarith [hpos u_lo k]
  · -- `u_lo → b_hi`:
    left
    rw [hj, hx_bhi] at hxk
    rw [hi, hj, hx_ulo, hx_bhi] at hlt
    fin_cases k <;> simp at hxk
    refine ⟨hxk, Or.inr ?_⟩
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hc : ((c_hi - 1 : ℕ) : ℤ) = (c_hi : ℤ) - 1 := by omega
    dsimp [c_hi] at hc hlt; rw [hc]; nlinarith
  · -- `u_lo → b_lo`:
    left
    rw [hj, hx_blo] at hxk
    rw [hi, hj, hx_ulo, hx_blo] at hlt
    fin_cases k <;> simp at hxk
    refine ⟨by omega, Or.inr ?_⟩
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hle : (c_lo : ℤ) - 1 ≤ ((c_hi - 1 : ℕ) : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (hpos u_lo 2))
    dsimp [c_hi] at hm; nlinarith
  · -- `b_hi → u_hi`:
    right
    refine ⟨b_hi, Or.inl rfl, ?_⟩
    dsimp; simp only [↓reduceIte]
    rw [hj, hx_uhi] at hxk
    rw [hi, hj, hx_bhi, hx_uhi] at hlt
    fin_cases k
    · right; left
      rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
      exact lt_of_lt_of_le (by linarith) (le_refl _)
    · simp at hxk
      right; right
      refine ⟨hxk, ?_⟩
      rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
      have hc : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      change (((M₂ + 1) / 2 : ℕ) : ℤ) * w b_hi 2 < w b_hi 0 + ((d - 1 : ℕ) : ℤ) * w b_hi 1
      rw [hc]; nlinarith
    · simp at hxk
  · -- `b_hi → u_lo`:
    right
    refine ⟨b_hi, Or.inl rfl, ?_⟩
    dsimp; simp only [↓reduceIte]
    rw [hj, hx_ulo] at hxk
    rw [hi, hj, hx_bhi, hx_ulo] at hlt
    fin_cases k <;> simp at hxk
    left
    refine ⟨hxk, ?_⟩
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hc : ((M₁ - d - 1 : ℕ) : ℤ) = ((M₁ - d : ℕ) : ℤ) - 1 := by omega
    change (((M₂ + 1) / 2 : ℕ) : ℤ) * w b_hi 2 < ((M₁ - d - 1 : ℕ) : ℤ) * w b_hi 1
    rw [hc]; nlinarith
  · rw [hi, hj] at hlt; linarith [hpos b_hi k]
  · exfalso
    rw [hj, hx_blo] at hxk
    rw [hi, hj, hx_bhi, hx_blo] at hlt
    fin_cases k <;> simp at hxk
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hle : (c_lo : ℤ) - 1 ≤ (c_hi : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (hpos b_hi 2))
    nlinarith
  · -- `b_lo → u_hi`:
    right
    refine ⟨b_lo, Or.inr rfl, ?_⟩
    dsimp; simp only [Ne.symm hb_ne, ↓reduceIte]
    rw [hj, hx_uhi] at hxk
    rw [hi, hj, hx_blo, hx_uhi] at hlt
    fin_cases k
    · right; left
      rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
      exact lt_of_lt_of_le (by linarith) (le_refl _)
    · simp at hxk
      right; right
      refine ⟨hxk, ?_⟩
      rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
      have hc : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      change ((M₂ / 2 : ℕ) : ℤ) * w b_lo 2 < w b_lo 0 + ((d - 1 : ℕ) : ℤ) * w b_lo 1
      rw [hc]; nlinarith
    · simp at hxk
  · -- `b_lo → u_lo`:
    right
    refine ⟨b_lo, Or.inr rfl, ?_⟩
    dsimp; simp only [Ne.symm hb_ne, ↓reduceIte]
    rw [hj, hx_ulo] at hxk
    rw [hi, hj, hx_blo, hx_ulo] at hlt
    fin_cases k <;> simp at hxk
    left
    refine ⟨hxk, ?_⟩
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hc : ((M₁ - d - 1 : ℕ) : ℤ) = ((M₁ - d : ℕ) : ℤ) - 1 := by omega
    change ((M₂ / 2 : ℕ) : ℤ) * w b_lo 2 < ((M₁ - d - 1 : ℕ) : ℤ) * w b_lo 1
    rw [hc]; nlinarith
  · exfalso
    rw [hj, hx_bhi] at hxk
    rw [hi, hj, hx_blo, hx_bhi] at hlt
    fin_cases k <;> simp at hxk
    rw [typeVal_fin3, typeVal_fin3] at hlt; simp at hlt
    have hle : (c_hi : ℤ) - 1 ≤ (c_lo : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (hpos b_lo 2))
    nlinarith
  · rw [hi, hj] at hlt; linarith [hpos b_lo k]

/-- **Zero `A → B` Cross-Envy in `2coal_AB` Whenever `M₂ ≤ M₁` and `1 ≤ M₁`**:
When `u_hi, u_lo ∈ A` (`w u_hi 2 < w u_hi 1`, `w u_lo 2 < w u_lo 1`), `1 ≤ M₁`, and `M₂ ≤ M₁`,
neither `u_hi` nor `u_lo` ever envies `B` in `twoCoal_AB_efx0_or_cross_obs`, reducing failure of
`2coal_AB(d)` for every `d ∈ [d_sell, d_buy]` purely to `B → A` cross-envy. -/
theorem twoCoal_AB_no_A_to_B_of_M2_le_M1
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    {u_hi u_lo b_hi b_lo : Fin 4}
    (hu_pair : (u_hi = 0 ∧ u_lo = 1) ∨ (u_hi = 1 ∧ u_lo = 0))
    (hb_pair : (b_hi = 2 ∧ b_lo = 3) ∨ (b_hi = 3 ∧ b_lo = 2))
    (hratio : w u_lo 0 * w u_hi 1 ≤ w u_hi 0 * w u_lo 1)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM21 : M₂ ≤ M₁) :
    let t_hi : ℕ := (w u_hi 0 / w u_hi 1).toNat
    let t_lo : ℕ := (w u_lo 0 / w u_lo 1).toNat
    let d_sell : ℕ := (M₁ - min M₁ t_hi) / 2
    let d_buy : ℕ := (M₁ - min M₁ t_lo) / 2
    d_sell ≤ d_buy ∧ 2 * d_buy ≤ M₁ ∧
    ∀ d : ℕ, d_sell ≤ d → d ≤ d_buy →
      (∃ x : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
        IsTypeCountEFX0 w x) ∨
      (∃ b : Fin 4, (b = b_hi ∨ b = b_lo) ∧
        let cb : ℕ := if b = b_hi then (M₂ + 1) / 2 else M₂ / 2
        (1 ≤ M₁ - d ∧ (cb : ℤ) * w b 2 < ((M₁ - d - 1 : ℕ) : ℤ) * w b 1) ∨
        ((cb : ℤ) * w b 2 < (d : ℤ) * w b 1) ∨
        (1 ≤ d ∧ (cb : ℤ) * w b 2 < w b 0 + ((d - 1 : ℕ) : ℤ) * w b 1)) := by
  intro t_hi t_lo d_sell d_buy
  obtain ⟨hds_le, h2db, hmain⟩ :=
    twoCoal_AB_efx0_or_cross_obs hpos hu_pair hb_pair hratio M₁ M₂
  have huhi_21 : w u_hi 2 < w u_hi 1 := by
    rcases hu_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hulo_21 : w u_lo 2 < w u_lo 1 := by
    rcases hu_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  refine ⟨hds_le, h2db, ?_⟩
  intro d hd_lo hd_hi
  have h2d : 2 * d ≤ M₁ := le_trans (Nat.mul_le_mul_left 2 hd_hi) h2db
  rcases hmain d hd_lo hd_hi with hefx | ⟨hchi_pos, huhi_lt | hulo_lt⟩ | hBA
  · exact Or.inl hefx
  · -- Impossible: `u_hi` has internal 2-agent `EFX₀` value `≥ (M₁ - d - 1) * w u_hi 1`:
    exfalso
    let αA := {i : Fin 4 // i = 0 ∨ i = 1}
    let wA : αA → Fin 3 → ℤ := fun a k => w a.1 k
    have hwA_nn : IsNonnegTypeProfile wA := fun a k => le_of_lt (hpos a.1 k)
    have hu_hi_mem : u_hi = 0 ∨ u_hi = 1 := by
      rcases hu_pair with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    have hu_lo_mem : u_lo = 0 ∨ u_lo = 1 := by
      rcases hu_pair with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
    let a_hi : αA := ⟨u_hi, hu_hi_mem⟩
    let a_lo : αA := ⟨u_lo, hu_lo_mem⟩
    have ha_ne : a_hi ≠ a_lo := by
      intro h
      have hv : u_hi = u_lo := congrArg Subtype.val h
      rcases hu_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2] at hv; exact absurd hv (by decide))
    have ha_cov : ∀ a : αA, a = a_hi ∨ a = a_lo := by
      rintro ⟨i, hi⟩
      rcases hu_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi with rfl | rfl
      · left; apply Subtype.ext; exact h1.symm
      · right; apply Subtype.ext; exact h2.symm
      · right; apply Subtype.ext; exact h2.symm
      · left; apply Subtype.ext; exact h1.symm
    obtain ⟨_, _, hA_efx⟩ := isTypeCountEFX0_twoAgentOneZeroAlloc hwA_nn ha_ne ha_cov
      (typ := 1) (by decide) (hpos u_hi 1) (hpos u_lo 1) hratio M₁
    have hM1d_pos : 1 ≤ M₁ - d := by
      clear hd_lo hd_hi hds_le h2db hmain d_sell d_buy t_hi t_lo; omega
    have hlo_b : twoAgentOneZeroAlloc a_hi 1 M₁ d a_lo = fun k => if k = 1 then M₁ - d else 0 := by
      ext k; unfold twoAgentOneZeroAlloc; simp [Ne.symm ha_ne]
    have hhi_b : twoAgentOneZeroAlloc a_hi 1 M₁ d a_hi =
        fun k => if k = 0 then 1 else if k = 1 then d else 0 := by
      ext k; unfold twoAgentOneZeroAlloc; simp
    have he := hA_efx d hd_lo hd_hi a_hi a_lo 1 (by rw [hlo_b]; simpa using hM1d_pos)
    change typeVal (w u_hi) (twoAgentOneZeroAlloc a_hi 1 M₁ d a_lo) - w u_hi 1 ≤
      typeVal (w u_hi) (twoAgentOneZeroAlloc a_hi 1 M₁ d a_hi) at he
    rw [hlo_b, hhi_b, typeVal_fin3, typeVal_fin3] at he
    simp at he
    clear hd_lo hd_hi hds_le h2db hmain hA_efx d_sell d_buy t_hi t_lo
    have hcnt : ((M₂ + 1) / 2 - 1 : ℕ) ≤ M₁ - d - 1 := by omega
    have h1 : (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_hi 2 ≤ (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_hi 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt huhi_21) (Nat.cast_nonneg _)
    have h2 : (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_hi 1 ≤ ((M₁ - d - 1 : ℕ) : ℤ) * w u_hi 1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (le_of_lt (hpos u_hi 1))
    have h3 : ((M₁ - d - 1 : ℕ) : ℤ) = ((M₁ - d : ℕ) : ℤ) - 1 := by omega
    rw [h3] at h2; nlinarith
  · -- Impossible: `M₁ - d ≥ (M₂ + 1) / 2 - 1` and `w u_lo 1 > w u_lo 2`:
    exfalso
    clear hd_lo hd_hi hds_le h2db hmain d_sell d_buy t_hi t_lo
    have hcnt : ((M₂ + 1) / 2 - 1 : ℕ) ≤ M₁ - d := by omega
    have h1 : (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_lo 2 ≤ (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_lo 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt hulo_21) (Nat.cast_nonneg _)
    have h2 : (((M₂ + 1) / 2 - 1 : ℕ) : ℤ) * w u_lo 1 ≤ ((M₁ - d : ℕ) : ℤ) * w u_lo 1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (le_of_lt (hpos u_lo 1))
    linarith
  · exact Or.inr hBA

/-- Generic discrete threshold walk helper on `ℕ`: if `P 0` holds and `¬ P K` for `1 ≤ K`,
there exists `k ∈ [1..K]` with `P (k - 1)` and `¬ P k`. -/
lemma exists_first_false_step {P : ℕ → Prop} [DecidablePred P]
    {K : ℕ} (hK : 1 ≤ K) (h0 : P 0) (hnotK : ¬ P K) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ P (k - 1) ∧ ¬ P k := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨1, le_refl 1, le_refl 1, h0, hnotK⟩
    · by_cases hPm : P m
      · exact ⟨m + 1, by omega, le_refl _, hPm, hnotK⟩
      · rcases ih (by omega) hPm with ⟨k, hk1, hkm, hprev, hnotk⟩
        exact ⟨k, hk1, by omega, hprev, hnotk⟩

/-- **1D Concentrated Walk (`conc(d₂) = (M₁ - d₂, d₂, 0)`) `obs_cap0` Exit Threshold Theorem**:
Whenever `2 ≤ M₁ ≤ M₂` on a `β`-sorted `|A| = 2` profile with `1 < |N₀|`, either some two-slot
partition `(M₁ - d₂, d₂, 0)` (`0 ≤ d₂ ≤ M₁ / 2`) produces an `IsTypeCountEFX0 w` allocation, or
there exists a threshold `d₂* ∈ [1 .. M₁ / 2]` such that:
1. the preceding step `d₂* - 1` fails via `c = 0` on the top type-`1` bundle (`b2_sing_efx0_or_cj0_obs`
   if `d₂* = 1`, or `s₀' ∈ {0, 1}` `obs_cap0` at `(M₁ + 1 - d₂*, d₂* - 1, 0)` if `2 ≤ d₂*`); and
2. at `d₂*`, `(M₁ - d₂*, d₂*, 0)` exits `obs_cap0`, landing in `s₀ ∈ {2, 3}`, or `s₀ ∈ {0, 1}` with
   `obs_k0`, or `s₀ ∈ {0, 1}` with `2 ≤ d₂*` and `obs_b`. -/
theorem exists_conc_cap0_exit_threshold
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM : M₁ ≤ M₂) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ d₂ : ℕ, 1 ≤ d₂ ∧ d₂ ≤ M₁ / 2 ∧
      ((d₂ = 1 ∧ ∃ (s₀ u₁ u₂ u₃ : Fin 4) (c : Fin 4 → ℕ),
          s₀ ≠ u₁ ∧ s₀ ≠ u₂ ∧ s₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
          (u₁ = 0 ∨ u₁ = 1) ∧ (∑ i : Fin 4, c i = M₂) ∧ c u₁ = 0 ∧
          c s₀ ≤ c u₂ ∧ c s₀ ≤ c u₃ ∧ (c u₂ ≤ c u₃ + 1 ∧ c u₃ ≤ c u₂ + 1) ∧
          ∃ i : Fin 4, i ≠ u₁ ∧
            (if i = s₀ then w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 else (c i : ℤ) * w i 2) <
              ((M₁ - 1 : ℕ) : ℤ) * w i 1) ∨
       (2 ≤ d₂ ∧ ∃ (s₀' ap' b₁' b₂' : Fin 4) (P' : Fin 4 → ℤ) (c' : Fin 4 → ℕ),
          (s₀' = 0 ∨ s₀' = 1) ∧ ap' = (if s₀' = 0 then 1 else 0) ∧
          ((b₁' = 2 ∧ b₂' = 3) ∨ (b₁' = 3 ∧ b₂' = 2)) ∧
          w b₂' 1 * σ b₂' ≤ w b₁' 1 * σ b₁' ∧
          c' s₀' + c' ap' + c' b₁' + c' b₂' = M₂ ∧
          P' b₂' = 0 ∧ P' b₁' = ((d₂ - 1 : ℕ) : ℤ) * (w b₁' 1 * σ b₁') ∧
          (((M₁ - (d₂ - 1) : ℕ) : ℤ) - ((d₂ - 1 : ℕ) : ℤ)) * D ≤ P' ap' - P' b₁' ∧
          P' ap' ≤ P' b₁' + (((M₁ - (d₂ - 1) : ℕ) : ℤ) - ((d₂ - 1 : ℕ) : ℤ)) * (w ap' 1 * σ ap') ∧
          (∀ i j : Fin 4, 1 ≤ c' j → P' j + ((c' j - 1 : ℕ) : ℤ) * D ≤ P' i + (c' i : ℤ) * D) ∧
          c' ap' = 0 ∧
          ((w s₀' 0 + (c' s₀' : ℤ) * w s₀' 2 < ((M₁ - d₂ : ℕ) : ℤ) * w s₀' 1) ∨
           (((d₂ - 1 : ℕ) : ℤ) * w b₁' 1 + (c' b₁' : ℤ) * w b₁' 2 < ((M₁ - d₂ : ℕ) : ℤ) * w b₁' 1) ∨
           ((c' b₂' : ℤ) * w b₂' 2 < ((M₁ - d₂ : ℕ) : ℤ) * w b₂' 1)))) ∧
      ((∃ s₀ : Fin 4, (s₀ = 2 ∨ s₀ = 3) ∧
          ∀ a : Fin 4, (a = 0 ∨ a = 1) →
            w a 0 * σ a + ((M₁ - d₂ : ℕ) : ℤ) *
              (w (if a = 0 then 1 else 0) 1 * σ (if a = 0 then 1 else 0)) +
              (d₂ : ℤ) * (w 2 1 * σ 2) ≤
            w s₀ 0 * σ s₀ + ((M₁ - d₂ : ℕ) : ℤ) * (w 0 1 * σ 0) +
              (d₂ : ℤ) * (w 1 1 * σ 1)) ∨
       (∃ (s₀ ap b₁ b₂ : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
          (s₀ = 0 ∨ s₀ = 1) ∧ ap = (if s₀ = 0 then 1 else 0) ∧
          ((b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2)) ∧
          w b₂ 1 * σ b₂ ≤ w b₁ 1 * σ b₁ ∧
          c s₀ + c ap + c b₁ + c b₂ = M₂ ∧
          P b₂ = 0 ∧ P b₁ = (d₂ : ℤ) * (w b₁ 1 * σ b₁) ∧
          w b₂ 0 * σ b₂ ≤ P s₀ ∧ P s₀ ≤ w s₀ 0 * σ s₀ ∧
          (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
          (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
            P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
          ((1 ≤ c s₀ ∧
            ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
             (w b₂ 0 < w b₂ 2 ∧ (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) ∨
           (2 ≤ d₂ ∧ (c b₂ : ℤ) * w b₂ 2 < ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2))))) := by
  intro σ D
  by_cases hefx : ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x
  · exact Or.inl hefx
  right
  have hK_pos : 1 ≤ M₁ / 2 := by omega
  let Cap0At' : ℕ → Prop := fun k =>
    if k = 0 then True
    else k ≤ M₁ / 2 ∧
      ∃ (s₀' ap' b₁' b₂' : Fin 4) (P' : Fin 4 → ℤ) (c' : Fin 4 → ℕ),
        (s₀' = 0 ∨ s₀' = 1) ∧ ap' = (if s₀' = 0 then 1 else 0) ∧
        ((b₁' = 2 ∧ b₂' = 3) ∨ (b₁' = 3 ∧ b₂' = 2)) ∧
        w b₂' 1 * σ b₂' ≤ w b₁' 1 * σ b₁' ∧
        c' s₀' + c' ap' + c' b₁' + c' b₂' = M₂ ∧
        P' b₂' = 0 ∧ P' b₁' = (k : ℤ) * (w b₁' 1 * σ b₁') ∧
        w b₂' 0 * σ b₂' ≤ P' s₀' ∧
        P' s₀' ≤ P' b₁' + w s₀' 0 * σ s₀' - (k : ℤ) * (w s₀' 1 * σ s₀') ∧
        (((M₁ - k : ℕ) : ℤ) - (k : ℤ)) * D ≤ P' ap' - P' b₁' ∧
        P' ap' ≤ P' b₁' + (((M₁ - k : ℕ) : ℤ) - (k : ℤ)) * (w ap' 1 * σ ap') ∧
        (∀ i j : Fin 4, 1 ≤ c' j → P' j + ((c' j - 1 : ℕ) : ℤ) * D ≤ P' i + (c' i : ℤ) * D) ∧
        c' ap' = 0 ∧
        ((w s₀' 0 + (c' s₀' : ℤ) * w s₀' 2 < ((M₁ - k - 1 : ℕ) : ℤ) * w s₀' 1) ∨
         ((k : ℤ) * w b₁' 1 + (c' b₁' : ℤ) * w b₁' 2 < ((M₁ - k - 1 : ℕ) : ℤ) * w b₁' 1) ∨
         (((0 : ℕ) : ℤ) * w b₂' 1 + (c' b₂' : ℤ) * w b₂' 2 < ((M₁ - k - 1 : ℕ) : ℤ) * w b₂' 1))
  have hnot_top : ¬ Cap0At' (M₁ / 2) := by
    have hK_ne0 : M₁ / 2 ≠ 0 := by omega
    dsimp [Cap0At']
    simp only [hK_ne0, ↓reduceIte]
    rintro ⟨_, s₀', ap', b₁', b₂', P', c', _, _, hb_pair', hβ_b21', hc_sum', hPb2', hPb1',
      hPs0_ge', hPs0_ub', _, _, hc_water', hcap0', hobs'⟩
    have hb1_B : w b₁' 1 < w b₁' 2 := by
      rcases hb_pair' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hb2_B : w b₂' 1 < w b₂' 2 := by
      rcases hb_pair' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    exact pair_s0A_no_obs_cap0 hpos hK_pos (d₁ := M₁ - M₁ / 2) (by omega) (by omega) (by omega)
      hb1_B hb2_B hβ_b21' hc_sum' hPb2' hPb1' hPs0_ge' hPs0_ub' hc_water' ⟨hcap0', hobs'⟩
  obtain ⟨d₂, hd2_1, hd2_hi, hprev, hnot_cur⟩ :=
    exists_first_false_step (P := Cap0At') hK_pos (by simp [Cap0At']) hnot_top
  refine ⟨d₂, hd2_1, hd2_hi, ?_, ?_⟩
  · by_cases hd2_eq1 : d₂ = 1
    · left
      refine ⟨hd2_eq1, ?_⟩
      rcases b2_sing_efx0_or_cj0_obs (M₁ := M₁) hpos h0A h1A h2B h3B hN₀ (by omega) M₂ with hx | hsing
      · exact False.elim (hefx hx)
      · exact hsing
    · right
      have hd2_ge2 : 2 ≤ d₂ := by omega
      have hdm1_ne0 : d₂ - 1 ≠ 0 := by omega
      dsimp [Cap0At'] at hprev
      simp only [hdm1_ne0, ↓reduceIte] at hprev
      rcases hprev with ⟨_, s₀', ap', b₁', b₂', P', c', hs0', hap', hb', hβ', hcs',
        hPb2', hPb1', _, _, hgap', hub', hwt', hcap0', hobs'⟩
      have hidx : M₁ - (d₂ - 1) - 1 = M₁ - d₂ := by omega
      rw [hidx] at hobs'
      simp only [zero_mul, zero_add] at hobs'
      exact ⟨hd2_ge2, s₀', ap', b₁', b₂', P', c', hs0', hap', hb', hβ', hcs',
        hPb2', hPb1', hgap', hub', hwt', hcap0', hobs'⟩
  · -- At `d₂`, run `b2_s0A_dichotomy` on `(M₁ - d₂, d₂, 0)` and rule out `obs_cap0` via `hnot_cur`:
    rcases b2_s0A_dichotomy (M₁ := M₁) hpos h0A h1A h2B h3B hβ10 hβ32 hN₀
      (d₁ := M₁ - d₂) (d₂ := d₂) (d₃ := 0)
      (Nat.zero_le _) (by omega) hd2_1 (Or.inl rfl) (by omega) M₂ with
      hx | ⟨s₀, hs0_B, hwelfB, _⟩ |
      ⟨s₀, ap, b₁, b₂, P, c, hs0_A, hap, hb_pair, hβ_b21, hc_sum, hPb2, hPb1,
        hPap_gap, _, hPs0_ub, hPs0_ge, hPs0_ub_b1, _, hPap_ub, _, _, _, hc_water, hc_prio, hobs⟩
    · exact False.elim (hefx hx)
    · left
      refine ⟨s₀, hs0_B, ?_⟩
      intro a ha
      have hw := hwelfB a ha
      simp only [Nat.cast_zero, zero_mul, add_zero] at hw
      exact hw
    · simp only [Nat.cast_zero, zero_mul, sub_zero] at hPb2 hPb1
      rw [hPb2, zero_add] at hPb1
      rcases hobs with hk0 | hcap0 | ⟨⟨_, hd2_2, hobsb⟩ | ⟨hd3_1, _⟩⟩
      · right
        refine ⟨s₀, ap, b₁, b₂, P, c, hs0_A, hap, hb_pair, hβ_b21, hc_sum, hPb2, hPb1,
          hPs0_ge, hPs0_ub, hc_water, hc_prio, Or.inl ?_⟩
        rcases hk0 with ⟨hc1, h1 | ⟨h2, h2lt⟩⟩
        · exact ⟨hc1, Or.inl h1⟩
        · simp only [Nat.cast_zero, zero_mul, zero_add] at h2lt
          exact ⟨hc1, Or.inr ⟨h2, h2lt⟩⟩
      · exfalso
        have hd2_ne0 : d₂ ≠ 0 := by omega
        apply hnot_cur
        dsimp [Cap0At']
        simp only [hd2_ne0, ↓reduceIte]
        exact ⟨hd2_hi, s₀, ap, b₁, b₂, P, c, hs0_A, hap, hb_pair, hβ_b21, hc_sum, hPb2, hPb1,
          hPs0_ge, hPs0_ub_b1, hPap_gap, hPap_ub, hc_water, hcap0.1, hcap0.2⟩
      · right
        exact ⟨s₀, ap, b₁, b₂, P, c, hs0_A, hap, hb_pair, hβ_b21, hc_sum, hPb2, hPb1,
          hPs0_ge, hPs0_ub, hc_water, hc_prio, Or.inr ⟨hd2_2, hobsb⟩⟩
      · omega

/-- **Master `m₀ = 1` (`1 < |N₀|`) Reduction to `β`-Sorted `|A| = 2` (`3 ≤ M₁ ≤ M₂`)**:
Combines `one_zero_reduces_to_sorted_m1_le_m2` (`SubfavSymmetryWaterfill`),
`beta_sorted_ab_structure` (`OneZeroComplete`), and `exists_one_zero_of_cardA_eq_three` /
`exists_one_zero_of_cardA_eq_one` (`OneZeroSkewed`) to reduce all `m 0 = 1` four-agent strict-order
profiles (`max_worst ≤ 2`, `1 < |N₀|`) exclusively to `β`-sorted `|A| = 2` (`A = {0, 1}`,
`B = {2, 3}`) with `3 ≤ M₁ ≤ M₂`, `hunf`, and `hlow`. -/
theorem one_zero_reduces_to_cardA_eq_two
    (hcardA2 : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      w 0 2 < w 0 1 → w 1 2 < w 1 1 → w 2 1 < w 2 2 → w 3 1 < w 3 2 →
      3 ≤ M₁ → M₁ ≤ M₂ →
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
  refine one_zero_reduces_to_sorted_m1_le_m2 (fun wS M₁ M₂ hposS hstrictS hmwS hN₀S hA1 hA3
    hM₁ hM₁₂ hβ32 hβ21 hβ10 hunfS hlowS => ?_) hpos hstrict hmw hm0 hm0_lt
  obtain ⟨_, _, _, _, _, hAB_sum, hcases⟩ :=
    beta_sorted_ab_structure hposS hstrictS hA1 hA3 hβ32 hβ21 hβ10
  rcases hcases with ⟨_, h0, h1, h2, h3⟩ | ⟨hA2, h0, h1, h2, h3⟩ | ⟨_, h0, h1, h2, h3⟩
  · exact exists_one_zero_of_cardA_eq_three hposS hstrictS (by omega) h0 h1 h2 h3 M₁ M₂
  · have hB2 : (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2)).card = 2 := by omega
    rw [hA2, hB2] at hlowS
    exact hcardA2 wS M₁ M₂ hposS hstrictS hmwS hN₀S h0 h1 h2 h3 hM₁ hM₁₂ hβ32 hβ21 hβ10 hunfS hlowS
  · exact exists_one_zero_of_cardA_eq_one hposS hstrictS (by omega) h0 h1 h2 h3 M₁ M₂

/-- **Impossibility of `obs_k0` on `(d₁, 1, 0)` in `s₀ ∈ A` (`1 < |N₀|`)**:
At `d₂ = 1, d₃ = 0` (`1 ≤ d₁`), the `s₀ ∈ {0, 1}` branch of `b2_s0A_dichotomy` can never fail via
`obs_k0`: priority `hc_prio b₂ s₀` with `0 < w b₂ 0 * σ b₂ ≤ P s₀` rules out `c b₂ < c s₀`, while
`c b₁ < c s₀` forces `P s₀ < w b₁ 1 * σ b₁ < D` (hence `b₁, b₂ ∉ N₀`) and combines with `hPs0_lb`
and `hw_s0_ap` to push either `s₀` or `ap` out of `N₀`, contradicting `1 < |N₀|`. -/
lemma conc_d2_eq_one_s0A_no_obs_k0
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {d₁ : ℕ}
    {s₀ ap b₁ b₂ : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_A : s₀ = 0 ∨ s₀ = 1)
    (hap : ap = if s₀ = 0 then 1 else 0)
    (hb_pair : (b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2))
    (hPb2 : P b₂ = 0)
    (hPb1 : P b₁ = w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2))
    (hPs0_lb :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      min (P b₁ + w s₀ 0 * σ s₀ - w s₀ 1 * σ s₀)
        (P b₁ + ((d₁ : ℤ) - 1) * (w ap 1 * σ ap) +
          w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) ≤ P s₀)
    (hPs0_ge : w b₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2) ≤ P s₀)
    (hw_s0_ap :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w ap 0 * σ ap + (d₁ : ℤ) * (w s₀ 1 * σ s₀) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap))
    (hc_prio : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) + 1 ≤
        P i + (c i : ℤ) * (∏ l : Fin 4, w l 2)) :
    ¬ (1 ≤ c s₀ ∧
      ((w b₁ 0 < w b₁ 2 ∧ w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
       (w b₂ 0 < w b₂ 2 ∧ (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) := by
  rintro ⟨hcs0, hbranch⟩
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hs0_21 : w s₀ 2 < w s₀ 1 := by rcases hs0_A with rfl | rfl <;> assumption
  have hb1_12 : w b₁ 1 < w b₁ 2 := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hb2_12 : w b₂ 1 < w b₂ 2 := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hcov : ∀ z : Fin 4, z = s₀ ∨ z = ap ∨ z = b₁ ∨ z = b₂ := by
    intro z
    rcases hs0_A with hs | hs <;> rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      (rw [hap, hs, hb1, hb2]; fin_cases z <;> simp)
  rcases hbranch with ⟨hb1_02, hb1_lt⟩ | ⟨_, hb2_lt⟩
  · have hcb1_lt : (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2 := by
      linarith [hpos b₁ 1]
    have hcb1_lt' : (c b₁ : ℤ) < (c s₀ : ℤ) :=
      lt_of_mul_lt_mul_right hcb1_lt (le_of_lt (hpos b₁ 2))
    have hcb1_le : (c b₁ : ℤ) ≤ ((c s₀ - 1 : ℕ) : ℤ) := by omega
    have hcb1_D : (c b₁ : ℤ) * D ≤ ((c s₀ - 1 : ℕ) : ℤ) * D :=
      mul_le_mul_of_nonneg_right hcb1_le (le_of_lt hD_pos)
    have hpr1 := hc_prio b₁ s₀ hb1_12 (le_of_lt hs0_21) hcs0
    change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D + 1 ≤ P b₁ + (c b₁ : ℤ) * D at hpr1
    have hPs0_lt_Pb1 : P s₀ < P b₁ := by linarith
    have hPb1_lt_D : P b₁ < D := by
      rw [hPb1, ← hσD b₁]
      exact mul_lt_mul_of_pos_right hb1_12 (hσ_pos b₁)
    have hb2_02 : w b₂ 0 < w b₂ 2 := by
      have h1 : w b₂ 0 * σ b₂ < w b₂ 2 * σ b₂ := by
        rw [hσD b₂]; linarith [hPs0_ge, hPs0_lt_Pb1, hPb1_lt_D]
      exact lt_of_mul_lt_mul_right h1 (le_of_lt (hσ_pos b₂))
    let N₀ : Finset (Fin 4) :=
      Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
    change 1 < N₀.card at hN₀
    have hb1_not : b₁ ∉ N₀ := by
      intro hm; linarith [(Finset.mem_filter.mp hm).2.2]
    have hb2_not : b₂ ∉ N₀ := by
      intro hm; linarith [(Finset.mem_filter.mp hm).2.2]
    change min (P b₁ + w s₀ 0 * σ s₀ - w s₀ 1 * σ s₀)
      (P b₁ + ((d₁ : ℤ) - 1) * (w ap 1 * σ ap) +
        w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) ≤ P s₀ at hPs0_lb
    change w ap 0 * σ ap + (d₁ : ℤ) * (w s₀ 1 * σ s₀) ≤
      w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) at hw_s0_ap
    rcases min_cases (P b₁ + w s₀ 0 * σ s₀ - w s₀ 1 * σ s₀)
        (P b₁ + ((d₁ : ℤ) - 1) * (w ap 1 * σ ap) +
          w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hPs0_lb
      have hs0_lt : w s₀ 0 * σ s₀ < w s₀ 1 * σ s₀ := by linarith
      have hs0_01 : w s₀ 0 < w s₀ 1 :=
        lt_of_mul_lt_mul_right hs0_lt (le_of_lt (hσ_pos s₀))
      have hs0_not : s₀ ∉ N₀ := by
        intro hm; linarith [(Finset.mem_filter.mp hm).2.1]
      have hsub : N₀ ⊆ {ap} := by
        intro z hz
        rcases hcov z with rfl | rfl | rfl | rfl
        · exact False.elim (hs0_not hz)
        · simp
        · exact False.elim (hb1_not hz)
        · exact False.elim (hb2_not hz)
      have hcard := Finset.card_le_card hsub
      simp at hcard; omega
    · rw [hmin] at hPs0_lb
      have hap_lt : w ap 0 * σ ap < w ap 1 * σ ap := by linarith
      have hap_01 : w ap 0 < w ap 1 :=
        lt_of_mul_lt_mul_right hap_lt (le_of_lt (hσ_pos ap))
      have hap_not : ap ∉ N₀ := by
        intro hm; linarith [(Finset.mem_filter.mp hm).2.1]
      have hsub : N₀ ⊆ {s₀} := by
        intro z hz
        rcases hcov z with rfl | rfl | rfl | rfl
        · simp
        · exact False.elim (hap_not hz)
        · exact False.elim (hb1_not hz)
        · exact False.elim (hb2_not hz)
      have hcard := Finset.card_le_card hsub
      simp at hcard; omega
  · have hαb2_pos : 0 < w b₂ 0 * σ b₂ := mul_pos (hpos b₂ 0) (hσ_pos b₂)
    have hpr2 := hc_prio b₂ s₀ hb2_12 (le_of_lt hs0_21) hcs0
    change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D + 1 ≤ P b₂ + (c b₂ : ℤ) * D at hpr2
    rw [hPb2, zero_add] at hpr2
    have hlt_D : ((c s₀ - 1 : ℕ) : ℤ) * D < (c b₂ : ℤ) * D := by linarith [hPs0_ge]
    have hlt_c : ((c s₀ - 1 : ℕ) : ℤ) < (c b₂ : ℤ) :=
      lt_of_mul_lt_mul_right hlt_D (le_of_lt hD_pos)
    have hcs0_le : (c s₀ : ℤ) ≤ (c b₂ : ℤ) := by omega
    have hmul : (c s₀ : ℤ) * w b₂ 2 ≤ (c b₂ : ℤ) * w b₂ 2 :=
      mul_le_mul_of_nonneg_right hcs0_le (le_of_lt (hpos b₂ 2))
    linarith

/-- **Even-`M₂` Balanced-Top `s₀ ∈ A` `obs_b` Parity & Surplus Bound Lemma**:
At any near-balanced 3-slot partition `(d₁, d₂, d₃)` (`1 ≤ d₃ ≤ d₂ ≤ d₁ ≤ d₃ + 1`) with
`M₂ % 2 = 0`, whenever the `s₀ ∈ {0, 1}` branch of `b2_s0A_dichotomy` fails via `obs_b`
(`(c b₁ + c b₂) % 2 = 1` and `d₂ = d₃ + 1 → c b₂ = c b₁ + 1 ∧ 2 * w b₁ 1 < w b₁ 2`):
1. `c b₂ = c b₁ + 1`, `c b₁ + 1 ≤ M₂ / 2`, and `c b₂ ≤ M₂ / 2`;
2. `(c s₀ + c ap) % 2 = 1`, so `1 ≤ c s₀ ∨ 1 ≤ c ap`;
3. if `1 ≤ c s₀`, then `P s₀ < P b₁ + ((M₂ / 2 - 1 : ℕ) : ℤ) * D` and at least one `a ∈ {s₀, ap}`
   satisfies `w a 0 * σ a < (d₂ : ℤ) * (w a 1 * σ a) + ((M₂ / 2 - 1 : ℕ) : ℤ) * D`;
4. if `1 ≤ c ap`, then `P ap < P b₁ + ((M₂ / 2 - 1 : ℕ) : ℤ) * D`, forcing `d₁ = d₂` and
   `c ap = 1` whenever `c b₁ = M₂ / 2 - 1` (i.e. `c s₀ + c ap = 1`). -/
lemma bal_top_s0A_even_M2_obs_b_bounds
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {d₁ d₂ d₃ M₂ : ℕ} (_hd3 : 1 ≤ d₃) (hd32 : d₃ ≤ d₂) (hd21 : d₂ ≤ d₁) (hd13 : d₁ ≤ d₃ + 1)
    (hM₂_pos : 2 ≤ M₂) (hM₂_even : M₂ % 2 = 0)
    {s₀ ap b₁ b₂ : Fin 4} {P : Fin 4 → ℤ} {c : Fin 4 → ℕ}
    (hs0_21 : w s₀ 2 < w s₀ 1) (hap_21 : w ap 2 < w ap 1)
    (hb1_12 : w b₁ 1 < w b₁ 2) (hb2_12 : w b₂ 1 < w b₂ 2)
    (hc_sum : c s₀ + c ap + c b₁ + c b₂ = M₂)
    (_hPb2 : P b₂ = (d₃ : ℤ) * (w b₂ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₂, w l 2)))
    (hPb1 : P b₁ = P b₂ + ((d₂ : ℤ) - (d₃ : ℤ)) *
      (w b₁ 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₁, w l 2)))
    (hPap_gap : ((d₁ : ℤ) - (d₂ : ℤ)) * (∏ l : Fin 4, w l 2) ≤ P ap - P b₁)
    (hPs0_lb :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      min (P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀))
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) +
          w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) ≤ P s₀)
    (hw_s0_ap :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w ap 0 * σ ap + (d₁ : ℤ) * (w s₀ 1 * σ s₀) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap))
    (hc_water : ∀ i j : Fin 4, 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) ≤ P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
    (hc_prio : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 2) + 1 ≤
        P i + (c i : ℤ) * (∏ l : Fin 4, w l 2))
    (hobs_b : (c b₁ + c b₂) % 2 = 1 ∧
      (d₂ = d₃ + 1 → c b₂ = c b₁ + 1 ∧ 2 * w b₁ 1 < w b₁ 2)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (c b₂ = c b₁ + 1 ∨ (d₂ = d₃ ∧ c b₁ = c b₂ + 1)) ∧
    min (c b₁) (c b₂) + 1 ≤ M₂ / 2 ∧
    max (c b₁) (c b₂) ≤ M₂ / 2 ∧
    (c s₀ + c ap) % 2 = 1 ∧
    (1 ≤ c s₀ →
      P s₀ < P b₁ + ((M₂ / 2 - 1 : ℕ) : ℤ) * D ∧
      ((w s₀ 0 * σ s₀ < (d₂ : ℤ) * (w s₀ 1 * σ s₀) + ((M₂ / 2 - 1 : ℕ) : ℤ) * D) ∨
       (w ap 0 * σ ap < (d₂ : ℤ) * (w ap 1 * σ ap) + ((M₂ / 2 - 1 : ℕ) : ℤ) * D))) ∧
    (1 ≤ c ap →
      P ap < P b₁ + ((M₂ / 2 - 1 : ℕ) : ℤ) * D ∧
      (d₁ : ℤ) - (d₂ : ℤ) + ((c ap - 1 : ℕ) : ℤ) < ((M₂ / 2 - 1 : ℕ) : ℤ)) := by
  intro σ D
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hcb_step : c b₂ = c b₁ + 1 ∨ (d₂ = d₃ ∧ c b₁ = c b₂ + 1) := by
    by_cases hd23 : d₂ = d₃ + 1
    · exact Or.inl (hobs_b.2 hd23).1
    · have hd2_eq : d₂ = d₃ := by omega
      have hP_eq : P b₁ = P b₂ := by rw [hPb1, hd2_eq]; ring
      have hle1 : c b₁ ≤ c b₂ + 1 := by
        by_cases h1 : 1 ≤ c b₁
        · have hw := hc_water b₂ b₁ h1
          change P b₁ + ((c b₁ - 1 : ℕ) : ℤ) * D ≤ P b₂ + (c b₂ : ℤ) * D at hw
          rw [hP_eq] at hw
          have hmul : ((c b₁ - 1 : ℕ) : ℤ) * D ≤ (c b₂ : ℤ) * D := by linarith
          have hc : ((c b₁ - 1 : ℕ) : ℤ) ≤ (c b₂ : ℤ) :=
            le_of_mul_le_mul_right hmul hD_pos
          omega
        · omega
      have hle2 : c b₂ ≤ c b₁ + 1 := by
        by_cases h2 : 1 ≤ c b₂
        · have hw := hc_water b₁ b₂ h2
          change P b₂ + ((c b₂ - 1 : ℕ) : ℤ) * D ≤ P b₁ + (c b₁ : ℤ) * D at hw
          rw [hP_eq] at hw
          have hmul : ((c b₂ - 1 : ℕ) : ℤ) * D ≤ (c b₁ : ℤ) * D := by linarith
          have hc : ((c b₂ - 1 : ℕ) : ℤ) ≤ (c b₁ : ℤ) :=
            le_of_mul_le_mul_right hmul hD_pos
          omega
        · omega
      have hpar := hobs_b.1
      by_cases hEq : c b₂ = c b₁
      · rw [hEq] at hpar; omega
      · by_cases hLt : c b₂ = c b₁ + 1
        · exact Or.inl hLt
        · exact Or.inr ⟨hd2_eq, by omega⟩
  have hpar_A : (c s₀ + c ap) % 2 = 1 := by
    rcases hcb_step with h | ⟨_, h⟩
    · have : c s₀ + c ap = M₂ - (2 * c b₁ + 1) := by omega
      omega
    · have : c s₀ + c ap = M₂ - (2 * c b₂ + 1) := by omega
      omega
  have hmin_hi : min (c b₁) (c b₂) + 1 ≤ M₂ / 2 := by
    rcases hcb_step with h | ⟨_, h⟩ <;> omega
  have hmax_hi : max (c b₁) (c b₂) ≤ M₂ / 2 := by
    rcases hcb_step with h | ⟨_, h⟩ <;> omega
  have hprio_ub : ∀ a : Fin 4, w a 2 < w a 1 → 1 ≤ c a →
      P a + ((c a - 1 : ℕ) : ℤ) * D + 1 ≤ P b₁ + ((M₂ / 2 - 1 : ℕ) : ℤ) * D := by
    intro a ha21 hca
    rcases hcb_step with h | ⟨hd2_eq, h⟩
    · have hpr := hc_prio b₁ a hb1_12 (le_of_lt ha21) hca
      change P a + ((c a - 1 : ℕ) : ℤ) * D + 1 ≤ P b₁ + (c b₁ : ℤ) * D at hpr
      have hle : (c b₁ : ℤ) ≤ ((M₂ / 2 - 1 : ℕ) : ℤ) := by omega
      have hD : (c b₁ : ℤ) * D ≤ ((M₂ / 2 - 1 : ℕ) : ℤ) * D :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hD_pos)
      linarith
    · have hP_eq : P b₁ = P b₂ := by rw [hPb1, hd2_eq]; ring
      have hpr := hc_prio b₂ a hb2_12 (le_of_lt ha21) hca
      change P a + ((c a - 1 : ℕ) : ℤ) * D + 1 ≤ P b₂ + (c b₂ : ℤ) * D at hpr
      have hle : (c b₂ : ℤ) ≤ ((M₂ / 2 - 1 : ℕ) : ℤ) := by omega
      have hD : (c b₂ : ℤ) * D ≤ ((M₂ / 2 - 1 : ℕ) : ℤ) * D :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hD_pos)
      linarith
  refine ⟨hcb_step, hmin_hi, hmax_hi, hpar_A, ?_, ?_⟩
  · intro hcs0
    have hpr := hprio_ub s₀ hs0_21 hcs0
    have hnn : 0 ≤ ((c s₀ - 1 : ℕ) : ℤ) * D :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    have hPs0_ub : P s₀ < P b₁ + ((M₂ / 2 - 1 : ℕ) : ℤ) * D := by linarith
    refine ⟨hPs0_ub, ?_⟩
    change min (P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀))
      (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) +
        w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) ≤ P s₀ at hPs0_lb
    change w ap 0 * σ ap + (d₁ : ℤ) * (w s₀ 1 * σ s₀) ≤
      w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) at hw_s0_ap
    rcases min_cases (P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀))
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) +
          w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hPs0_lb
      left; linarith
    · rw [hmin] at hPs0_lb
      right; linarith
  · intro hcap
    have hpr := hprio_ub ap hap_21 hcap
    have hnn : 0 ≤ ((c ap - 1 : ℕ) : ℤ) * D :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    have hPap_ub : P ap < P b₁ + ((M₂ / 2 - 1 : ℕ) : ℤ) * D := by linarith
    change ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ at hPap_gap
    have hmul_lt : ((d₁ : ℤ) - (d₂ : ℤ) + ((c ap - 1 : ℕ) : ℤ)) * D <
        ((M₂ / 2 - 1 : ℕ) : ℤ) * D := by
      have : ((d₁ : ℤ) - (d₂ : ℤ) + ((c ap - 1 : ℕ) : ℤ)) * D =
          ((d₁ : ℤ) - (d₂ : ℤ)) * D + ((c ap - 1 : ℕ) : ℤ) * D := by ring
      linarith
    exact ⟨hPap_ub, lt_of_mul_lt_mul_right hmul_lt (le_of_lt hD_pos)⟩

/-- **Sharp Two-Slot (`d₃ = 0`) `s₀ ∈ B` Walrasian & 5-Way `k = 1` Envy Extraction**:
When `s₀ = π.symm 0 ∈ {2, 3}` in `exists_b2_alpha_prio_base` on `(0, d₁, d₂, 0)` (`1 ≤ d₂ ≤ d₁`,
`d₁ + d₂ = M₁`), without any `P u₂ < d₂ * D` bailout, `P s₀ = α s₀`, `P u₃ = 0`,
`c s₀ ≤ c u₃`, `c u₁ ≤ c u₃`, `c u₂ ≤ c u₃`, all Walrasian `P u₁, P u₂` bounds hold, and any
`EFX₀` failure reduces directly to one of the five `k = 1` envy inequalities. -/
theorem s0B_two_slot_sharp_of_witness
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {d₁ d₂ M₂ : ℕ} (hd₂_pos : 1 ≤ d₂) (hd_ord : d₂ ≤ d₁)
    (π : Equiv.Perm (Fin 4)) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ)
    (hc_sum : ∑ i : Fin 4, c i = M₂)
    (hy_other :
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i : Fin 4, i ≠ π.symm 0 → y₀ (π i) 0 = 0 ∧ y₀ (π i) 2 = 0)
    (hy_ord :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i j : Fin 4, i ≠ π.symm 0 → j ≠ π.symm 0 →
        w j 1 * σ j < w i 1 * σ i → y₀ (π j) 1 ≤ y₀ (π i) 1)
    (hv_max :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ τ : Equiv.Perm (Fin 4),
        (∑ i : Fin 4, typeVal (w i) (y₀ (π (τ i))) * σ i) ≤
          ∑ i : Fin 4, typeVal (w i) (y₀ (π i)) * σ i)
    (hwal :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i j : Fin 4, typeVal (w i) (y₀ (π j)) * σ i - P j ≤ typeVal (w i) (y₀ (π i)) * σ i - P i)
    (hsurp :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i : Fin 4, P i ≤ typeVal (w i) (y₀ (π i)) * σ i)
    (hwalk_nz :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ∀ i : Fin 4, ∃ ys : List (Fin 4), ys.Nodup ∧ i ∉ ys ∧
        (∀ u ∈ ys, ¬(∀ l : Fin 4, typeVal (w l) (y₀ (π u)) * σ l = 0)) ∧
        sellerOptWalkCost (fun r l => typeVal (w r) (y₀ (π l)) * σ r) ys i ≤ P i)
    (hc_water :
      let D : ℤ := ∏ l : Fin 4, w l 2
      ∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D)
    (hc_prio :
      let D : ℤ := ∏ l : Fin 4, w l 2
      ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D)
    (hefx_mk :
      let D : ℤ := ∏ l : Fin 4, w l 2
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      (∀ i j : Fin 4, ∀ k : Fin 3,
          (c j = 0 → 1 ≤ y₀ (π j) k →
            typeVal (w i) (y₀ (π j)) - w i k ≤
              typeVal (w i) (fun r => y₀ (π i) r + if r = 2 then c i else 0)) ∧
          (1 ≤ c j → k ≠ 2 → 1 ≤ y₀ (π j) k →
            w i 2 ≤ w i k ∨
            (typeVal (w i) (y₀ (π j)) - w i k) * σ i + D ≤
              P j + (typeVal (w i) (y₀ (π i)) * σ i - P i) ∨
            typeVal (w i) (fun r => y₀ (π j) r + if r = 2 then c j else 0) - w i k ≤
              typeVal (w i) (fun r => y₀ (π i) r + if r = 2 then c i else 0))) →
        IsTypeCountEFX0 w (fun i k => y₀ (π i) k + if k = 2 then c i else 0))
    {s₀ : Fin 4} (hs₀ : s₀ = π.symm 0) (hs0_B : s₀ = 2 ∨ s₀ = 3)
    (hefx :
      let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
        if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
        else if r = 1 then (if k = 1 then d₁ else 0)
        else if r = 2 then (if k = 1 then d₂ else 0)
        else (if k = 1 then 0 else 0)
      ¬ IsTypeCountEFX0 w (fun i k => y₀ (π i) k + if k = 2 then c i else 0)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    ∃ (u₁ u₂ u₃ : Fin 4),
      u₃ = (if s₀ = 2 then 3 else 2) ∧
      ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
      c s₀ + c u₁ + c u₂ + c u₃ = M₂ ∧
      w u₃ 0 * σ u₃ ≤ w s₀ 0 * σ s₀ ∧
      ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
      P s₀ = w s₀ 0 * σ s₀ ∧
      P u₃ = 0 ∧
      (d₂ : ℤ) * (w s₀ 1 * σ s₀) ≤ P u₂ ∧
      (d₂ : ℤ) * (w u₃ 1 * σ u₃) ≤ P u₂ ∧
      min (min ((d₂ : ℤ) * (w u₂ 1 * σ u₂)) ((d₂ : ℤ) * (w u₁ 1 * σ u₁)))
        (min (P s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂)
          (P s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ -
            ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂))) ≤ P u₂ ∧
      P u₂ ≤ (d₂ : ℤ) * (w u₂ 1 * σ u₂) ∧
      P u₂ ≤ P s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂ ∧
      P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ P u₁ ∧
      P u₁ ≤ (d₁ : ℤ) * (w u₁ 1 * σ u₁) ∧
      P u₁ ≤ P s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ ∧
      P u₁ ≤ P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
      c s₀ ≤ c u₃ ∧ c u₁ ≤ c u₃ ∧ c u₂ ≤ c u₃ ∧
      ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 + (c u₁ : ℤ) * w s₀ 2) ∨
       (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₂ - 1 : ℕ) : ℤ) * w s₀ 1 + (c u₂ : ℤ) * w s₀ 2) ∨
       ((c u₃ : ℤ) * w u₃ 2 < ((d₁ - 1 : ℕ) : ℤ) * w u₃ 1 + (c u₁ : ℤ) * w u₃ 2) ∨
       ((c u₃ : ℤ) * w u₃ 2 < ((d₂ - 1 : ℕ) : ℤ) * w u₃ 1 + (c u₂ : ℤ) * w u₃ 2) ∨
       (c u₁ = 0 ∧ (d₂ : ℤ) * w u₂ 1 + (c u₂ : ℤ) * w u₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w u₂ 1)) := by
  intro σ
  let D : ℤ := ∏ l : Fin 4, w l 2
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
    if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
    else if r = 1 then (if k = 1 then d₁ else 0)
    else if r = 2 then (if k = 1 then d₂ else 0)
    else (if k = 1 then 0 else 0)
  let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2 : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3 : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  obtain ⟨u₁, hu₁⟩ : ∃ s : Fin 4, s = π.symm 1 := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂⟩ : ∃ s : Fin 4, s = π.symm 2 := ⟨_, rfl⟩
  obtain ⟨u₃, hu₃⟩ : ∃ s : Fin 4, s = π.symm 3 := ⟨_, rfl⟩
  have hs01 : s₀ ≠ u₁ := by rw [hs₀, hu₁]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hs02 : s₀ ≠ u₂ := by rw [hs₀, hu₂]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hs03 : s₀ ≠ u₃ := by rw [hs₀, hu₃]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hu12 : u₁ ≠ u₂ := by rw [hu₁, hu₂]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hu13 : u₁ ≠ u₃ := by rw [hu₁, hu₃]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hu23 : u₂ ≠ u₃ := by rw [hu₂, hu₃]; exact fun h => absurd (π.symm.injective h) (by decide)
  have hfin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun r => by fin_cases r <;> simp
  have hcov : ∀ i : Fin 4, i = s₀ ∨ i = u₁ ∨ i = u₂ ∨ i = u₃ := by
    intro i
    rcases hfin4 (π i) with h | h | h | h
    · exact Or.inl (by rw [hs₀, ← h, Equiv.symm_apply_apply])
    · exact Or.inr (Or.inl (by rw [hu₁, ← h, Equiv.symm_apply_apply]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hu₂, ← h, Equiv.symm_apply_apply])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hu₃, ← h, Equiv.symm_apply_apply])))
  have hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0 := by
    ext k; rw [hs₀]; fin_cases k <;> simp [y, y₀]
  have hy_u1 : y u₁ = fun k => if k = 1 then d₁ else 0 := by
    ext k; rw [hu₁]; fin_cases k <;> simp [y, y₀]
  have hy_u2 : y u₂ = fun k => if k = 1 then d₂ else 0 := by
    ext k; rw [hu₂]; fin_cases k <;> simp [y, y₀]
  have hy_u3 : y u₃ = fun _ => 0 := by
    ext k; rw [hu₃]; fin_cases k <;> simp [y, y₀]
  have hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := by
    intro r; rw [typeVal_fin3, hy_s0]; simp [α]
  have hv_u1 : ∀ r : Fin 4, typeVal (w r) (y u₁) * σ r = (d₁ : ℤ) * β r := by
    intro r; rw [typeVal_fin3, hy_u1]; simp [β]; ring
  have hv_u2 : ∀ r : Fin 4, typeVal (w r) (y u₂) * σ r = (d₂ : ℤ) * β r := by
    intro r; rw [typeVal_fin3, hy_u2]; simp [β]; ring
  have hv_u3 : ∀ r : Fin 4, typeVal (w r) (y u₃) * σ r = 0 := by
    intro r; rw [typeVal_fin3, hy_u3]; simp
  have hsum4 : ∀ f : Fin 4 → ℤ,
      ∑ i : Fin 4, f i = f s₀ + f u₁ + f u₂ + f u₃ := by
    intro f
    have hbij : Finset.univ.image (fun r : Fin 4 => π.symm r) = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨π i, Equiv.symm_apply_apply π i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => π.symm.injective h), Fin.sum_univ_four,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃]
  have hy_other' : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0 := by
    intro i hi; rw [hs₀] at hi; exact hy_other i hi
  have hu3_B : u₃ = 2 ∨ u₃ = 3 := by
    by_contra hnot
    have hu3_A : u₃ = 0 ∨ u₃ = 1 := by
      rcases hfin4 u₃ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hnot (Or.inl h))
      · exact False.elim (hnot (Or.inr h))
    have hβu3_gt : D < β u₃ := by rcases hu3_A with rfl | rfl <;> assumption
    obtain ⟨b, hb_B, hb_ne_s0⟩ : ∃ b : Fin 4, (b = 2 ∨ b = 3) ∧ b ≠ s₀ := by
      rcases hs0_B with rfl | rfl
      · exact ⟨3, Or.inr rfl, by decide⟩
      · exact ⟨2, Or.inl rfl, by decide⟩
    have hβb_lt : β b < D := by rcases hb_B with rfl | rfl <;> assumption
    have hb_ne_u3 : b ≠ u₃ := by
      rcases hb_B with rfl | rfl <;> rcases hu3_A with rfl | rfl <;> decide
    have hyb_pos : 1 ≤ y b 1 := by
      rcases hcov b with rfl | rfl | rfl | rfl
      · exact False.elim (hb_ne_s0 rfl)
      · rw [hy_u1]; simp; omega
      · rw [hy_u2]; simp; omega
      · exact False.elim (hb_ne_u3 rfl)
    have hord := hy_ord u₃ b (hs₀ ▸ Ne.symm hs03) (hs₀ ▸ hb_ne_s0) (by linarith)
    change y b 1 ≤ y u₃ 1 at hord
    simp [hy_u3] at hord; omega
  have hu3_eq : u₃ = (if s₀ = 2 then 3 else 2) := by
    rcases hs0_B with rfl | rfl <;> rcases hu3_B with rfl | rfl
    · exact False.elim (hs03 rfl)
    · rfl
    · rfl
    · exact False.elim (hs03 rfl)
  have hu12_A : (u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0) := by
    have h0_ne_s0 : (0 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
    have h0_ne_u3 : (0 : Fin 4) ≠ u₃ := by rcases hu3_B with rfl | rfl <;> decide
    have h1_ne_s0 : (1 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
    have h1_ne_u3 : (1 : Fin 4) ≠ u₃ := by rcases hu3_B with rfl | rfl <;> decide
    have h0_12 : (0 : Fin 4) = u₁ ∨ (0 : Fin 4) = u₂ := by
      rcases hcov 0 with h | h | h | h
      · exact False.elim (h0_ne_s0 h)
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (h0_ne_u3 h)
    have h1_12 : (1 : Fin 4) = u₁ ∨ (1 : Fin 4) = u₂ := by
      rcases hcov 1 with h | h | h | h
      · exact False.elim (h1_ne_s0 h)
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (h1_ne_u3 h)
    rcases h0_12 with h0 | h0 <;> rcases h1_12 with h1 | h1
    · exact False.elim (absurd (h0.trans h1.symm) (by decide))
    · exact Or.inl ⟨h0.symm, h1.symm⟩
    · exact Or.inr ⟨h1.symm, h0.symm⟩
    · exact False.elim (absurd (h0.trans h1.symm) (by decide))
  have hβs0_lt : β s₀ < D := by rcases hs0_B with rfl | rfl <;> assumption
  have hβu3_lt : β u₃ < D := by rcases hu3_B with rfl | rfl <;> assumption
  have hβu1_gt : D < β u₁ := by rcases hu12_A with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hβu2_gt : D < β u₂ := by rcases hu12_A with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hu1_21 : w u₁ 2 < w u₁ 1 := by rcases hu12_A with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hu2_21 : w u₂ 2 < w u₂ 1 := by rcases hu12_A with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hu3_12 : w u₃ 1 < w u₃ 2 := by rcases hu3_B with rfl | rfl <;> assumption
  have hdiff_β : ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ := by
    by_cases hEq : d₁ = d₂
    · rw [hEq]; simp
    · have hβ21 : β u₂ ≤ β u₁ := by
        by_contra hgt; push Not at hgt
        have hord := hy_ord u₂ u₁ (hs₀ ▸ Ne.symm hs02) (hs₀ ▸ Ne.symm hs01) hgt
        change y u₁ 1 ≤ y u₂ 1 at hord
        rw [hy_u1, hy_u2] at hord; simp at hord; omega
      exact mul_le_mul_of_nonneg_left hβ21 (by omega)
  have hw_perm : ∀ ρ : Equiv.Perm (Fin 4),
      typeVal (w s₀) (y (π.symm (ρ 0))) * σ s₀ +
        typeVal (w u₁) (y (π.symm (ρ 1))) * σ u₁ +
        typeVal (w u₂) (y (π.symm (ρ 2))) * σ u₂ +
        typeVal (w u₃) (y (π.symm (ρ 3))) * σ u₃ ≤
      α s₀ + (d₁ : ℤ) * β u₁ + (d₂ : ℤ) * β u₂ := by
    intro ρ
    let τ : Equiv.Perm (Fin 4) := π.trans (ρ.trans π.symm)
    have hm := hv_max τ
    rw [hsum4 (fun i => typeVal (w i) (y (τ i)) * σ i),
        hsum4 (fun i => typeVal (w i) (y i) * σ i),
        hv_s0 s₀, hv_u1 u₁, hv_u2 u₂, hv_u3 u₃] at hm
    have h0 : τ s₀ = π.symm (ρ 0) := by simp [τ, hs₀]
    have h1 : τ u₁ = π.symm (ρ 1) := by simp [τ, hu₁]
    have h2 : τ u₂ = π.symm (ρ 2) := by simp [τ, hu₂]
    have h3 : τ u₃ = π.symm (ρ 3) := by simp [τ, hu₃]
    rw [h0, h1, h2, h3] at hm; linarith
  have hw_s0_u1 : α u₁ + (d₁ : ℤ) * β s₀ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    have h := hw_perm (Equiv.swap 0 1)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide,
      show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃, hv_u1 s₀, hv_s0 u₁, hv_u2 u₂, hv_u3 u₃] at h
    linarith
  have hw_s0_u2 : α u₂ + (d₂ : ℤ) * β s₀ ≤ α s₀ + (d₂ : ℤ) * β u₂ := by
    have h := hw_perm (Equiv.swap 0 2)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide,
      show Equiv.swap (0 : Fin 4) 2 3 = 3 by decide,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃, hv_u2 s₀, hv_u1 u₁, hv_s0 u₂, hv_u3 u₃] at h
    linarith
  have hw_s0_u3 : α u₃ ≤ α s₀ := by
    have h := hw_perm (Equiv.swap 0 3)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 4) 3 1 = 1 by decide,
      show Equiv.swap (0 : Fin 4) 3 2 = 2 by decide,
      ← hs₀, ← hu₁, ← hu₂, ← hu₃, hv_u3 s₀, hv_u1 u₁, hv_u2 u₂, hv_s0 u₃] at h
    linarith
  have hw_cyc_s0_u2_u1 :
      α u₁ + (d₂ : ℤ) * β s₀ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
    have h := hw_perm ρ
    have h0 : ρ 0 = 2 := by decide
    have h1 : ρ 1 = 0 := by decide
    have h2 : ρ 2 = 1 := by decide
    have h3 : ρ 3 = 3 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u2 s₀, hv_s0 u₁, hv_u1 u₂, hv_u3 u₃] at h
    linarith
  have hw_cyc_s0_u3_u2 : α u₂ + (d₂ : ℤ) * β u₃ ≤ α s₀ + (d₂ : ℤ) * β u₂ := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 3).trans (Equiv.swap 0 2)
    have h := hw_perm ρ
    have h0 : ρ 0 = 3 := by decide
    have h1 : ρ 1 = 1 := by decide
    have h2 : ρ 2 = 0 := by decide
    have h3 : ρ 3 = 2 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u3 s₀, hv_u1 u₁, hv_s0 u₂, hv_u2 u₃] at h
    linarith
  have hw_cyc_s0_u3_u1 : α u₁ + (d₁ : ℤ) * β u₃ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 3).trans (Equiv.swap 0 1)
    have h := hw_perm ρ
    have h0 : ρ 0 = 3 := by decide
    have h1 : ρ 1 = 0 := by decide
    have h2 : ρ 2 = 2 := by decide
    have h3 : ρ 3 = 1 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u3 s₀, hv_s0 u₁, hv_u2 u₂, hv_u1 u₃] at h
    linarith
  have hw_4cyc :
      α u₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ + (d₂ : ℤ) * β u₃ ≤ α s₀ + (d₁ : ℤ) * β u₁ := by
    let ρ : Equiv.Perm (Fin 4) :=
      ((Equiv.swap 0 3).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 1)
    have h := hw_perm ρ
    have h0 : ρ 0 = 3 := by decide
    have h1 : ρ 1 = 0 := by decide
    have h2 : ρ 2 = 1 := by decide
    have h3 : ρ 3 = 2 := by decide
    rw [h0, h1, h2, h3, ← hs₀, ← hu₁, ← hu₂, ← hu₃,
      hv_u3 s₀, hv_s0 u₁, hv_u1 u₂, hv_u2 u₃] at h
    linarith
  let ps0 : ℤ := α s₀
  let pu2 : ℤ :=
    min (min ((d₂ : ℤ) * β u₂) ((d₂ : ℤ) * β u₁))
      (min (ps0 + (d₂ : ℤ) * β u₂ - α u₂)
        (ps0 + (d₁ : ℤ) * β u₁ - α u₁ - ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂))
  let pu1 : ℤ :=
    min ((d₁ : ℤ) * β u₁)
      (min (ps0 + (d₁ : ℤ) * β u₁ - α u₁) (pu2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁))
  let Pstar : Fin 4 → ℤ := fun i =>
    if i = s₀ then ps0 else if i = u₁ then pu1 else if i = u₂ then pu2 else 0
  have hPstar_s0 : Pstar s₀ = ps0 := by simp [Pstar]
  have hPstar_u1 : Pstar u₁ = pu1 := by simp [Pstar, Ne.symm hs01]
  have hPstar_u2 : Pstar u₂ = pu2 := by simp [Pstar, Ne.symm hs02, Ne.symm hu12]
  have hPstar_u3 : Pstar u₃ = 0 := by simp [Pstar, Ne.symm hs03, Ne.symm hu13, Ne.symm hu23]
  have hpu2_1 : pu2 ≤ (d₂ : ℤ) * β u₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hpu2_2 : pu2 ≤ (d₂ : ℤ) * β u₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hpu2_3 : pu2 ≤ ps0 + (d₂ : ℤ) * β u₂ - α u₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hpu2_4 : pu2 ≤ ps0 + (d₁ : ℤ) * β u₁ - α u₁ - ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpu1_1 : pu1 ≤ (d₁ : ℤ) * β u₁ := min_le_left _ _
  have hpu1_2 : pu1 ≤ ps0 + (d₁ : ℤ) * β u₁ - α u₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hpu1_3 : pu1 ≤ pu2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hs0_u2_le : (d₂ : ℤ) * β s₀ ≤ pu2 := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_s0_u2]
    · dsimp [ps0]; linarith [hw_cyc_s0_u2_u1]
  have hs0_u1_le : (d₁ : ℤ) * β s₀ ≤ pu1 := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_s0_u1]
    · have hstep : ((d₁ : ℤ) - (d₂ : ℤ)) * β s₀ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ :=
        mul_le_mul_of_nonneg_left (by linarith) (by omega)
      linarith [hs0_u2_le, hstep]
  have hu3_u2_le : (d₂ : ℤ) * β u₃ ≤ pu2 := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_cyc_s0_u3_u2]
    · dsimp [ps0]; linarith [hw_4cyc]
  have hu3_u1_le : (d₁ : ℤ) * β u₃ ≤ pu1 := by
    refine le_min ?_ (le_min ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · dsimp [ps0]; linarith [hw_cyc_s0_u3_u1]
    · have hstep : ((d₁ : ℤ) - (d₂ : ℤ)) * β u₃ ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ :=
        mul_le_mul_of_nonneg_left (by linarith) (by omega)
      linarith [hu3_u2_le, hstep]
  have hu2_u1_le : pu2 + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ pu1 := by
    refine le_min ?_ (le_min ?_ ?_)
    · linarith [hpu2_2, hdiff_β]
    · linarith [hpu2_4]
    · linarith [hdiff_β]
  have hsurp_star : ∀ i : Fin 4, Pstar i ≤ typeVal (w i) (y i) * σ i := by
    intro i
    rcases hcov i with rfl | rfl | rfl | rfl
    · rw [hPstar_s0, hv_s0]
    · rw [hPstar_u1, hv_u1]; exact hpu1_1
    · rw [hPstar_u2, hv_u2]; exact hpu2_1
    · rw [hPstar_u3, hv_u3]
  have hwal_star : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - Pstar j ≤ typeVal (w i) (y i) * σ i - Pstar i := by
    intro i j
    rcases hcov i with rfl | rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl | rfl
    · exact le_refl _
    · rw [hPstar_s0, hPstar_u1, hv_s0, hv_u1]; dsimp [ps0]; linarith [hs0_u1_le]
    · rw [hPstar_s0, hPstar_u2, hv_s0, hv_u2]; dsimp [ps0]; linarith [hs0_u2_le]
    · rw [hPstar_s0, hPstar_u3, hv_s0, hv_u3]; dsimp [ps0]; linarith
    · rw [hPstar_u1, hPstar_s0, hv_u1, hv_s0]; linarith [hpu1_2]
    · exact le_refl _
    · rw [hPstar_u1, hPstar_u2, hv_u1, hv_u2]; linarith [hpu1_3]
    · rw [hPstar_u1, hPstar_u3, hv_u1, hv_u3]; linarith [hpu1_1]
    · rw [hPstar_u2, hPstar_s0, hv_u2, hv_s0]; linarith [hpu2_3]
    · rw [hPstar_u2, hPstar_u1, hv_u2, hv_u1]; linarith [hu2_u1_le]
    · exact le_refl _
    · rw [hPstar_u2, hPstar_u3, hv_u2, hv_u3]; linarith [hpu2_1]
    · rw [hPstar_u3, hPstar_s0, hv_u3, hv_s0]; dsimp [ps0]; linarith [hw_s0_u3]
    · rw [hPstar_u3, hPstar_u1, hv_u3, hv_u1]; linarith [hu3_u1_le]
    · rw [hPstar_u3, hPstar_u2, hv_u3, hv_u2]; linarith [hu3_u2_le]
    · exact le_refl _
  have hPstar_le_P : ∀ i : Fin 4, Pstar i ≤ P i := by
    intro i
    rcases hwalk_nz i with ⟨ys, _, _, _, hcost⟩
    exact (le_sellerOptWalkCost_of_walrasian hsurp_star hwal_star ys i).trans hcost
  have hPs0_eq : P s₀ = α s₀ := by
    have h1 := hPstar_le_P s₀; rw [hPstar_s0] at h1
    have h2 := hsurp s₀; rw [hv_s0] at h2; dsimp [ps0] at h1; linarith
  have hPu3_0 : P u₃ = 0 := by
    have h1 := hPstar_le_P u₃; rw [hPstar_u3] at h1
    have h2 := hsurp u₃; rw [hv_u3] at h2; linarith
  have hs0_u2_P : (d₂ : ℤ) * β s₀ ≤ P u₂ := by
    have h1 := hPstar_le_P u₂; rw [hPstar_u2] at h1; linarith
  have hu3_u2_P : (d₂ : ℤ) * β u₃ ≤ P u₂ := by
    have h1 := hPstar_le_P u₂; rw [hPstar_u2] at h1; linarith
  have hPu2_lb :
      min (min ((d₂ : ℤ) * β u₂) ((d₂ : ℤ) * β u₁))
        (min (P s₀ + (d₂ : ℤ) * β u₂ - α u₂)
          (P s₀ + (d₁ : ℤ) * β u₁ - α u₁ - ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂)) ≤ P u₂ := by
    have h1 := hPstar_le_P u₂; rw [hPstar_u2] at h1; rw [hPs0_eq]; exact h1
  have hPu2_ub : P u₂ ≤ (d₂ : ℤ) * β u₂ := by
    have h := hsurp u₂; rwa [hv_u2 u₂] at h
  have hPu2_s0 : P u₂ ≤ P s₀ + (d₂ : ℤ) * β u₂ - α u₂ := by
    have hw := hwal u₂ s₀
    change typeVal (w u₂) (y s₀) * σ u₂ - P s₀ ≤ typeVal (w u₂) (y u₂) * σ u₂ - P u₂ at hw
    rw [hv_s0 u₂, hv_u2 u₂] at hw; linarith
  have hPu2_u1 : P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ ≤ P u₁ := by
    have hw := hwal u₂ u₁
    change typeVal (w u₂) (y u₁) * σ u₂ - P u₁ ≤ typeVal (w u₂) (y u₂) * σ u₂ - P u₂ at hw
    rw [hv_u1 u₂, hv_u2 u₂] at hw; linarith
  have hPu1_ub : P u₁ ≤ (d₁ : ℤ) * β u₁ := by
    have h := hsurp u₁; rwa [hv_u1 u₁] at h
  have hPu1_s0 : P u₁ ≤ P s₀ + (d₁ : ℤ) * β u₁ - α u₁ := by
    have hw := hwal u₁ s₀
    change typeVal (w u₁) (y s₀) * σ u₁ - P s₀ ≤ typeVal (w u₁) (y u₁) * σ u₁ - P u₁ at hw
    rw [hv_s0 u₁, hv_u1 u₁] at hw; linarith
  have hPu1_u2 : P u₁ ≤ P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * β u₁ := by
    have hw := hwal u₁ u₂
    change typeVal (w u₁) (y u₂) * σ u₁ - P u₂ ≤ typeVal (w u₁) (y u₁) * σ u₁ - P u₁ at hw
    rw [hv_u2 u₁, hv_u1 u₁] at hw; linarith
  have hc_sum4 : c s₀ + c u₁ + c u₂ + c u₃ = M₂ := by
    have h := hsum4 (fun i => (c i : ℤ))
    have hcz : (∑ i : Fin 4, (c i : ℤ)) = (M₂ : ℤ) := by exact_mod_cast hc_sum
    rw [hcz] at h; omega
  have hPu2_nn : 0 ≤ P u₂ := by
    have : 0 ≤ (d₂ : ℤ) * β u₃ :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos (hpos u₃ 1) (hσ_pos u₃)))
    linarith [hu3_u2_P]
  have hPu1_nn : 0 ≤ P u₁ := by
    have : 0 ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * β u₂ :=
      mul_nonneg (by omega) (le_of_lt (lt_trans hD_pos hβu2_gt))
    linarith [hPu2_nn, hPu2_u1]
  have hcs0_le : c s₀ ≤ c u₃ := by
    by_cases hcs0 : 1 ≤ c s₀
    · have hw_step := hc_water u₃ s₀ hcs0
      change P s₀ + ((c s₀ - 1 : ℕ) : ℤ) * D ≤ P u₃ + (c u₃ : ℤ) * D at hw_step
      rw [hPu3_0, hPs0_eq, zero_add] at hw_step
      have hα_pos : 0 < α s₀ := mul_pos (hpos s₀ 0) (hσ_pos s₀)
      have hlt : ((c s₀ - 1 : ℕ) : ℤ) * D < (c u₃ : ℤ) * D := by linarith
      have hlt' : ((c s₀ - 1 : ℕ) : ℤ) < (c u₃ : ℤ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
      omega
    · omega
  have hcu2_le : c u₂ ≤ c u₃ := by
    by_cases hcu2 : 1 ≤ c u₂
    · have hpr := hc_prio u₃ u₂ hu3_12 (le_of_lt hu2_21) hcu2
      change P u₂ + ((c u₂ - 1 : ℕ) : ℤ) * D + 1 ≤ P u₃ + (c u₃ : ℤ) * D at hpr
      rw [hPu3_0, zero_add] at hpr
      have hlt : ((c u₂ - 1 : ℕ) : ℤ) * D < (c u₃ : ℤ) * D := by linarith
      have hlt' : ((c u₂ - 1 : ℕ) : ℤ) < (c u₃ : ℤ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
      omega
    · omega
  have hcu1_le : c u₁ ≤ c u₃ := by
    by_cases hcu1 : 1 ≤ c u₁
    · have hpr := hc_prio u₃ u₁ hu3_12 (le_of_lt hu1_21) hcu1
      change P u₁ + ((c u₁ - 1 : ℕ) : ℤ) * D + 1 ≤ P u₃ + (c u₃ : ℤ) * D at hpr
      rw [hPu3_0, zero_add] at hpr
      have hlt : ((c u₁ - 1 : ℕ) : ℤ) * D < (c u₃ : ℤ) * D := by linarith
      have hlt' : ((c u₁ - 1 : ℕ) : ℤ) < (c u₃ : ℤ) :=
        lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
      omega
    · omega
  refine ⟨u₁, u₂, u₃, hu3_eq, hu12_A, hc_sum4, hw_s0_u3, hdiff_β,
    hPs0_eq, hPu3_0, hs0_u2_P, hu3_u2_P, hPu2_lb, hPu2_ub, hPu2_s0, hPu2_u1,
    hPu1_ub, hPu1_s0, hPu1_u2, hcs0_le, hcu1_le, hcu2_le, ?_⟩
  by_contra hnone
  apply hefx
  refine isTypeCountEFX0_of_b2_0ov (y := y) hpos s₀ hy_s0 hy_other' hsurp hefx_mk
    (fun i hcs0 hwi02 => ?_) (fun j hjs0 hcj0 hyj1 => ?_)
    (fun i j his0 hjs0 hcj0 hyj1 => ?_) (fun i j hjs0 hcj hyj1 hwi12 => ?_)
  · by_cases hPs0_ge : D ≤ P s₀
    · exact Or.inl hPs0_ge
    · push Not at hPs0_ge
      right
      rcases hcov i with hi | hi | hi | hi
      · rw [hi, typeVal_fin3, hy_s0]; simp; linarith [hpos s₀ 0]
      · exfalso
        rw [hi] at hwi02
        let N₀ : Finset (Fin 4) :=
          Finset.univ.filter (fun l : Fin 4 => w l 1 < w l 0 ∧ w l 2 < w l 0)
        have hs0_not : s₀ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α s₀ := by rw [← hσD s₀]; exact mul_lt_mul_of_pos_right h20 (hσ_pos s₀)
          linarith [hPs0_eq]
        have hu3_not : u₃ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α u₃ := by rw [← hσD u₃]; exact mul_lt_mul_of_pos_right h20 (hσ_pos u₃)
          linarith [hPs0_eq, hw_s0_u3]
        have hu1_not : u₁ ∉ N₀ := by
          intro hm; linarith [(Finset.mem_filter.mp hm).2.2]
        have hsub : N₀ ⊆ {u₂} := by
          intro z hz
          rcases hcov z with rfl | rfl | rfl | rfl
          · exact False.elim (hs0_not hz)
          · exact False.elim (hu1_not hz)
          · simp
          · exact False.elim (hu3_not hz)
        have hle1 := Finset.card_le_card hsub
        change 1 < N₀.card at hN₀
        simp at hle1; omega
      · exfalso
        rw [hi] at hwi02
        let N₀ : Finset (Fin 4) :=
          Finset.univ.filter (fun l : Fin 4 => w l 1 < w l 0 ∧ w l 2 < w l 0)
        have hs0_not : s₀ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α s₀ := by rw [← hσD s₀]; exact mul_lt_mul_of_pos_right h20 (hσ_pos s₀)
          linarith [hPs0_eq]
        have hu3_not : u₃ ∉ N₀ := by
          intro hm; have h20 := (Finset.mem_filter.mp hm).2.2
          have : D < α u₃ := by rw [← hσD u₃]; exact mul_lt_mul_of_pos_right h20 (hσ_pos u₃)
          linarith [hPs0_eq, hw_s0_u3]
        have hu2_not : u₂ ∉ N₀ := by
          intro hm; linarith [(Finset.mem_filter.mp hm).2.2]
        have hsub : N₀ ⊆ {u₁} := by
          intro z hz
          rcases hcov z with rfl | rfl | rfl | rfl
          · exact False.elim (hs0_not hz)
          · simp
          · exact False.elim (hu2_not hz)
          · exact False.elim (hu3_not hz)
        have hle1 := Finset.card_le_card hsub
        change 1 < N₀.card at hN₀
        simp at hle1; omega
      · rw [hi, typeVal_fin3, hy_u3]; simp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcs0_le) (le_of_lt (hpos u₃ 2))
  · rcases hcov j with hj | hj | hj | hj
    · exact False.elim (hjs0 hj)
    · rw [hj] at hcj0 ⊢
      by_contra hgt; push Not at hgt
      rw [hy_u1] at hgt; simp only [↓reduceIte] at hgt
      exact hnone (Or.inl (by rw [hcj0]; simp; linarith))
    · rw [hj] at hcj0 ⊢
      by_contra hgt; push Not at hgt
      rw [hy_u2] at hgt; simp only [↓reduceIte] at hgt
      exact hnone (Or.inr (Or.inl (by rw [hcj0]; simp; linarith)))
    · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
  · rcases hcov j with hj | hj | hj | hj
    · exact False.elim (hjs0 hj)
    · rw [hj] at hcj0 ⊢
      rcases hcov i with hi | hi | hi | hi
      · exact False.elim (his0 hi)
      · rw [hi, hy_u1]; simp only [↓reduceIte]
        have hm : ((d₁ - 1 : ℕ) : ℤ) * w u₁ 1 ≤ (d₁ : ℤ) * w u₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₁ 1))
        have hnn : 0 ≤ (c u₁ : ℤ) * w u₁ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₁ 2))
        linarith
      · rw [hi]; by_contra hgt; push Not at hgt
        rw [hy_u1, hy_u2] at hgt; simp only [↓reduceIte] at hgt
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcj0, hgt⟩))))
      · rw [hi]; by_contra hgt; push Not at hgt
        rw [hy_u1, hy_u3] at hgt; simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add] at hgt
        exact hnone (Or.inr (Or.inr (Or.inl (by rw [hcj0]; simp; linarith))))
    · rw [hj] at hcj0 ⊢
      rcases hcov i with hi | hi | hi | hi
      · exact False.elim (his0 hi)
      · rw [hi, hy_u2, hy_u1]; simp only [↓reduceIte]
        have hm : ((d₂ - 1 : ℕ) : ℤ) * w u₁ 1 ≤ (d₁ : ℤ) * w u₁ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₁ 1))
        have hnn : 0 ≤ (c u₁ : ℤ) * w u₁ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₁ 2))
        linarith
      · rw [hi, hy_u2]; simp only [↓reduceIte]
        have hm : ((d₂ - 1 : ℕ) : ℤ) * w u₂ 1 ≤ (d₂ : ℤ) * w u₂ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₂ 1))
        have hnn : 0 ≤ (c u₂ : ℤ) * w u₂ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₂ 2))
        linarith
      · rw [hi]; by_contra hgt; push Not at hgt
        rw [hy_u2, hy_u3] at hgt; simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add] at hgt
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hcj0]; simp; linarith)))))
    · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
  · right
    rcases hcov i with hi | hi | hi | hi
    · rw [hi, typeVal_fin3, hy_s0]; simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
      rcases hcov j with hj | hj | hj | hj
      · exact False.elim (hjs0 hj)
      · rw [hj]; by_contra hgt; push Not at hgt
        rw [hy_u1] at hgt; simp only [↓reduceIte] at hgt
        exact hnone (Or.inl hgt)
      · rw [hj]; by_contra hgt; push Not at hgt
        rw [hy_u2] at hgt; simp only [↓reduceIte] at hgt
        exact hnone (Or.inr (Or.inl hgt))
      · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1
    · rw [hi] at hwi12; exact False.elim (not_lt.mpr (le_of_lt hu1_21) hwi12)
    · rw [hi] at hwi12; exact False.elim (not_lt.mpr (le_of_lt hu2_21) hwi12)
    · rw [hi, typeVal_fin3, hy_u3]; simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
      rcases hcov j with hj | hj | hj | hj
      · exact False.elim (hjs0 hj)
      · rw [hj]; by_contra hgt; push Not at hgt
        rw [hy_u1] at hgt; simp only [↓reduceIte] at hgt
        exact hnone (Or.inr (Or.inr (Or.inl hgt)))
      · rw [hj]; by_contra hgt; push Not at hgt
        rw [hy_u2] at hgt; simp only [↓reduceIte] at hgt
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inl hgt))))
      · exfalso; rw [hj] at hyj1; simp [hy_u3] at hyj1

/-- **Unified Sharp Two-Slot (`d₃ = 0`) `b = 2` Dichotomy on `β`-Sorted `|A| = 2`**:
Runs `exists_b2_alpha_prio_base` on `(0, d₁, d₂, 0)` (`1 ≤ d₂ ≤ d₁`, `d₁ + d₂ = M₁`) and extracts
either an `IsTypeCountEFX0 w` allocation, or the sharp `s₀ ∈ {2, 3}` package
(`s0B_two_slot_sharp_of_witness`) together with `B`-vs-`A` base welfare dominance, or the exact
`s₀ ∈ {0, 1}` Walrasian price & 3-obstruction package (`obs_k0`, `obs_cap0`, `2 ≤ d₂ ∧ obs_b`). -/
theorem b2_two_slot_sharp_dichotomy
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₁ d₁ d₂ : ℕ} (hd2_pos : 1 ≤ d₂) (hd21 : d₂ ≤ d₁) (hd_sum : d₁ + d₂ = M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (s₀ u₁ u₂ u₃ : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      (s₀ = 2 ∨ s₀ = 3) ∧
      u₃ = (if s₀ = 2 then 3 else 2) ∧
      ((u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0)) ∧
      (∀ a : Fin 4, (a = 0 ∨ a = 1) →
        w a 0 * σ a + (d₁ : ℤ) * (w (if a = 0 then 1 else 0) 1 * σ (if a = 0 then 1 else 0)) +
          (d₂ : ℤ) * (w 2 1 * σ 2) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w 0 1 * σ 0) + (d₂ : ℤ) * (w 1 1 * σ 1)) ∧
      c s₀ + c u₁ + c u₂ + c u₃ = M₂ ∧
      w u₃ 0 * σ u₃ ≤ w s₀ 0 * σ s₀ ∧
      ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
      P s₀ = w s₀ 0 * σ s₀ ∧
      P u₃ = 0 ∧
      (d₂ : ℤ) * (w s₀ 1 * σ s₀) ≤ P u₂ ∧
      (d₂ : ℤ) * (w u₃ 1 * σ u₃) ≤ P u₂ ∧
      min (min ((d₂ : ℤ) * (w u₂ 1 * σ u₂)) ((d₂ : ℤ) * (w u₁ 1 * σ u₁)))
        (min (P s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂)
          (P s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ -
            ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂))) ≤ P u₂ ∧
      P u₂ ≤ (d₂ : ℤ) * (w u₂ 1 * σ u₂) ∧
      P u₂ ≤ P s₀ + (d₂ : ℤ) * (w u₂ 1 * σ u₂) - w u₂ 0 * σ u₂ ∧
      P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₂ 1 * σ u₂) ≤ P u₁ ∧
      P u₁ ≤ (d₁ : ℤ) * (w u₁ 1 * σ u₁) ∧
      P u₁ ≤ P s₀ + (d₁ : ℤ) * (w u₁ 1 * σ u₁) - w u₁ 0 * σ u₁ ∧
      P u₁ ≤ P u₂ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w u₁ 1 * σ u₁) ∧
      (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      c s₀ ≤ c u₃ ∧ c u₁ ≤ c u₃ ∧ c u₂ ≤ c u₃ ∧
      ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1 + (c u₁ : ℤ) * w s₀ 2) ∨
       (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₂ - 1 : ℕ) : ℤ) * w s₀ 1 + (c u₂ : ℤ) * w s₀ 2) ∨
       ((c u₃ : ℤ) * w u₃ 2 < ((d₁ - 1 : ℕ) : ℤ) * w u₃ 1 + (c u₁ : ℤ) * w u₃ 2) ∨
       ((c u₃ : ℤ) * w u₃ 2 < ((d₂ - 1 : ℕ) : ℤ) * w u₃ 1 + (c u₂ : ℤ) * w u₃ 2) ∨
       (c u₁ = 0 ∧ (d₂ : ℤ) * w u₂ 1 + (c u₂ : ℤ) * w u₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w u₂ 1))) ∨
    (∃ (s₀ ap b₁ b₂ : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      (s₀ = 0 ∨ s₀ = 1) ∧
      ap = (if s₀ = 0 then 1 else 0) ∧
      ((b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2)) ∧
      w b₂ 1 * σ b₂ ≤ w b₁ 1 * σ b₁ ∧
      c s₀ + c ap + c b₁ + c b₂ = M₂ ∧
      P b₂ = 0 ∧
      P b₁ = (d₂ : ℤ) * (w b₁ 1 * σ b₁) ∧
      ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ ∧
      min (P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀))
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) +
          w s₀ 0 * σ s₀ - (d₁ : ℤ) * (w s₀ 1 * σ s₀)) ≤ P s₀ ∧
      P s₀ ≤ w s₀ 0 * σ s₀ ∧
      w b₂ 0 * σ b₂ ≤ P s₀ ∧
      P s₀ ≤ P b₁ + w s₀ 0 * σ s₀ - (d₂ : ℤ) * (w s₀ 1 * σ s₀) ∧
      P ap ≤ P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * (w ap 1 * σ ap) ∧
      P ap ≤ P s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) - w ap 0 * σ ap ∧
      w ap 0 * σ ap + (d₁ : ℤ) * (w s₀ 1 * σ s₀) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) ∧
      (∀ b : Fin 4, (b = 2 ∨ b = 3) →
        w b 0 * σ b + (d₁ : ℤ) * (w 0 1 * σ 0) + (d₂ : ℤ) * (w 1 1 * σ 1) ≤
        w s₀ 0 * σ s₀ + (d₁ : ℤ) * (w ap 1 * σ ap) + (d₂ : ℤ) * (w b₁ 1 * σ b₁)) ∧
      (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      ((1 ≤ c s₀ ∧
          ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
           (w b₂ 0 < w b₂ 2 ∧ (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) ∨
       (c ap = 0 ∧
          ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
           ((d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1) ∨
           ((c b₂ : ℤ) * w b₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1))) ∨
       (2 ≤ d₂ ∧
          (c b₂ : ℤ) * w b₂ 2 < ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2))) := by
  intro σ D
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  have hβ2 : β 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2B (hσ_pos 2)
  have hβ3 : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3B (hσ_pos 3)
  obtain ⟨π, P, c, halloc_x, hc_sum, hy_s0_raw, hy_other, hy_ord, hv_max, hwal, hsurp, _,
    hwalk_nz, hc_water, hc_prio, _, _, hefx_mk⟩ :=
    exists_b2_alpha_prio_base hpos M₁ M₂ 0 d₁ d₂ 0 (by omega)
  let y₀ : Fin 4 → Fin 3 → ℕ := fun r k =>
    if r = 0 then (if k = 0 then 1 else if k = 1 then 0 else 0)
    else if r = 1 then (if k = 1 then d₁ else 0)
    else if r = 2 then (if k = 1 then d₂ else 0)
    else (if k = 1 then 0 else 0)
  let y : Fin 4 → Fin 3 → ℕ := fun i => y₀ (π i)
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, halloc_x, hefx⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 4, s = π.symm 0 := ⟨_, rfl⟩
  have hfin4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := fun r => by fin_cases r <;> simp
  have hy_s0 : y s₀ = fun k => if k = 0 then 1 else 0 := by
    rw [hs₀]; ext k; have h := congr_fun hy_s0_raw k; fin_cases k <;> (dsimp [y, y₀] at h ⊢; exact h)
  have hy_other' : ∀ i : Fin 4, i ≠ s₀ → y i 0 = 0 ∧ y i 2 = 0 := by
    intro i hi; rw [hs₀] at hi; exact hy_other i hi
  have hy1_bounds : ∀ i : Fin 4, i ≠ s₀ → y i 1 ≤ d₁ := by
    intro i hi
    have hpi0 : π i ≠ 0 := fun h => hi (by rw [hs₀, ← h, Equiv.symm_apply_apply])
    rcases hfin4 (π i) with h | h | h | h
    · exact False.elim (hpi0 h)
    · dsimp [y, y₀]; rw [h]; simp
    · dsimp [y, y₀]; rw [h]; simp; omega
    · dsimp [y, y₀]; rw [h]; simp
  have hy1_sum : ∑ i : Fin 4, y i 1 = M₁ := by
    have hbij : Finset.univ.image (fun r : Fin 4 => π.symm r) = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨π i, Equiv.symm_apply_apply π i⟩
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => π.symm.injective h), Fin.sum_univ_four]
    dsimp [y, y₀]; simp; omega
  have hval_non0 : ∀ i r : Fin 4, i ≠ s₀ → typeVal (w r) (y i) * σ r = (y i 1 : ℤ) * β r := by
    intro i r hi
    rw [typeVal_fin3, (hy_other' i hi).1, (hy_other' i hi).2]; simp [β]; ring
  have hv_s0 : ∀ r : Fin 4, typeVal (w r) (y s₀) * σ r = α r := by
    intro r; rw [typeVal_fin3, hy_s0]; simp [α]
  by_cases hs0_A : s₀ = 0 ∨ s₀ = 1
  · right; right
    let ap : Fin 4 := if s₀ = 0 then 1 else 0
    have hap_A : ap = 0 ∨ ap = 1 := by dsimp [ap]; split_ifs <;> simp
    have hs0_ap : s₀ ≠ ap := by rcases hs0_A with rfl | rfl <;> decide
    have h2_ne_s0 : (2 : Fin 4) ≠ s₀ := by rcases hs0_A with rfl | rfl <;> decide
    have h3_ne_s0 : (3 : Fin 4) ≠ s₀ := by rcases hs0_A with rfl | rfl <;> decide
    have hap_ne_s0 : ap ≠ s₀ := Ne.symm hs0_ap
    have hβ_s0 : D < β s₀ := by rcases hs0_A with rfl | rfl <;> assumption
    have hβ_ap : D < β ap := by rcases hap_A with h | h <;> rw [h] <;> assumption
    have hy2_le_ap : y 2 1 ≤ y ap 1 :=
      hy_ord ap 2 (hs₀ ▸ hap_ne_s0) (hs₀ ▸ h2_ne_s0) (by linarith)
    have hy3_le_ap : y 3 1 ≤ y ap 1 :=
      hy_ord ap 3 (hs₀ ▸ hap_ne_s0) (hs₀ ▸ h3_ne_s0) (by linarith)
    have hy_ap_ge : d₁ ≤ y ap 1 := by
      obtain ⟨u₁, hu₁⟩ : ∃ u : Fin 4, u = π.symm 1 := ⟨_, rfl⟩
      have hu1_y : y u₁ 1 = d₁ := by rw [hu₁]; simp [y, y₀]
      have hu1_ne : u₁ ≠ s₀ := by
        rw [hu₁, hs₀]; exact fun h => absurd (π.symm.injective h) (by decide)
      rcases hfin4 u₁ with h | h | h | h
      · rcases hs0_A with hs | hs
        · exact False.elim (hu1_ne (h.trans hs.symm))
        · have : u₁ = ap := by dsimp [ap]; rw [hs, h]; rfl
          rw [← this, hu1_y]
      · rcases hs0_A with hs | hs
        · have : u₁ = ap := by dsimp [ap]; rw [hs, h]; rfl
          rw [← this, hu1_y]
        · exact False.elim (hu1_ne (h.trans hs.symm))
      · rw [← hu1_y, h]; exact hy2_le_ap
      · rw [← hu1_y, h]; exact hy3_le_ap
    have hy_ap_1 : y ap 1 = d₁ := le_antisymm (hy1_bounds ap hap_ne_s0) hy_ap_ge
    have hy23_sum : y 2 1 + y 3 1 = d₂ := by
      have hs4 : ∑ i : Fin 4, y i 1 = y 0 1 + y 1 1 + y 2 1 + y 3 1 := Fin.sum_univ_four _
      have h01 : y 0 1 + y 1 1 = y s₀ 1 + y ap 1 := by
        rcases hs0_A with rfl | rfl <;> [dsimp [ap]; (dsimp [ap]; ring)]
      have hys0_1 : y s₀ 1 = 0 := by rw [hy_s0]; simp
      omega
    obtain ⟨b₁, b₂, hb_pair, hβ_b21, hy_b1_1, hy_b2_1⟩ :
        ∃ b₁ b₂ : Fin 4, ((b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 3 ∧ b₂ = 2)) ∧
          β b₂ ≤ β b₁ ∧ y b₁ 1 = d₂ ∧ y b₂ 1 = 0 := by
      have hy1_vals : ∀ i : Fin 4, i ≠ s₀ → y i 1 = d₁ ∨ y i 1 = d₂ ∨ y i 1 = 0 := by
        intro i hi
        have hpi0 : π i ≠ 0 := fun h => hi (by rw [hs₀, ← h, Equiv.symm_apply_apply])
        rcases hfin4 (π i) with h | h | h | h
        · exact False.elim (hpi0 h)
        · left; dsimp [y, y₀]; rw [h]; simp
        · right; left; dsimp [y, y₀]; rw [h]; simp
        · right; right; dsimp [y, y₀]; rw [h]; simp
      have _ := hy1_vals 2 h2_ne_s0
      have _ := hy1_vals 3 h3_ne_s0
      by_cases h32_y : y 3 1 ≤ y 2 1
      · refine ⟨2, 3, Or.inl ⟨rfl, rfl⟩, hβ32, ?_, ?_⟩ <;> omega
      · have hβ_eq : β 2 = β 3 := by
          by_contra hne
          have hlt : β 3 < β 2 := lt_of_le_of_ne hβ32 (Ne.symm hne)
          exact h32_y (hy_ord 2 3 (hs₀ ▸ h2_ne_s0) (hs₀ ▸ h3_ne_s0) hlt)
        refine ⟨3, 2, Or.inr ⟨rfl, rfl⟩, le_of_eq hβ_eq, ?_, ?_⟩ <;> omega
    have hs0_b1 : s₀ ≠ b₁ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hs0_b2 : s₀ ≠ b₂ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hap_b1 : ap ≠ b₁ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hap_b2 : ap ≠ b₂ := by rcases hs0_A with rfl | rfl <;> rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hb1_b2 : b₁ ≠ b₂ := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hcov : ∀ i : Fin 4, i = s₀ ∨ i = ap ∨ i = b₁ ∨ i = b₂ := by
      intro i
      rcases hs0_A with hs | hs <;> rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
        (dsimp [ap]; rw [hs, hb1, hb2]; fin_cases i <;> simp)
    have hs0_21 : w s₀ 2 < w s₀ 1 := by rcases hs0_A with rfl | rfl <;> assumption
    have hap_21 : w ap 2 < w ap 1 := by rcases hap_A with h | h <;> rw [h] <;> assumption
    have hb1_12 : w b₁ 1 < w b₁ 2 := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hb2_12 : w b₂ 1 < w b₂ 2 := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hβ_b1 : β b₁ < D := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hβ_b2 : β b₂ < D := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hy_ap : y ap = fun k => if k = 1 then d₁ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' ap hap_ne_s0).1
      · simpa using hy_ap_1
      · exact (hy_other' ap hap_ne_s0).2
    have hy_b1 : y b₁ = fun k => if k = 1 then d₂ else 0 := by
      ext k; fin_cases k
      · exact (hy_other' b₁ (Ne.symm hs0_b1)).1
      · simpa using hy_b1_1
      · exact (hy_other' b₁ (Ne.symm hs0_b1)).2
    have hy_b2 : y b₂ = fun k => if k = 1 then 0 else 0 := by
      ext k; fin_cases k
      · exact (hy_other' b₂ (Ne.symm hs0_b2)).1
      · simpa using hy_b2_1
      · exact (hy_other' b₂ (Ne.symm hs0_b2)).2
    have hv_ap : ∀ r : Fin 4, typeVal (w r) (y ap) * σ r = (d₁ : ℤ) * β r := by
      intro r; rw [hval_non0 ap r hap_ne_s0, hy_ap_1]
    have hv_b1 : ∀ r : Fin 4, typeVal (w r) (y b₁) * σ r = (d₂ : ℤ) * β r := by
      intro r; rw [hval_non0 b₁ r (Ne.symm hs0_b1), hy_b1_1]
    have hv_b2 : ∀ r : Fin 4, typeVal (w r) (y b₂) * σ r = ((0 : ℕ) : ℤ) * β r := by
      intro r; rw [hval_non0 b₂ r (Ne.symm hs0_b2), hy_b2_1]
    have hsum4 : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f s₀ + f ap + f b₁ + f b₂ := by
      intro f
      rcases hs0_A with hs | hs <;> rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · have hap_eq : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]
      · have hap_eq : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]; ring
      · have hap_eq : ap = 0 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]; ring
      · have hap_eq : ap = 0 := by dsimp [ap]; rw [hs]; rfl
        rw [hs, hap_eq, hb1, hb2, Fin.sum_univ_four]; ring
    have hw_tau : ∀ τ : Equiv.Perm (Fin 4),
        typeVal (w s₀) (y (τ s₀)) * σ s₀ + typeVal (w ap) (y (τ ap)) * σ ap +
          typeVal (w b₁) (y (τ b₁)) * σ b₁ + typeVal (w b₂) (y (τ b₂)) * σ b₂ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + ((0 : ℕ) : ℤ) * β b₂ := by
      intro τ
      have hm := hv_max τ
      rw [hsum4 (fun i => typeVal (w i) (y (τ i)) * σ i),
          hsum4 (fun i => typeVal (w i) (y i) * σ i),
          hv_s0 s₀, hv_ap ap, hv_b1 b₁, hv_b2 b₂] at hm
      exact hm
    have hw_s0_ap : α ap + (d₁ : ℤ) * β s₀ ≤ α s₀ + (d₁ : ℤ) * β ap := by
      have h := hw_tau (Equiv.swap s₀ ap)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
        hv_ap s₀, hv_s0 ap, hv_b1 b₁, hv_b2 b₂] at h
      linarith
    have hw_s0_b1 : α b₁ + (d₂ : ℤ) * β s₀ ≤ α s₀ + (d₂ : ℤ) * β b₁ := by
      have h := hw_tau (Equiv.swap s₀ b₁)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2),
        hv_b1 s₀, hv_ap ap, hv_s0 b₁, hv_b2 b₂] at h
      linarith
    have hw_cyc_b1 : α b₁ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ ap).trans (Equiv.swap s₀ b₁)
      have h := hw_tau τ
      have h1 : τ s₀ = ap := by simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1]
      have h2 : τ ap = b₁ := by simp [τ]
      have h3 : τ b₁ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h4 : τ b₂ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_ap s₀, hv_b1 ap, hv_s0 b₁, hv_b2 b₂] at h
      linarith
    have hw_cyc_b2 : α b₂ + (d₂ : ℤ) * β s₀ + ((0 : ℕ) : ℤ) * β b₁ ≤
        α s₀ + (d₂ : ℤ) * β b₁ + ((0 : ℕ) : ℤ) * β b₂ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ b₁).trans (Equiv.swap s₀ b₂)
      have h := hw_tau τ
      have h1 : τ s₀ = b₁ := by simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) hb1_b2]
      have h2 : τ ap = ap := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b2]
      have h3 : τ b₁ = b₂ := by simp [τ]
      have h4 : τ b₂ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_b1 s₀, hv_ap ap, hv_b2 b₁, hv_s0 b₂] at h
      linarith
    have hw_4cyc_b2 : α b₂ + (d₁ : ℤ) * β s₀ + (d₂ : ℤ) * β ap + ((0 : ℕ) : ℤ) * β b₁ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ + ((0 : ℕ) : ℤ) * β b₂ := by
      let τ : Equiv.Perm (Fin 4) :=
        ((Equiv.swap s₀ ap).trans (Equiv.swap s₀ b₁)).trans (Equiv.swap s₀ b₂)
      have h := hw_tau τ
      have h1 : τ s₀ = ap := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b2]
      have h2 : τ ap = b₁ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) hb1_b2]
      have h3 : τ b₁ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h4 : τ b₂ = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2)]
      rw [h1, h2, h3, h4, hv_ap s₀, hv_b1 ap, hv_b2 b₁, hv_s0 b₂] at h
      linarith
    have hw_cyc_ap : α ap + (d₂ : ℤ) * β s₀ + (d₁ : ℤ) * β b₁ ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ := by
      let τ : Equiv.Perm (Fin 4) := (Equiv.swap s₀ b₁).trans (Equiv.swap s₀ ap)
      have h := hw_tau τ
      have h1 : τ s₀ = b₁ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b1) (Ne.symm hap_b1)]
      have h2 : τ ap = s₀ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_ap) hap_b1]
      have h3 : τ b₁ = ap := by simp [τ]
      have h4 : τ b₂ = b₂ := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hb1_b2),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hs0_b2) (Ne.symm hap_b2)]
      rw [h1, h2, h3, h4, hv_b1 s₀, hv_s0 ap, hv_ap b₁, hv_b2 b₂] at h
      linarith
    have hpstar := s0A_pstar_walrasian (d₃ := 0) (Nat.zero_le _) hd21
      hs0_ap hs0_b1 hs0_b2 hap_b1 hap_b2 hb1_b2 hcov
      hβ_s0 hβ_ap hβ_b1 hβ_b2 hβ_b21 hv_s0 hv_ap hv_b1 hv_b2
      hw_s0_ap hw_s0_b1 hw_cyc_b1 hw_cyc_b2 hw_4cyc_b2 hw_cyc_ap
    let pb2 : ℤ := ((0 : ℕ) : ℤ) * β b₂
    let pb1 : ℤ := pb2 + ((d₂ : ℤ) - ((0 : ℕ) : ℤ)) * β b₁
    let ps0 : ℤ := min (pb1 + α s₀ - (d₂ : ℤ) * β s₀)
      (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀)
    let pap : ℤ := min (pb1 + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap) (ps0 + (d₁ : ℤ) * β ap - α ap)
    let Pstar : Fin 4 → ℤ := fun i =>
      if i = s₀ then ps0 else if i = ap then pap else if i = b₁ then pb1 else pb2
    have hPstar_le : ∀ i : Fin 4, Pstar i ≤ P i := by
      intro i
      rcases hwalk_nz i with ⟨ys, _, _, _, hcost⟩
      exact (le_sellerOptWalkCost_of_walrasian hpstar.1 hpstar.2.1 ys i).trans hcost
    have hPb2_raw : P b₂ = pb2 := by
      have h1 := hPstar_le b₂
      simp only [Pstar, Ne.symm hs0_b2, Ne.symm hap_b2, Ne.symm hb1_b2, ↓reduceIte] at h1
      have h2 := hsurp b₂; rw [hv_b2 b₂] at h2; dsimp [pb2] at h1 ⊢; simp at h1 h2 ⊢; linarith
    have hPb2_eq : P b₂ = 0 := by simpa [pb2] using hPb2_raw
    have hPb1_raw : P b₁ = P b₂ + ((d₂ : ℤ) - ((0 : ℕ) : ℤ)) * β b₁ := by
      have h1 := hPstar_le b₁
      simp only [Pstar, Ne.symm hs0_b1, Ne.symm hap_b1, ↓reduceIte] at h1
      have hw12 := hwal b₁ b₂
      rw [hv_b2 b₁, hv_b1 b₁, hPb2_raw] at hw12
      dsimp [pb1] at h1; rw [hPb2_raw]
      simp only [Nat.cast_zero, zero_mul, sub_zero] at h1 hw12 ⊢
      linarith
    have hPb1_eq : P b₁ = (d₂ : ℤ) * β b₁ := by
      have := hPb1_raw; rw [hPb2_eq] at this; simpa using this
    have hPap_gap : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ P ap - P b₁ := by
      have h1 := hPstar_le ap
      simp only [Pstar, Ne.symm hs0_ap, ↓reduceIte] at h1
      have hg : ((d₁ : ℤ) - (d₂ : ℤ)) * D ≤ pap - pb1 := hpstar.2.2
      have hb1_pb1 : P b₁ = pb1 := by rw [hPb1_raw, hPb2_raw]
      linarith
    have hPs0_lb : min (P b₁ + α s₀ - (d₂ : ℤ) * β s₀)
        (P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap + α s₀ - (d₁ : ℤ) * β s₀) ≤ P s₀ := by
      have h1 := hPstar_le s₀; simp only [Pstar, ↓reduceIte] at h1
      have hb1_pb1 : pb1 = P b₁ := by rw [hPb1_raw, hPb2_raw]
      dsimp [ps0] at h1; rwa [hb1_pb1] at h1
    have hPs0_ub : P s₀ ≤ α s₀ := by have h := hsurp s₀; rwa [hv_s0 s₀] at h
    have hPs0_ge_αb2 : α b₂ ≤ P s₀ := by
      have hw_b2_s0 := hwal b₂ s₀
      rw [hv_s0 b₂, hv_b2 b₂, hPb2_eq] at hw_b2_s0; simp at hw_b2_s0; linarith
    have hPs0_ub_b1 : P s₀ ≤ P b₁ + α s₀ - (d₂ : ℤ) * β s₀ := by
      have hw := hwal s₀ b₁; rw [hv_b1 s₀, hv_s0 s₀] at hw; linarith
    have hPap_ub : P ap ≤ P b₁ + ((d₁ : ℤ) - (d₂ : ℤ)) * β ap := by
      have hw := hwal ap b₁; rw [hv_b1 ap, hv_ap ap] at hw; linarith
    have hPap_ub_s0 : P ap ≤ P s₀ + (d₁ : ℤ) * β ap - α ap := by
      have hw := hwal ap s₀; rw [hv_s0 ap, hv_ap ap] at hw; linarith
    have hW_B_le : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
        α b + (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 ≤
        α s₀ + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β b₁ := by
      intro b hb
      rcases hs0_A with hs | hs <;> rcases hb_pair with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
        rcases hb with rfl | rfl
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_cyc_b1; rw [hs, hap1, hb1] at h ⊢; linarith
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_4cyc_b2; rw [hs, hap1, hb1, hb2] at h; simp at h; rw [hs, hap1, hb1]; linarith
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_4cyc_b2; rw [hs, hap1, hb1, hb2] at h; simp at h; rw [hs, hap1, hb1]; linarith
      · have hap1 : ap = 1 := by dsimp [ap]; rw [hs]; rfl
        have h := hw_cyc_b1; rw [hs, hap1, hb1] at h ⊢; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_s0_b1; rw [hs, hb1] at h; rw [hs, hap0, hb1]; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_cyc_b2; rw [hs, hb1, hb2] at h; simp at h; rw [hs, hap0, hb1]; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_cyc_b2; rw [hs, hb1, hb2] at h; simp at h; rw [hs, hap0, hb1]; linarith
      · have hap0 : ap = 0 := by dsimp [ap]; rw [hs]; decide
        have h := hw_s0_b1; rw [hs, hb1] at h; rw [hs, hap0, hb1]; linarith
    have hc_sum4 : c s₀ + c ap + c b₁ + c b₂ = M₂ := by
      have h := hsum4 (fun i => (c i : ℤ))
      have hcz : (∑ i : Fin 4, (c i : ℤ)) = (M₂ : ℤ) := by exact_mod_cast hc_sum
      rw [hcz] at h; omega
    have hobs_or :
        (1 ≤ c s₀ ∧
          ((w b₁ 0 < w b₁ 2 ∧ (d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < (c s₀ : ℤ) * w b₁ 2) ∨
           (w b₂ 0 < w b₂ 2 ∧ (c b₂ : ℤ) * w b₂ 2 < (c s₀ : ℤ) * w b₂ 2))) ∨
        (c ap = 0 ∧
          ((w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < ((d₁ - 1 : ℕ) : ℤ) * w s₀ 1) ∨
           ((d₂ : ℤ) * w b₁ 1 + (c b₁ : ℤ) * w b₁ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₁ 1) ∨
           ((c b₂ : ℤ) * w b₂ 2 < ((d₁ - 1 : ℕ) : ℤ) * w b₂ 1))) ∨
        (2 ≤ d₂ ∧
          (c b₂ : ℤ) * w b₂ 2 < ((d₂ - 1 : ℕ) : ℤ) * w b₂ 1 + (c b₁ : ℤ) * w b₂ 2) := by
      by_contra hnone
      exact hefx (s0A_efx0_of_no_obs (d₃ := 0) hpos hN₀ (Nat.zero_le _) hd21 hd2_pos (Or.inl rfl)
        hs0_b1 hcov hs0_21 hap_21 hb1_12 hb2_12 hy_s0 hy_ap hy_b1 hy_b2 hy_other'
        hsurp hwal hc_water hc_prio hefx_mk hPb2_raw hPb1_raw hPap_gap
        (fun ⟨hc1, hbr⟩ => hnone (Or.inl ⟨hc1, by simpa using hbr⟩))
        (fun ⟨hc0, hbr⟩ => hnone (Or.inr (Or.inl ⟨hc0, by simpa using hbr⟩)))
        (fun hbr => by
          rcases hbr with ⟨_, hd22, hlt⟩ | ⟨hd31, _⟩
          · exact hnone (Or.inr (Or.inr ⟨hd22, hlt⟩))
          · omega))
    exact ⟨s₀, ap, b₁, b₂, P, c, hs0_A, rfl, hb_pair, hβ_b21, hc_sum4, hPb2_eq, hPb1_eq,
      hPap_gap, hPs0_lb, hPs0_ub, hPs0_ge_αb2, hPs0_ub_b1, hPap_ub, hPap_ub_s0, hw_s0_ap,
      hW_B_le, hc_water, hc_prio, hobs_or⟩
  · right; left
    have hs0_B : s₀ = 2 ∨ s₀ = 3 := by
      rcases hfin4 s₀ with h | h | h | h
      · exact False.elim (hs0_A (Or.inl h))
      · exact False.elim (hs0_A (Or.inr h))
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨u₁, u₂, u₃, hu3_eq, hu12_A, hc_sum4, hw_u3, hdiff_β,
      hPs0_eq, hPu3_0, hs0_u2_P, hu3_u2_P, hPu2_lb, hPu2_ub, hPu2_s0, hPu2_u1,
      hPu1_ub, hPu1_s0, hPu1_u2, hcs0_le, hcu1_le, hcu2_le, hobs5⟩ :=
      s0B_two_slot_sharp_of_witness hpos h0A h1A h2B h3B hN₀ hd2_pos hd21
        π P c hc_sum hy_other hy_ord hv_max hwal hsurp hwalk_nz hc_water hc_prio hefx_mk
        hs₀ hs0_B hefx
    have hwelf_B : ∀ a : Fin 4, (a = 0 ∨ a = 1) →
        α a + (d₁ : ℤ) * β (if a = 0 then 1 else 0) + (d₂ : ℤ) * β 2 ≤
        α s₀ + (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 := by
      intro a ha
      let ap : Fin 4 := if a = 0 then 1 else 0
      have h0_ne : (0 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
      have h1_ne : (1 : Fin 4) ≠ s₀ := by rcases hs0_B with rfl | rfl <;> decide
      have hu3_ne : u₃ ≠ s₀ := by rw [hu3_eq]; rcases hs0_B with rfl | rfl <;> decide
      have hyu3_0 : y u₃ 1 = 0 := by
        obtain ⟨u₃', rfl⟩ : ∃ u : Fin 4, u = π.symm 3 := ⟨_, rfl⟩
        have hcov3 : ∀ i : Fin 4, i = s₀ ∨ i = u₁ ∨ i = u₂ ∨ i = u₃ := by
          intro i
          rcases hu12_A with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs0_B with rfl | rfl <;>
            (rw [hu3_eq]; fin_cases i <;> simp)
        have hy01_sum : y 0 1 + y 1 1 + y u₃ 1 = M₁ := by
          have hs4 : ∑ i : Fin 4, y i 1 = y 0 1 + y 1 1 + y 2 1 + y 3 1 := Fin.sum_univ_four _
          have h23 : y 2 1 + y 3 1 = y s₀ 1 + y u₃ 1 := by
            rcases hs0_B with rfl | rfl <;> [(rw [hu3_eq]; dsimp); (rw [hu3_eq]; dsimp; omega)]
          have hys0_1 : y s₀ 1 = 0 := by rw [hy_s0]; simp
          omega
        have hu3_B' : u₃ = 2 ∨ u₃ = 3 := by
          rw [hu3_eq]; rcases hs0_B with rfl | rfl <;> simp
        have hβu3 : β u₃ < D := by rcases hu3_B' with rfl | rfl <;> assumption
        have hyu3_le0 : y u₃ 1 ≤ y 0 1 := hy_ord 0 u₃ (hs₀ ▸ h0_ne) (hs₀ ▸ hu3_ne) (by linarith)
        have hyu3_le1 : y u₃ 1 ≤ y 1 1 := hy_ord 1 u₃ (hs₀ ▸ h1_ne) (hs₀ ▸ hu3_ne) (by linarith)
        have hu3'_ne : π.symm 3 ≠ s₀ := by
          rw [hs₀]; exact fun h => absurd (π.symm.injective h) (by decide)
        have hu3'_0 : y (π.symm 3) 1 = 0 := by simp [y, y₀]
        rcases hfin4 (π.symm 3) with h | h | h | h
        · have : y u₃ 1 ≤ 0 := by rw [← hu3'_0, h]; exact hyu3_le0
          omega
        · have : y u₃ 1 ≤ 0 := by rw [← hu3'_0, h]; exact hyu3_le1
          omega
        · rcases hs0_B with hs | hs
          · exact False.elim (hu3'_ne (h.trans hs.symm))
          · have : π.symm 3 = u₃ := by rw [hu3_eq, hs, h]; rfl
            rwa [← this]
        · rcases hs0_B with hs | hs
          · have : π.symm 3 = u₃ := by rw [hu3_eq, hs, h]; rfl
            rwa [← this]
          · exact False.elim (hu3'_ne (h.trans hs.symm))
      have hy01_sum : y 0 1 + y 1 1 = d₁ + d₂ := by
        have hs4 : ∑ i : Fin 4, y i 1 = y 0 1 + y 1 1 + y 2 1 + y 3 1 := Fin.sum_univ_four _
        have h23 : y 2 1 + y 3 1 = y s₀ 1 + y u₃ 1 := by
          rcases hs0_B with rfl | rfl <;> [(rw [hu3_eq]; dsimp); (rw [hu3_eq]; dsimp; omega)]
        have hys0_1 : y s₀ 1 = 0 := by rw [hy_s0]; simp
        omega
      have hy0_hi := hy1_bounds 0 h0_ne
      have hy1_hi := hy1_bounds 1 h1_ne
      have h01_welf : (y 0 1 : ℤ) * β 0 + (y 1 1 : ℤ) * β 1 ≤ (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 := by
        have hdiff : 0 ≤ ((d₁ : ℤ) - (y 0 1 : ℤ)) * (β 0 - β 1) :=
          mul_nonneg (by omega) (by dsimp [β, σ]; linarith [hβ10])
        have hsumz : (y 1 1 : ℤ) = (d₁ : ℤ) + (d₂ : ℤ) - (y 0 1 : ℤ) := by omega
        have hring : (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 -
            ((y 0 1 : ℤ) * β 0 + ((d₁ : ℤ) + (d₂ : ℤ) - (y 0 1 : ℤ)) * β 1) =
            ((d₁ : ℤ) - (y 0 1 : ℤ)) * (β 0 - β 1) := by ring
        rw [hsumz]; linarith
      let γ : Equiv.Perm (Fin 4) := if a = 0 then Equiv.refl _ else Equiv.swap 0 1
      let τ' : Equiv.Perm (Fin 4) := γ.symm.trans π.symm
      have hπ_τ' : ∀ i : Fin 4, y (τ' i) = y₀ (γ.symm i) := by intro i; dsimp [y, τ']; simp
      have hγ0 : γ.symm a = 0 := by rcases ha with rfl | rfl <;> decide
      have hγ1 : γ.symm ap = 1 := by rcases ha with rfl | rfl <;> decide
      have hγ2 : γ.symm 2 = 2 := by rcases ha with rfl | rfl <;> decide
      have hγ3 : γ.symm 3 = 3 := by rcases ha with rfl | rfl <;> decide
      have hm := hv_max τ'
      have hsum_lhs : ∑ i : Fin 4, typeVal (w i) (y (τ' i)) * σ i =
          α a + (d₁ : ℤ) * β ap + (d₂ : ℤ) * β 2 := by
        have hsum_a : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f a + f ap + f 2 + f 3 := by
          intro f; rcases ha with rfl | rfl <;>
            [(dsimp [ap]; rw [Fin.sum_univ_four]); (dsimp [ap]; rw [Fin.sum_univ_four]; ring)]
        rw [hsum_a]
        simp only [hπ_τ', hγ0, hγ1, hγ2, hγ3]
        have v0 : typeVal (w a) (y₀ 0) * σ a = α a := by rw [typeVal_fin3]; simp [y₀, α]
        have v1 : typeVal (w ap) (y₀ 1) * σ ap = (d₁ : ℤ) * β ap := by
          rw [typeVal_fin3]; simp [y₀, β]; ring
        have v2 : typeVal (w 2) (y₀ 2) * σ 2 = (d₂ : ℤ) * β 2 := by
          rw [typeVal_fin3]; simp [y₀, β]; ring
        have v3 : typeVal (w 3) (y₀ 3) * σ 3 = 0 := by rw [typeVal_fin3]; simp [y₀]
        rw [v0, v1, v2, v3, add_zero]
      have hsum_rhs : ∑ i : Fin 4, typeVal (w i) (y i) * σ i ≤
          α s₀ + (d₁ : ℤ) * β 0 + (d₂ : ℤ) * β 1 := by
        have hsum_b : ∀ f : Fin 4 → ℤ, ∑ i : Fin 4, f i = f 0 + f 1 + f s₀ + f u₃ := by
          intro f; rcases hs0_B with rfl | rfl <;>
            [(rw [hu3_eq]; dsimp; rw [Fin.sum_univ_four]);
             (rw [hu3_eq]; dsimp; rw [Fin.sum_univ_four]; ring)]
        rw [hsum_b, hval_non0 0 0 h0_ne, hval_non0 1 1 h1_ne, hv_s0 s₀,
          hval_non0 u₃ u₃ hu3_ne, hyu3_0]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        linarith [h01_welf]
      rw [hsum_lhs] at hm
      exact le_trans hm hsum_rhs
    exact ⟨s₀, u₁, u₂, u₃, P, c, hs0_B, hu3_eq, hu12_A, hwelf_B, hc_sum4, hw_u3, hdiff_β,
      hPs0_eq, hPu3_0, hs0_u2_P, hu3_u2_P, hPu2_lb, hPu2_ub, hPu2_s0, hPu2_u1,
      hPu1_ub, hPu1_s0, hPu1_u2, hc_water, hc_prio, hcs0_le, hcu1_le, hcu2_le, hobs5⟩

/-- **Sharp `M₁ = 3` (`3 ≤ M₂`) Pair (`(2, 1, 0)`) Closure & `B`-Threshold Theorem**:
On any `β`-sorted `|A| = 2` profile with `1 < |N₀|` and `3 ≤ M₂`, running `(2, 1, 0)` either
immediately produces an `IsTypeCountEFX0 w` allocation (which happens unconditionally whenever
`M₂ = 3`!), or forces `4 ≤ M₂` together with `w b 0 < ((M₂ / 2 : ℕ) : ℤ) * w b 2` for both
`b ∈ {2, 3}` (eliminating all `B → A` envy in `twoCoal_AB_efx0_or_cross_obs`). -/
theorem pair_M1_eq_three_efx0_or_B_lt_half_M2
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₂ : ℕ} (hM₂ : 3 ≤ M₂) :
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then 3 else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (4 ≤ M₂ ∧ ∀ b : Fin 4, (b = 2 ∨ b = 3) → w b 0 < ((M₂ / 2 : ℕ) : ℤ) * w b 2) := by
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  rcases b2_two_slot_sharp_dichotomy (M₁ := 3) (d₁ := 2) (d₂ := 1)
      hpos h0A h1A h2B h3B hβ10 hβ32 hN₀ (by omega) (by omega) (by omega) M₂ with
    hx |
    ⟨s₀, u₁, u₂, u₃, P, c, hs0_B, hu3_eq, hu12_A, _, hc_sum, hw_u3, _,
      hPs0_eq, hPu3_0, _, hu3_u2_P, _, _, hPu2_s0, hPu2_u1,
      _, _, _, hc_water, hc_prio, hcs0_le, hcu1_le, hcu2_le, hobs5⟩ |
    ⟨s₀, ap, b₁, b₂, P, c, hs0_A, hap, hb_pair, hβ_b21, hc_sum, hPb2, hPb1,
      _, hPs0_lb, _, hPs0_ge, hPs0_ub_b1, _, _, hw_s0_ap, _, hc_water, hc_prio, hobsA⟩
  · exact Or.inl hx
  · right
    have hs0_12 : w s₀ 1 < w s₀ 2 := by rcases hs0_B with rfl | rfl <;> assumption
    have hu3_B : u₃ = 2 ∨ u₃ = 3 := by rw [hu3_eq]; rcases hs0_B with rfl | rfl <;> simp
    have hu3_12 : w u₃ 1 < w u₃ 2 := by rcases hu3_B with rfl | rfl <;> assumption
    have hu1_21 : w u₁ 2 < w u₁ 1 := by rcases hu12_A with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hu2_21 : w u₂ 2 < w u₂ 1 := by rcases hu12_A with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hβu2_gt : D < w u₂ 1 * σ u₂ := by
      rw [← hσD u₂]; exact mul_lt_mul_of_pos_right hu2_21 (hσ_pos u₂)
    have hPu2_pos : 0 < P u₂ := by
      have : 0 < w u₃ 1 * σ u₃ := mul_pos (hpos u₃ 1) (hσ_pos u₃)
      simp only [Nat.cast_one, one_mul] at hu3_u2_P
      linarith
    have hPu1_gt_Pu2_D : P u₂ + D < P u₁ := by
      have h := hPu2_u1
      have : ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 1 := by norm_num
      rw [this, one_mul] at h
      linarith
    have hPu1_gt_D : D < P u₁ := by linarith
    have hcu1_pos_gaps : 1 ≤ c u₁ → c u₁ + 1 ≤ c u₂ ∧ c u₁ + 1 ≤ c u₃ := by
      intro hcu1
      constructor
      · have hw := hc_water u₂ u₁ hcu1
        change P u₁ + ((c u₁ - 1 : ℕ) : ℤ) * D ≤ P u₂ + (c u₂ : ℤ) * D at hw
        have hc1_cast : ((c u₁ - 1 : ℕ) : ℤ) * D + D = (c u₁ : ℤ) * D := by
          have : ((c u₁ - 1 : ℕ) : ℤ) = (c u₁ : ℤ) - 1 := by omega
          rw [this]; ring
        have hlt : (c u₁ : ℤ) * D < (c u₂ : ℤ) * D := by linarith
        have hlt' : (c u₁ : ℤ) < (c u₂ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
        omega
      · have hpr := hc_prio u₃ u₁ hu3_12 (le_of_lt hu1_21) hcu1
        change P u₁ + ((c u₁ - 1 : ℕ) : ℤ) * D + 1 ≤ P u₃ + (c u₃ : ℤ) * D at hpr
        rw [hPu3_0, zero_add] at hpr
        have hc1_cast : ((c u₁ - 1 : ℕ) : ℤ) * D + D = (c u₁ : ℤ) * D := by
          have : ((c u₁ - 1 : ℕ) : ℤ) = (c u₁ : ℤ) - 1 := by omega
          rw [this]; ring
        have hlt : (c u₁ : ℤ) * D < (c u₃ : ℤ) * D := by linarith
        have hlt' : (c u₁ : ℤ) < (c u₃ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
        omega
    -- Simplify `(2 - 1 : ℕ) = 1` and `(1 - 1 : ℕ) = 0` in `hobs5` and rule out Disjuncts 3, 4, 5:
    have hobs12 :
        (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < w s₀ 1 + (c u₁ : ℤ) * w s₀ 2) ∨
        (w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < (c u₂ : ℤ) * w s₀ 2) := by
      rcases hobs5 with h1 | h2 | h3 | h4 | ⟨_, h5⟩
      · left; simpa using h1
      · right; simpa using h2
      · exfalso
        have h3' : (c u₃ : ℤ) * w u₃ 2 < w u₃ 1 + (c u₁ : ℤ) * w u₃ 2 := by simpa using h3
        by_cases hcu1 : 1 ≤ c u₁
        · have hg := (hcu1_pos_gaps hcu1).2
          have hm : ((c u₁ : ℤ) + 1) * w u₃ 2 ≤ (c u₃ : ℤ) * w u₃ 2 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₃ 2))
          linarith
        · have hcu1_0 : c u₁ = 0 := by omega
          rw [hcu1_0] at h3'; simp only [Nat.cast_zero, zero_mul, add_zero] at h3'
          by_cases hcu3 : 1 ≤ c u₃
          · have hm : w u₃ 2 ≤ (c u₃ : ℤ) * w u₃ 2 := by
              have : (1 : ℤ) * w u₃ 2 ≤ (c u₃ : ℤ) * w u₃ 2 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₃ 2))
              linarith
            linarith
          · omega
      · exfalso
        have h4' : (c u₃ : ℤ) * w u₃ 2 < (c u₂ : ℤ) * w u₃ 2 := by simpa using h4
        have hm : (c u₂ : ℤ) * w u₃ 2 ≤ (c u₃ : ℤ) * w u₃ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcu2_le) (le_of_lt (hpos u₃ 2))
        linarith
      · exfalso
        have h5' : w u₂ 1 + (c u₂ : ℤ) * w u₂ 2 < w u₂ 1 := by simpa using h5
        have hnn : 0 ≤ (c u₂ : ℤ) * w u₂ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₂ 2))
        linarith
    -- First exclude `M₂ = 3` altogether:
    have hM₂_ge4 : 4 ≤ M₂ := by
      by_contra hlt4
      have hM₂_3 : M₂ = 3 := by omega
      have h3_case : c s₀ = 0 ∧ c u₁ = 0 ∧ w s₀ 0 < w s₀ 2 := by
        rcases hobs12 with h1 | h2
        · have hcu1_0 : c u₁ = 0 := by
            by_contra hne
            have hg := hcu1_pos_gaps (by omega)
            omega
          rw [hcu1_0] at h1; simp only [Nat.cast_zero, zero_mul, add_zero] at h1
          have hcs0_0 : c s₀ = 0 := by
            by_contra hne
            have hm : w s₀ 2 ≤ (c s₀ : ℤ) * w s₀ 2 := by
              have : (1 : ℤ) * w s₀ 2 ≤ (c s₀ : ℤ) * w s₀ 2 :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos s₀ 2))
              linarith
            linarith [hpos s₀ 0]
          rw [hcs0_0] at h1; simp only [Nat.cast_zero, zero_mul, add_zero] at h1
          exact ⟨hcs0_0, hcu1_0, by linarith⟩
        · have hlt_mul : (c s₀ : ℤ) * w s₀ 2 < (c u₂ : ℤ) * w s₀ 2 := by
            linarith [hpos s₀ 0]
          have hcs0_lt_cu2 : (c s₀ : ℤ) < (c u₂ : ℤ) :=
            lt_of_mul_lt_mul_right hlt_mul (le_of_lt (hpos s₀ 2))
          have hcs0_0 : c s₀ = 0 := by omega
          have hcu1_0 : c u₁ = 0 := by omega
          have hcu2_1 : c u₂ = 1 := by omega
          rw [hcs0_0, hcu2_1] at h2; simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero] at h2
          exact ⟨hcs0_0, hcu1_0, by linarith⟩
      rcases h3_case with ⟨hcs0_0, hcu1_0, hs0_02⟩
      have hαs0_lt_D : w s₀ 0 * σ s₀ < D := by
        rw [← hσD s₀]; exact mul_lt_mul_of_pos_right hs0_02 (hσ_pos s₀)
      have hcu3_ge2 : 2 ≤ c u₃ := by omega
      have hwt := hc_water s₀ u₃ (by omega)
      change P u₃ + ((c u₃ - 1 : ℕ) : ℤ) * D ≤ P s₀ + (c s₀ : ℤ) * D at hwt
      rw [hPu3_0, hPs0_eq, hcs0_0] at hwt
      have hge1 : (1 : ℤ) * D ≤ ((c u₃ - 1 : ℕ) : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hwt
      linarith
    have hs0_lt : w s₀ 0 < ((M₂ / 2 : ℕ) : ℤ) * w s₀ 2 := by
      have hcs0_nn : 0 ≤ (c s₀ : ℤ) * w s₀ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos s₀ 2))
      rcases hobs12 with h1 | h2
      · by_cases hcu1 : 1 ≤ c u₁
        · have hg := hcu1_pos_gaps hcu1
          have hle : c u₁ + 1 ≤ M₂ / 2 := by omega
          have hm : ((c u₁ : ℤ) + 1) * w s₀ 2 ≤ ((M₂ / 2 : ℕ) : ℤ) * w s₀ 2 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos s₀ 2))
          linarith
        · have hcu1_0 : c u₁ = 0 := by omega
          rw [hcu1_0] at h1; simp only [Nat.cast_zero, zero_mul, add_zero] at h1
          have hm : (1 : ℤ) * w s₀ 2 ≤ ((M₂ / 2 : ℕ) : ℤ) * w s₀ 2 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos s₀ 2))
          simp only [one_mul] at hm
          linarith
      · have hcu2_hi : c u₂ ≤ M₂ / 2 := by omega
        have hm : (c u₂ : ℤ) * w s₀ 2 ≤ ((M₂ / 2 : ℕ) : ℤ) * w s₀ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcu2_hi) (le_of_lt (hpos s₀ 2))
        linarith
    have hu3_lt : w u₃ 0 < ((M₂ / 2 : ℕ) : ℤ) * w u₃ 2 := by
      have hαs0_lt : w s₀ 0 * σ s₀ < ((M₂ / 2 : ℕ) : ℤ) * D := by
        rw [← hσD s₀, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hs0_lt (hσ_pos s₀)
      have hαu3_lt : w u₃ 0 * σ u₃ < (((M₂ / 2 : ℕ) : ℤ) * w u₃ 2) * σ u₃ := by
        rw [mul_assoc, hσD u₃]; linarith [hw_u3]
      exact lt_of_mul_lt_mul_right hαu3_lt (le_of_lt (hσ_pos u₃))
    refine ⟨hM₂_ge4, fun b hb => ?_⟩
    have hb_or : b = s₀ ∨ b = u₃ := by
      rcases hs0_B with rfl | rfl <;> rcases hb with rfl | rfl <;>
        [exact Or.inl rfl; (rw [hu3_eq]; exact Or.inr rfl);
         (rw [hu3_eq]; exact Or.inr rfl); exact Or.inl rfl]
    rcases hb_or with rfl | rfl
    · exact hs0_lt
    · exact hu3_lt
  · rcases hobsA with hk0 | hcap0 | ⟨hd2_2, _⟩
    · simp only [Nat.cast_one, one_mul] at hk0 hPb1 hPs0_lb
      exact False.elim (conc_d2_eq_one_s0A_no_obs_k0 hpos h0A h1A h2B h3B hN₀
        hs0_A hap hb_pair hPb2 hPb1 hPs0_lb hPs0_ge hw_s0_ap hc_prio hk0)
    · have hb1_12 : w b₁ 1 < w b₁ 2 := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hb2_12 : w b₂ 1 < w b₂ 2 := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      exact False.elim (pair_s0A_no_obs_cap0 hpos (d₁ := 2) (d₂ := 1)
        (by omega) (by omega) (by omega) (by omega) hb1_12 hb2_12 hβ_b21 hc_sum
        hPb2 hPb1 hPs0_ge hPs0_ub_b1 hc_water ⟨hcap0.1, by simpa using hcap0.2⟩)
    · omega

/-- **Two-Coalition `A`-Walrasian Type-`2` Spillover Water-Filling Theorem**:
Assigning `(1, d, 0)` and `(0, M₁ - d, 0)` (`2 * d ≤ M₁`) to `{u_hi, u_lo} = {0, 1}` ordered by
`Δ(u_lo) ≤ Δ(u_hi)` (`Δ(i) = α i - (M₁ - 2d) * β i`), setting seller-optimal `2`-agent Walrasian
prices `(P u_hi, P u_lo)` on `A` and `P 2 = P 3 = 0` on `B`, and pouring `M₂` copies of type `2`
via `(P, bFlag, -α)` priority water-filling eliminates all `A → B` envy, all `B → B` envy, all
`k = 2` intra-`A` envy, all `1 ≤ c j, k = 1` intra-`A` envy, and all `1 ≤ c u_lo` `B → u_lo` envy. -/
theorem twoCoal_A_walrasian_spillover
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₁ d : ℕ} (hd : 2 * d ≤ M₁) (M₂ : ℕ) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    (∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x ∧
      IsTypeCountEFX0 w x) ∨
    (∃ (u_hi u_lo : Fin 4) (P : Fin 4 → ℤ) (c : Fin 4 → ℕ),
      ((u_hi = 0 ∧ u_lo = 1) ∨ (u_hi = 1 ∧ u_lo = 0)) ∧
      w u_lo 0 * σ u_lo - ((M₁ : ℤ) - 2 * (d : ℤ)) * (w u_lo 1 * σ u_lo) ≤
        w u_hi 0 * σ u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * (w u_hi 1 * σ u_hi) ∧
      P u_hi = min (w u_hi 0 * σ u_hi + (d : ℤ) * (w u_hi 1 * σ u_hi))
        (((M₁ - d : ℕ) : ℤ) * (w u_lo 1 * σ u_lo) + w u_hi 0 * σ u_hi -
          ((M₁ : ℤ) - 2 * (d : ℤ)) * (w u_hi 1 * σ u_hi)) ∧
      P u_lo = min (((M₁ - d : ℕ) : ℤ) * (w u_lo 1 * σ u_lo))
        (w u_hi 0 * σ u_hi + (d : ℤ) * (w u_hi 1 * σ u_hi) +
          ((M₁ - d : ℕ) : ℤ) * (w u_lo 1 * σ u_lo) -
          (w u_lo 0 * σ u_lo + (d : ℤ) * (w u_lo 1 * σ u_lo))) ∧
      P 2 = 0 ∧ P 3 = 0 ∧
      0 < P u_hi ∧
      ((M₁ - d : ℕ) : ℤ) * D ≤ P u_lo ∧
      c u_hi + c u_lo + c 2 + c 3 = M₂ ∧
      (∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : Fin 4,
        ((w i 1 < w i 2 ∧ w j 1 < w j 2) ∨ (w i 2 ≤ w i 1 ∧ w j 2 ≤ w j 1)) →
        w j 0 * σ j < w i 0 * σ i → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      ((c u_lo = 0 ∧ 1 ≤ M₁ - d ∧
          w u_hi 0 + (d : ℤ) * w u_hi 1 + (c u_hi : ℤ) * w u_hi 2 <
            ((M₁ - d - 1 : ℕ) : ℤ) * w u_hi 1) ∨
       (c u_hi = 0 ∧
          ((M₁ - d : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2 < (d : ℤ) * w u_lo 1) ∨
       (c u_hi = 0 ∧ 1 ≤ d ∧
          ((M₁ - d : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2 <
            w u_lo 0 + ((d - 1 : ℕ) : ℤ) * w u_lo 1) ∨
       (1 ≤ c u_hi ∧ w u_lo 0 < w u_lo 2 ∧
          ((M₁ - d : ℕ) : ℤ) * w u_lo 1 + (c u_lo : ℤ) * w u_lo 2 <
            (d : ℤ) * w u_lo 1 + (c u_hi : ℤ) * w u_lo 2) ∨
       (∃ b : Fin 4, (b = 2 ∨ b = 3) ∧
          ((c u_lo = 0 ∧ 1 ≤ M₁ - d ∧ (c b : ℤ) * w b 2 < ((M₁ - d - 1 : ℕ) : ℤ) * w b 1) ∨
           ((c b : ℤ) * w b 2 < (d : ℤ) * w b 1 + (c u_hi : ℤ) * w b 2) ∨
           (1 ≤ d ∧ (c b : ℤ) * w b 2 < w b 0 + ((d - 1 : ℕ) : ℤ) * w b 1 + (c u_hi : ℤ) * w b 2) ∨
           (1 ≤ c u_hi ∧
              (c b : ℤ) * w b 2 < w b 0 + (d : ℤ) * w b 1 + ((c u_hi - 1 : ℕ) : ℤ) * w b 2))))) := by
  intro σ D
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hα_pos : ∀ i : Fin 4, 0 < α i := fun i => mul_pos (hpos i 0) (hσ_pos i)
  have hβ0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  let Δ : Fin 4 → ℤ := fun i => α i - ((M₁ : ℤ) - 2 * (d : ℤ)) * β i
  obtain ⟨u_hi, u_lo, hu_pair, hΔ_le⟩ :
      ∃ u_hi u_lo : Fin 4, ((u_hi = 0 ∧ u_lo = 1) ∨ (u_hi = 1 ∧ u_lo = 0)) ∧ Δ u_lo ≤ Δ u_hi := by
    by_cases h01 : Δ 1 ≤ Δ 0
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h01⟩
    · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, le_of_not_ge h01⟩
  have hu_ne : u_hi ≠ u_lo := by rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hhi2 : u_hi ≠ 2 := by rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hhi3 : u_hi ≠ 3 := by rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlo2 : u_lo ≠ 2 := by rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlo3 : u_lo ≠ 3 := by rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hcov : ∀ i : Fin 4, i = u_hi ∨ i = u_lo ∨ i = 2 ∨ i = 3 := by
    intro i; rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp
  have hu_hi_21 : w u_hi 2 < w u_hi 1 := by rcases hu_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hu_lo_21 : w u_lo 2 < w u_lo 1 := by rcases hu_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hβ_hi : D < β u_hi := by rcases hu_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hβ_lo : D < β u_lo := by rcases hu_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hsub_cast : ((M₁ - d : ℕ) : ℤ) = (M₁ : ℤ) - (d : ℤ) := by omega
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = u_hi then (if k = 0 then 1 else if k = 1 then d else 0)
    else if i = u_lo then (if k = 1 then M₁ - d else 0)
    else 0
  have hy_hi : ∀ r : Fin 4, typeVal (w r) (y u_hi) = w r 0 + (d : ℤ) * w r 1 := by
    intro r; rw [typeVal_fin3]; dsimp [y]; simp
  have hy_lo : ∀ r : Fin 4, typeVal (w r) (y u_lo) = ((M₁ - d : ℕ) : ℤ) * w r 1 := by
    intro r; rw [typeVal_fin3]; dsimp [y]; simp [Ne.symm hu_ne]
  have hy_2 : ∀ k : Fin 3, y 2 k = 0 := by
    intro k; dsimp [y]; simp [Ne.symm hhi2, Ne.symm hlo2]
  have hy_3 : ∀ k : Fin 3, y 3 k = 0 := by
    intro k; dsimp [y]; simp [Ne.symm hhi3, Ne.symm hlo3]
  let p_hi : ℤ := min (α u_hi + (d : ℤ) * β u_hi)
    (((M₁ - d : ℕ) : ℤ) * β u_lo + α u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_hi)
  let p_lo : ℤ := min (((M₁ - d : ℕ) : ℤ) * β u_lo)
    (α u_hi + (d : ℤ) * β u_hi + ((M₁ - d : ℕ) : ℤ) * β u_lo - (α u_lo + (d : ℤ) * β u_lo))
  let P : Fin 4 → ℤ := fun i => if i = u_hi then p_hi else if i = u_lo then p_lo else 0
  have hP_hi : P u_hi = p_hi := by simp [P]
  have hP_lo : P u_lo = p_lo := by simp [P, Ne.symm hu_ne]
  have hP_2 : P 2 = 0 := by simp [P, Ne.symm hhi2, Ne.symm hlo2]
  have hP_3 : P 3 = 0 := by simp [P, Ne.symm hhi3, Ne.symm hlo3]
  have hp_hi_pos : 0 < p_hi := by
    refine lt_min ?_ ?_
    · have : 0 ≤ (d : ℤ) * β u_hi := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (lt_trans hD_pos hβ_hi))
      linarith [hα_pos u_hi]
    · have h1 : α u_lo + (d : ℤ) * β u_lo ≤
          ((M₁ - d : ℕ) : ℤ) * β u_lo + α u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_hi := by
        dsimp [Δ] at hΔ_le; rw [hsub_cast]; linarith
      have : 0 ≤ (d : ℤ) * β u_lo := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (lt_trans hD_pos hβ_lo))
      linarith [hα_pos u_lo]
  have hp_lo_lb : ((M₁ - d : ℕ) : ℤ) * D ≤ p_lo := by
    refine le_min ?_ ?_
    · exact mul_le_mul_of_nonneg_left (le_of_lt hβ_lo) (Nat.cast_nonneg _)
    · have h1 : ((M₁ - d : ℕ) : ℤ) * β u_hi ≤
          α u_hi + (d : ℤ) * β u_hi + ((M₁ - d : ℕ) : ℤ) * β u_lo - (α u_lo + (d : ℤ) * β u_lo) := by
        dsimp [Δ] at hΔ_le; rw [hsub_cast]; linarith
      have h2 : ((M₁ - d : ℕ) : ℤ) * D ≤ ((M₁ - d : ℕ) : ℤ) * β u_hi :=
        mul_le_mul_of_nonneg_left (le_of_lt hβ_hi) (Nat.cast_nonneg _)
      linarith
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i
    rcases hcov i with hi | hi | hi | hi
    · rw [hi, hP_hi, hy_hi]
      have hm : p_hi ≤ α u_hi + (d : ℤ) * β u_hi := min_le_left _ _
      have hr : (w u_hi 0 + (d : ℤ) * w u_hi 1) * σ u_hi = α u_hi + (d : ℤ) * β u_hi := by
        dsimp [α, β]; ring
      linarith
    · rw [hi, hP_lo, hy_lo]
      have hm : p_lo ≤ ((M₁ - d : ℕ) : ℤ) * β u_lo := min_le_left _ _
      have hr : ((M₁ - d : ℕ) : ℤ) * w u_lo 1 * σ u_lo = ((M₁ - d : ℕ) : ℤ) * β u_lo := by
        dsimp [β]; ring
      linarith
    · rw [hi, hP_2, typeVal_fin3, hy_2 0, hy_2 1, hy_2 2]; simp
    · rw [hi, hP_3, typeVal_fin3, hy_3 0, hy_3 1, hy_3 2]; simp
  have hwal_hi_lo :
      typeVal (w u_hi) (y u_lo) * σ u_hi - P u_lo ≤ typeVal (w u_hi) (y u_hi) * σ u_hi - P u_hi := by
    rw [hy_lo, hy_hi, hP_lo, hP_hi]
    have hr1 : ((M₁ - d : ℕ) : ℤ) * w u_hi 1 * σ u_hi = ((M₁ - d : ℕ) : ℤ) * β u_hi := by
      dsimp [β]; ring
    have hr2 : (w u_hi 0 + (d : ℤ) * w u_hi 1) * σ u_hi = α u_hi + (d : ℤ) * β u_hi := by
      dsimp [α, β]; ring
    rw [hr1, hr2]
    rcases min_cases (((M₁ - d : ℕ) : ℤ) * β u_lo)
        (α u_hi + (d : ℤ) * β u_hi + ((M₁ - d : ℕ) : ℤ) * β u_lo - (α u_lo + (d : ℤ) * β u_lo)) with
      ⟨hEq, _⟩ | ⟨hEq, _⟩
    · have hp : p_lo = ((M₁ - d : ℕ) : ℤ) * β u_lo := hEq
      have hm : p_hi ≤ ((M₁ - d : ℕ) : ℤ) * β u_lo + α u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_hi :=
        min_le_right _ _
      rw [hp]; rw [hsub_cast] at hm ⊢; linarith
    · have hp : p_lo = α u_hi + (d : ℤ) * β u_hi + ((M₁ - d : ℕ) : ℤ) * β u_lo -
          (α u_lo + (d : ℤ) * β u_lo) := hEq
      have hm : p_hi ≤ α u_hi + (d : ℤ) * β u_hi := min_le_left _ _
      have hΔ : α u_lo - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_lo ≤
          α u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_hi := hΔ_le
      rw [hp, hsub_cast]; linarith
  have hwal_lo_hi :
      typeVal (w u_lo) (y u_hi) * σ u_lo - P u_hi ≤ typeVal (w u_lo) (y u_lo) * σ u_lo - P u_lo := by
    rw [hy_hi, hy_lo, hP_hi, hP_lo]
    have hr1 : (w u_lo 0 + (d : ℤ) * w u_lo 1) * σ u_lo = α u_lo + (d : ℤ) * β u_lo := by
      dsimp [α, β]; ring
    have hr2 : ((M₁ - d : ℕ) : ℤ) * w u_lo 1 * σ u_lo = ((M₁ - d : ℕ) : ℤ) * β u_lo := by
      dsimp [β]; ring
    rw [hr1, hr2]
    rcases min_cases (α u_hi + (d : ℤ) * β u_hi)
        (((M₁ - d : ℕ) : ℤ) * β u_lo + α u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_hi) with
      ⟨hEq, _⟩ | ⟨hEq, _⟩
    · have hp : p_hi = α u_hi + (d : ℤ) * β u_hi := hEq
      have hm : p_lo ≤ α u_hi + (d : ℤ) * β u_hi + ((M₁ - d : ℕ) : ℤ) * β u_lo -
          (α u_lo + (d : ℤ) * β u_lo) := min_le_right _ _
      rw [hp]; linarith
    · have hp : p_hi = ((M₁ - d : ℕ) : ℤ) * β u_lo + α u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_hi := hEq
      have hm : p_lo ≤ ((M₁ - d : ℕ) : ℤ) * β u_lo := min_le_left _ _
      have hΔ : α u_lo - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_lo ≤
          α u_hi - ((M₁ : ℤ) - 2 * (d : ℤ)) * β u_hi := hΔ_le
      rw [hp]; rw [hsub_cast] at hm ⊢; linarith
  let L : ℤ := 1 + ∑ l : Fin 4, α l
  have hα_lt_L : ∀ i : Fin 4, α i < L := by
    intro i
    have hle : α i ≤ ∑ l : Fin 4, α l :=
      Finset.single_le_sum (f := α) (fun l _ => le_of_lt (hα_pos l)) (Finset.mem_univ i)
    dsimp [L]; linarith
  have hL_pos : 0 < L := by linarith [hα_pos 0, hα_lt_L 0]
  let bFlag : Fin 4 → ℤ := fun i => if w i 2 ≤ w i 1 then 1 else 0
  have hbFlag_bds : ∀ i : Fin 4, 0 ≤ bFlag i ∧ bFlag i ≤ 1 := by
    intro i; dsimp [bFlag]; split_ifs <;> omega
  let Pkey : Fin 4 → ℤ := fun i => (2 * P i + bFlag i) * L + (L - α i)
  let Dkey : ℤ := 2 * D * L
  have hDkey_pos : 0 < Dkey := mul_pos (by linarith) hL_pos
  rcases exists_discrete_waterfill Pkey hDkey_pos M₂ with ⟨c, hc_sum, hc_wk⟩
  have hrem_bds : ∀ i : Fin 4, 1 ≤ L - α i ∧ L - α i ≤ L - 1 := by
    intro i; have := hα_pos i; have := hα_lt_L i; omega
  have hc_water : ∀ i j : Fin 4, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D := by
    intro i j hcj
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
  have hc_prio : ∀ i j : Fin 4, w i 1 < w i 2 → w j 2 ≤ w j 1 → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D := by
    intro i j hi_lt hj_le hcj
    have hwk := hc_wk i j hcj
    have hfi : bFlag i = 0 := by dsimp [bFlag]; simp [not_le.mpr hi_lt]
    have hfj : bFlag j = 1 := by dsimp [bFlag]; simp [hj_le]
    dsimp [Pkey, Dkey] at hwk; rw [hfi, hfj] at hwk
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
  have hc_alpha : ∀ i j : Fin 4,
      ((w i 1 < w i 2 ∧ w j 1 < w j 2) ∨ (w i 2 ≤ w i 1 ∧ w j 2 ≤ w j 1)) →
      α j < α i → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D := by
    intro i j hsame hα_lt hcj
    have hwk := hc_wk i j hcj
    have hfeq : bFlag i = bFlag j := by
      rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · dsimp [bFlag]; simp [not_le.mpr hi, not_le.mpr hj]
      · dsimp [bFlag]; simp [hi, hj]
    dsimp [Pkey, Dkey] at hwk; rw [hfeq] at hwk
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
  have hk3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k => by fin_cases k <;> simp
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  have halloc_x : IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) x := by
    intro k
    have hs4 : ∑ i : Fin 4, x i k = x 0 k + x 1 k + x 2 k + x 3 k := Fin.sum_univ_four _
    have hc4 : c 0 + c 1 + c 2 + c 3 = M₂ := by simpa [Fin.sum_univ_four] using hc_sum
    rw [hs4]
    rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk3 k with rfl | rfl | rfl <;>
      simp [x, y] <;> omega
  by_cases hefx : IsTypeCountEFX0 w x
  · exact Or.inl ⟨x, halloc_x, hefx⟩
  right
  have hc_sum4 : c u_hi + c u_lo + c 2 + c 3 = M₂ := by
    have hc4 : c 0 + c 1 + c 2 + c 3 = M₂ := by simpa [Fin.sum_univ_four] using hc_sum
    rcases hu_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨u_hi, u_lo, P, c, hu_pair, hΔ_le, hP_hi, hP_lo, hP_2, hP_3,
    by rwa [hP_hi], by rwa [hP_lo], hc_sum4, hc_water, hc_prio, hc_alpha, ?_⟩
  have hx_val : ∀ r l : Fin 4, typeVal (w r) (x l) = typeVal (w r) (y l) + (c l : ℤ) * w r 2 := by
    intro r l
    change typeVal (w r) (fun k => y l k + if k = 2 then c l else 0) = _
    rw [typeVal_add]; congr 1; unfold typeVal; rw [Fin.sum_univ_three]; simp
  by_contra hnone
  apply hefx
  intro i j k hxk
  rcases hcov j with hj | hj | hj | hj
  · -- j = u_hi
    rw [hj] at hxk ⊢
    rcases hcov i with hi | hi | hi | hi
    · rw [hi]
      have : 0 < w u_hi k := hpos u_hi k
      linarith
    · -- i = u_lo, j = u_hi
      rw [hi]
      by_cases hchi : 1 ≤ c u_hi
      · have hk2 : typeVal (w u_lo) (x u_hi) - w u_lo 2 ≤ typeVal (w u_lo) (x u_lo) := by
          have hwt := hc_water u_lo u_hi hchi
          have hc_sub : ((c u_hi - 1 : ℕ) : ℤ) * D = (c u_hi : ℤ) * D - D := by
            have : ((c u_hi - 1 : ℕ) : ℤ) = (c u_hi : ℤ) - 1 := by omega
            rw [this]; ring
          have hmul : (typeVal (w u_lo) (x u_hi) - w u_lo 2) * σ u_lo ≤
              typeVal (w u_lo) (x u_lo) * σ u_lo := by
            rw [hx_val, hx_val, sub_mul, add_mul, add_mul, mul_assoc, mul_assoc, hσD u_lo]
            linarith [hwal_lo_hi]
          exact le_of_mul_le_mul_right hmul (hσ_pos u_lo)
        rcases hk3 k with rfl | rfl | rfl
        · by_cases hw02 : w u_lo 2 ≤ w u_lo 0
          · linarith
          · push Not at hw02
            by_contra hgt; push Not at hgt
            rw [hx_val, hx_val, hy_hi, hy_lo] at hgt
            exact hnone (Or.inr (Or.inr (Or.inr (Or.inl ⟨hchi, hw02, by linarith⟩))))
        · linarith
        · exact hk2
      · have hchi0 : c u_hi = 0 := by omega
        rcases hk3 k with rfl | rfl | rfl
        · by_contra hgt; push Not at hgt
          rw [hx_val, hx_val, hy_hi, hy_lo, hchi0] at hgt
          simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
          exact hnone (Or.inr (Or.inl ⟨hchi0, by linarith⟩))
        · have hd1 : 1 ≤ d := by simpa [x, y] using hxk
          by_contra hgt; push Not at hgt
          rw [hx_val, hx_val, hy_hi, hy_lo, hchi0] at hgt
          simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
          have hd_sub : ((d - 1 : ℕ) : ℤ) * w u_lo 1 = (d : ℤ) * w u_lo 1 - w u_lo 1 := by
            have : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
            rw [this]; ring
          exact hnone (Or.inr (Or.inr (Or.inl ⟨hchi0, hd1, by linarith⟩)))
        · exfalso; simp [x, y, hchi0] at hxk
    · -- i = 2, j = u_hi
      rw [hi]
      have hv2 : typeVal (w 2) (x 2) = (c 2 : ℤ) * w 2 2 := by
        rw [hx_val, typeVal_fin3, hy_2 0, hy_2 1, hy_2 2]; simp
      rcases hk3 k with rfl | rfl | rfl
      · by_contra hgt; push Not at hgt
        rw [hv2, hx_val, hy_hi] at hgt
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨2, Or.inl rfl, Or.inr (Or.inl (by linarith))⟩))))
      · have hd1 : 1 ≤ d := by simpa [x, y] using hxk
        by_contra hgt; push Not at hgt
        rw [hv2, hx_val, hy_hi] at hgt
        have hd_sub : ((d - 1 : ℕ) : ℤ) * w 2 1 = (d : ℤ) * w 2 1 - w 2 1 := by
          have : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          rw [this]; ring
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨2, Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨hd1, by linarith⟩))⟩))))
      · have hchi1 : 1 ≤ c u_hi := by simpa [x, y] using hxk
        by_contra hgt; push Not at hgt
        rw [hv2, hx_val, hy_hi] at hgt
        have hc_sub : ((c u_hi - 1 : ℕ) : ℤ) * w 2 2 = (c u_hi : ℤ) * w 2 2 - w 2 2 := by
          have : ((c u_hi - 1 : ℕ) : ℤ) = (c u_hi : ℤ) - 1 := by omega
          rw [this]; ring
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨2, Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨hchi1, by linarith⟩))⟩))))
    · -- i = 3, j = u_hi
      rw [hi]
      have hv3 : typeVal (w 3) (x 3) = (c 3 : ℤ) * w 3 2 := by
        rw [hx_val, typeVal_fin3, hy_3 0, hy_3 1, hy_3 2]; simp
      rcases hk3 k with rfl | rfl | rfl
      · by_contra hgt; push Not at hgt
        rw [hv3, hx_val, hy_hi] at hgt
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨3, Or.inr rfl, Or.inr (Or.inl (by linarith))⟩))))
      · have hd1 : 1 ≤ d := by simpa [x, y] using hxk
        by_contra hgt; push Not at hgt
        rw [hv3, hx_val, hy_hi] at hgt
        have hd_sub : ((d - 1 : ℕ) : ℤ) * w 3 1 = (d : ℤ) * w 3 1 - w 3 1 := by
          have : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          rw [this]; ring
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨3, Or.inr rfl, Or.inr (Or.inr (Or.inl ⟨hd1, by linarith⟩))⟩))))
      · have hchi1 : 1 ≤ c u_hi := by simpa [x, y] using hxk
        by_contra hgt; push Not at hgt
        rw [hv3, hx_val, hy_hi] at hgt
        have hc_sub : ((c u_hi - 1 : ℕ) : ℤ) * w 3 2 = (c u_hi : ℤ) * w 3 2 - w 3 2 := by
          have : ((c u_hi - 1 : ℕ) : ℤ) = (c u_hi : ℤ) - 1 := by omega
          rw [this]; ring
        exact hnone (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨3, Or.inr rfl, Or.inr (Or.inr (Or.inr ⟨hchi1, by linarith⟩))⟩))))
  · -- j = u_lo
    rw [hj] at hxk ⊢
    rcases hcov i with hi | hi | hi | hi
    · -- i = u_hi, j = u_lo
      rw [hi]
      by_cases hclo : 1 ≤ c u_lo
      · have hk2 : typeVal (w u_hi) (x u_lo) - w u_hi 2 ≤ typeVal (w u_hi) (x u_hi) := by
          have hwt := hc_water u_hi u_lo hclo
          have hc_sub : ((c u_lo - 1 : ℕ) : ℤ) * D = (c u_lo : ℤ) * D - D := by
            have : ((c u_lo - 1 : ℕ) : ℤ) = (c u_lo : ℤ) - 1 := by omega
            rw [this]; ring
          have hmul : (typeVal (w u_hi) (x u_lo) - w u_hi 2) * σ u_hi ≤
              typeVal (w u_hi) (x u_hi) * σ u_hi := by
            rw [hx_val, hx_val, sub_mul, add_mul, add_mul, mul_assoc, mul_assoc, hσD u_hi]
            linarith [hwal_hi_lo]
          exact le_of_mul_le_mul_right hmul (hσ_pos u_hi)
        rcases hk3 k with rfl | rfl | rfl
        · exfalso; simp [x, y, Ne.symm hu_ne] at hxk
        · linarith
        · exact hk2
      · have hclo0 : c u_lo = 0 := by omega
        rcases hk3 k with rfl | rfl | rfl
        · exfalso; simp [x, y, Ne.symm hu_ne] at hxk
        · have hMd1 : 1 ≤ M₁ - d := by simpa [x, y, Ne.symm hu_ne] using hxk
          by_contra hgt; push Not at hgt
          rw [hx_val, hx_val, hy_hi, hy_lo, hclo0] at hgt
          simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
          have hm_sub : ((M₁ - d - 1 : ℕ) : ℤ) * w u_hi 1 =
              ((M₁ - d : ℕ) : ℤ) * w u_hi 1 - w u_hi 1 := by
            have : ((M₁ - d - 1 : ℕ) : ℤ) = ((M₁ - d : ℕ) : ℤ) - 1 := by omega
            rw [this]; ring
          exact hnone (Or.inl ⟨hclo0, hMd1, by linarith⟩)
        · exfalso; simp [x, y, Ne.symm hu_ne, hclo0] at hxk
    · rw [hi]
      have : 0 < w u_lo k := hpos u_lo k
      linarith
    · -- i = 2, j = u_lo
      rw [hi]
      have hv2 : typeVal (w 2) (x 2) = (c 2 : ℤ) * w 2 2 := by
        rw [hx_val, typeVal_fin3, hy_2 0, hy_2 1, hy_2 2]; simp
      by_cases hclo : 1 ≤ c u_lo
      · have hpr := hc_prio 2 u_lo h2B (le_of_lt hu_lo_21) hclo
        rw [hP_lo, hP_2, zero_add] at hpr
        have hc_sub : ((c u_lo - 1 : ℕ) : ℤ) * D = (c u_lo : ℤ) * D - D := by
          have : ((c u_lo - 1 : ℕ) : ℤ) = (c u_lo : ℤ) - 1 := by omega
          rw [this]; ring
        have hltD : (((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ) - 1) * D < (c 2 : ℤ) * D := by
          have : (((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ) - 1) * D =
              ((M₁ - d : ℕ) : ℤ) * D + ((c u_lo : ℤ) * D - D) := by ring
          linarith [hp_lo_lb]
        have hlt_c : ((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ) - 1 < (c 2 : ℤ) :=
          lt_of_mul_lt_mul_right hltD (le_of_lt hD_pos)
        have hle_c : (M₁ - d) + c u_lo ≤ c 2 := by omega
        have hm1 : ((M₁ - d : ℕ) : ℤ) * w 2 1 ≤ ((M₁ - d : ℕ) : ℤ) * w 2 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt h2B) (Nat.cast_nonneg _)
        have hm2 : (((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ)) * w 2 2 ≤ (c 2 : ℤ) * w 2 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle_c) (le_of_lt (hpos 2 2))
        rw [hx_val, hy_lo, hv2]
        have := hpos 2 k
        linarith
      · have hclo0 : c u_lo = 0 := by omega
        rcases hk3 k with rfl | rfl | rfl
        · exfalso; simp [x, y, Ne.symm hu_ne] at hxk
        · have hMd1 : 1 ≤ M₁ - d := by simpa [x, y, Ne.symm hu_ne] using hxk
          by_contra hgt; push Not at hgt
          rw [hv2, hx_val, hy_lo, hclo0] at hgt
          simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
          have hm_sub : ((M₁ - d - 1 : ℕ) : ℤ) * w 2 1 = ((M₁ - d : ℕ) : ℤ) * w 2 1 - w 2 1 := by
            have : ((M₁ - d - 1 : ℕ) : ℤ) = ((M₁ - d : ℕ) : ℤ) - 1 := by omega
            rw [this]; ring
          exact hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨2, Or.inl rfl, Or.inl ⟨hclo0, hMd1, by linarith⟩⟩))))
        · exfalso; simp [x, y, Ne.symm hu_ne, hclo0] at hxk
    · -- i = 3, j = u_lo
      rw [hi]
      have hv3 : typeVal (w 3) (x 3) = (c 3 : ℤ) * w 3 2 := by
        rw [hx_val, typeVal_fin3, hy_3 0, hy_3 1, hy_3 2]; simp
      by_cases hclo : 1 ≤ c u_lo
      · have hpr := hc_prio 3 u_lo h3B (le_of_lt hu_lo_21) hclo
        rw [hP_lo, hP_3, zero_add] at hpr
        have hc_sub : ((c u_lo - 1 : ℕ) : ℤ) * D = (c u_lo : ℤ) * D - D := by
          have : ((c u_lo - 1 : ℕ) : ℤ) = (c u_lo : ℤ) - 1 := by omega
          rw [this]; ring
        have hltD : (((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ) - 1) * D < (c 3 : ℤ) * D := by
          have : (((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ) - 1) * D =
              ((M₁ - d : ℕ) : ℤ) * D + ((c u_lo : ℤ) * D - D) := by ring
          linarith [hp_lo_lb]
        have hlt_c : ((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ) - 1 < (c 3 : ℤ) :=
          lt_of_mul_lt_mul_right hltD (le_of_lt hD_pos)
        have hle_c : (M₁ - d) + c u_lo ≤ c 3 := by omega
        have hm1 : ((M₁ - d : ℕ) : ℤ) * w 3 1 ≤ ((M₁ - d : ℕ) : ℤ) * w 3 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt h3B) (Nat.cast_nonneg _)
        have hm2 : (((M₁ - d : ℕ) : ℤ) + (c u_lo : ℤ)) * w 3 2 ≤ (c 3 : ℤ) * w 3 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle_c) (le_of_lt (hpos 3 2))
        rw [hx_val, hy_lo, hv3]
        have := hpos 3 k
        linarith
      · have hclo0 : c u_lo = 0 := by omega
        rcases hk3 k with rfl | rfl | rfl
        · exfalso; simp [x, y, Ne.symm hu_ne] at hxk
        · have hMd1 : 1 ≤ M₁ - d := by simpa [x, y, Ne.symm hu_ne] using hxk
          by_contra hgt; push Not at hgt
          rw [hv3, hx_val, hy_lo, hclo0] at hgt
          simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
          have hm_sub : ((M₁ - d - 1 : ℕ) : ℤ) * w 3 1 = ((M₁ - d : ℕ) : ℤ) * w 3 1 - w 3 1 := by
            have : ((M₁ - d - 1 : ℕ) : ℤ) = ((M₁ - d : ℕ) : ℤ) - 1 := by omega
            rw [this]; ring
          exact hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨3, Or.inr rfl, Or.inl ⟨hclo0, hMd1, by linarith⟩⟩))))
        · exfalso; simp [x, y, Ne.symm hu_ne, hclo0] at hxk
  · rw [hj] at hxk ⊢
    exact coalitionA_b2_waterfill_no_envy_zero (fun l => hpos l 2) hy_2 hP_2 (hsurp i) (hc_water i 2) k hxk
  · rw [hj] at hxk ⊢
    exact coalitionA_b2_waterfill_no_envy_zero (fun l => hpos l 2) hy_3 hP_3 (hsurp i) (hc_water i 3) k hxk

/-- Pure `ℤ`-linear contradiction combining `(2, 1, 0)` pair, `d = 1` two-coalition `A`,
and `d = 0` two-coalition `A` obstructions at `M₁ = 3, 4 ≤ M₂`. -/
private lemma m1_eq_three_cross_absurd
    {D M2D α0 α1 αs β0 β1 β2 : ℤ}
    {Cs0 Cu1 Cu2 Pu1 Pu2 : ℤ}
    {α_hi1 α_lo1 β_hi1 β_lo1 Phi1 Plo1 C1_hi C1_lo C1_bmin C1_bmax : ℤ}
    {α_hi0 α_lo0 β_hi0 β_lo0 Phi0 Plo0 C0_hi C0_lo C0_bmin C0_bmax : ℤ}
    (hD : 0 < D) (hM2 : 4 * D ≤ M2D)
    (hα0 : 0 < α0) (hα1 : 0 < α1)
    (hβ0 : D < β0) (hβ1 : D < β1) (hβ10 : β1 ≤ β0) (hβ2_pos : 0 < β2) (hβ2_lt : β2 < D)
    (hwelf0 : α0 + 2 * β1 + β2 ≤ αs + 2 * β0 + β1)
    (hwelf1 : α1 + 2 * β0 + β2 ≤ αs + 2 * β0 + β1)
    (hCs0_nn : 0 ≤ Cs0) (hCu1_nn : 0 ≤ Cu1)
    (hC_sum : Cs0 + Cu1 + 2 * Cu2 = M2D)
    (hαs_lb : Cu2 - D ≤ αs + Cs0) (hαs_ub : αs + Cs0 < Cu2)
    (hβ2_Pu2 : β2 ≤ Pu2) (hPu2_lt : Pu2 < D) (hPu2_ub : Pu2 ≤ αs + β1 - α1)
    (hPu1_lb : Pu2 + β1 ≤ Pu1) (hPu1_ub1 : Pu1 ≤ 2 * β0)
    (hPu1_ub2 : Pu1 ≤ αs + 2 * β0 - α0) (hPu1_ub3 : Pu1 ≤ Pu2 + β0)
    (hCu1_wt : Cu2 - D ≤ Pu1 + Cu1)
    (hN0 : (β0 < α0 ∧ β1 < α1) ∨ D < αs)
    (hPu2_lb : αs + β1 - α1 ≤ Pu2 ∨ αs + 2 * β0 - α0 - β1 ≤ Pu2)
    -- d = 1
    (hu1 : (α_hi1 = α0 ∧ β_hi1 = β0 ∧ α_lo1 = α1 ∧ β_lo1 = β1) ∨
           (α_hi1 = α1 ∧ β_hi1 = β1 ∧ α_lo1 = α0 ∧ β_lo1 = β0))
    (hΔ1 : α_lo1 - β_lo1 ≤ α_hi1 - β_hi1)
    (hPhi1_gt : D < Phi1)
    (hPhi1_eq : Phi1 = min (α_hi1 + β_hi1) (2 * β_lo1 + α_hi1 - β_hi1))
    (hPlo1_eq : Plo1 = min (2 * β_lo1) (α_hi1 + β_hi1 + β_lo1 - α_lo1))
    (hC1_lo_nn : 0 ≤ C1_lo)
    (hC1_ble : C1_bmin ≤ C1_bmax) (hC1_bgap : C1_bmax ≤ C1_bmin + D)
    (hC1_sum : C1_hi + C1_lo + C1_bmin + C1_bmax = M2D)
    (hC1_wt_lo : C1_bmax - D ≤ Plo1 + C1_lo)
    (hC1_hi_cases : C1_hi = 0 ∨ (D ≤ C1_hi ∧ Phi1 + C1_hi - D < C1_bmin ∧
      C1_hi + D ≤ C1_bmin ∧ Phi1 + C1_hi - D ≤ Plo1 + C1_lo))
    (hC1_lo_cases : C1_lo = 0 ∨ (D ≤ C1_lo ∧ Plo1 + C1_lo - D < C1_bmin ∧
      C1_lo + 2 * D ≤ C1_bmin ∧ Plo1 + C1_lo - D ≤ Phi1 + C1_hi))
    (hobs1 : (C1_hi = 0 ∧ 2 * β_lo1 + C1_lo < α_lo1) ∨
             (D ≤ C1_hi ∧ α_lo1 < D ∧ 2 * β_lo1 + C1_lo < β_lo1 + C1_hi ∧ C1_lo + 2 * D ≤ C1_hi) ∨
             (C1_bmin < αs + C1_hi ∧ C1_bmin + D ≤ Cu2 - Cs0 + C1_hi))
    -- d = 0
    (hu0 : (α_hi0 = α0 ∧ β_hi0 = β0 ∧ α_lo0 = α1 ∧ β_lo0 = β1) ∨
           (α_hi0 = α1 ∧ β_hi0 = β1 ∧ α_lo0 = α0 ∧ β_lo0 = β0))
    (hΔ0 : α_lo0 - 3 * β_lo0 ≤ α_hi0 - 3 * β_hi0)
    (hPhi0_gt : 0 < Phi0)
    (hPhi0_eq : Phi0 = min α_hi0 (3 * β_lo0 + α_hi0 - 3 * β_hi0))
    (hPlo0_eq : Plo0 = min (3 * β_lo0) (α_hi0 + 3 * β_lo0 - α_lo0))
    (hC0_hi_nn : 0 ≤ C0_hi) (hC0_lo_nn : 0 ≤ C0_lo)
    (hC0_bmin_pos : D ≤ C0_bmin) (hC0_ble : C0_bmin ≤ C0_bmax) (hC0_bgap : C0_bmax ≤ C0_bmin + D)
    (hC0_sum : C0_hi + C0_lo + C0_bmin + C0_bmax = M2D)
    (hC0_wt_hi : C0_bmax - D ≤ Phi0 + C0_hi) (hC0_wt_lo : C0_bmax - D ≤ Plo0 + C0_lo)
    (hC0_hi_cases : C0_hi = 0 ∨ (D ≤ C0_hi ∧ Phi0 + C0_hi - D < C0_bmin ∧
      C0_hi ≤ C0_bmin ∧ Phi0 + C0_hi - D ≤ Plo0 + C0_lo))
    (hC0_lo_cases : C0_lo = 0 ∨ (D ≤ C0_lo ∧ Plo0 + C0_lo - D < C0_bmin ∧
      C0_lo + 3 * D ≤ C0_bmin ∧ Plo0 + C0_lo - D ≤ Phi0 + C0_hi))
    (hobs0 : (C0_lo = 0 ∧ α_hi0 + C0_hi < 2 * β_hi0) ∨
             (D ≤ C0_hi ∧ α_lo0 < D ∧ 3 * β_lo0 + C0_lo < C0_hi ∧ C0_lo + 4 * D ≤ C0_hi) ∨
             (C0_lo = 0 ∧ C0_bmin ≤ D) ∨
             (D ≤ C0_hi ∧ C0_bmin < αs + C0_hi - D ∧ C0_bmin + 2 * D ≤ Cu2 - Cs0 + C0_hi)) :
    False := by
  rcases hu1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hu0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hobs1 with h1A | h1K | h1B <;>
    rcases hobs0 with h0A | h0K | h0C | h0B <;>
    grind

/-- Extract normalized `ℤ`-linear bounds from `twoCoal_A_walrasian_spillover` at `(M₁, d) = (3, 1)`. -/
private lemma m1_eq_three_d1_extract
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₂ : ℕ} (hM2_ge4 : 4 ≤ M₂)
    (hno : ¬∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then 3 else M₂) x ∧
      IsTypeCountEFX0 w x)
    {αs : ℤ} {cs0 cu2 : ℕ}
    (hαb_le : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
      w b 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b, w l 2) ≤ αs)
    (hαs_ub : αs + (cs0 : ℤ) * (∏ l : Fin 4, w l 2) < (cu2 : ℤ) * (∏ l : Fin 4, w l 2)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    ∃ (u_hi1 u_lo1 : Fin 4) (Phi1 Plo1 C1_hi C1_lo C1_bmin C1_bmax : ℤ),
      ((u_hi1 = 0 ∧ u_lo1 = 1) ∨ (u_hi1 = 1 ∧ u_lo1 = 0)) ∧
      α u_lo1 - β u_lo1 ≤ α u_hi1 - β u_hi1 ∧
      D < Phi1 ∧
      Phi1 = min (α u_hi1 + β u_hi1) (2 * β u_lo1 + α u_hi1 - β u_hi1) ∧
      Plo1 = min (2 * β u_lo1) (α u_hi1 + β u_hi1 + β u_lo1 - α u_lo1) ∧
      0 ≤ C1_lo ∧ C1_bmin ≤ C1_bmax ∧ C1_bmax ≤ C1_bmin + D ∧
      C1_hi + C1_lo + C1_bmin + C1_bmax = (M₂ : ℤ) * D ∧
      C1_bmax - D ≤ Plo1 + C1_lo ∧
      (C1_hi = 0 ∨ (D ≤ C1_hi ∧ Phi1 + C1_hi - D < C1_bmin ∧
        C1_hi + D ≤ C1_bmin ∧ Phi1 + C1_hi - D ≤ Plo1 + C1_lo)) ∧
      (C1_lo = 0 ∨ (D ≤ C1_lo ∧ Plo1 + C1_lo - D < C1_bmin ∧
        C1_lo + 2 * D ≤ C1_bmin ∧ Plo1 + C1_lo - D ≤ Phi1 + C1_hi)) ∧
      ((C1_hi = 0 ∧ 2 * β u_lo1 + C1_lo < α u_lo1) ∨
       (D ≤ C1_hi ∧ α u_lo1 < D ∧ 2 * β u_lo1 + C1_lo < β u_lo1 + C1_hi ∧ C1_lo + 2 * D ≤ C1_hi) ∨
       (C1_bmin < αs + C1_hi ∧ C1_bmin + D ≤ (cu2 : ℤ) * D - (cs0 : ℤ) * D + C1_hi)) := by
  intro σ D α β
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hα_pos : ∀ i : Fin 4, 0 < α i := fun i => mul_pos (hpos i 0) (hσ_pos i)
  have hβ0_gt : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1_gt : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  rcases twoCoal_A_walrasian_spillover hpos h0A h1A h2B h3B (M₁ := 3) (d := 1) (by omega) M₂ with
    hx | ⟨u_hi1, u_lo1, P₁, c₁, hu1_pair, hΔ1_raw, hP1_hi_eq, hP1_lo_eq, hP1_2, hP1_3,
          _, hP1_lo_ge, hc1_sum, hc1_water, hc1_prio, _, hobs1_raw⟩
  · exact False.elim (hno hx)
  have hu_hi1_21 : w u_hi1 2 < w u_hi1 1 := by rcases hu1_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hu_lo1_21 : w u_lo1 2 < w u_lo1 1 := by rcases hu1_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hβ_hi1_gt : D < β u_hi1 := by rcases hu1_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hβ_lo1_gt : D < β u_lo1 := by rcases hu1_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hΔ1 : α u_lo1 - β u_lo1 ≤ α u_hi1 - β u_hi1 := by
    change α u_lo1 - ((3 : ℕ) - 2 * (1 : ℕ) : ℤ) * β u_lo1 ≤
      α u_hi1 - ((3 : ℕ) - 2 * (1 : ℕ) : ℤ) * β u_hi1 at hΔ1_raw
    norm_num at hΔ1_raw; linarith
  have hP1_hi_eq' : P₁ u_hi1 = min (α u_hi1 + β u_hi1) (2 * β u_lo1 + α u_hi1 - β u_hi1) := by
    have h := hP1_hi_eq
    change P₁ u_hi1 = min (α u_hi1 + ((1 : ℕ) : ℤ) * β u_hi1)
      (((3 - 1 : ℕ) : ℤ) * β u_lo1 + α u_hi1 - ((3 : ℕ) - 2 * (1 : ℕ) : ℤ) * β u_hi1) at h
    have h1 : α u_hi1 + ((1 : ℕ) : ℤ) * β u_hi1 = α u_hi1 + β u_hi1 := by norm_num
    have h2 : ((3 - 1 : ℕ) : ℤ) * β u_lo1 + α u_hi1 - ((3 : ℕ) - 2 * (1 : ℕ) : ℤ) * β u_hi1 =
        2 * β u_lo1 + α u_hi1 - β u_hi1 := by norm_num
    rw [h1, h2] at h; exact h
  have hP1_lo_eq' : P₁ u_lo1 = min (2 * β u_lo1) (α u_hi1 + β u_hi1 + β u_lo1 - α u_lo1) := by
    have h := hP1_lo_eq
    change P₁ u_lo1 = min (((3 - 1 : ℕ) : ℤ) * β u_lo1)
      (α u_hi1 + ((1 : ℕ) : ℤ) * β u_hi1 + ((3 - 1 : ℕ) : ℤ) * β u_lo1 -
        (α u_lo1 + ((1 : ℕ) : ℤ) * β u_lo1)) at h
    have h2 : α u_hi1 + ((1 : ℕ) : ℤ) * β u_hi1 + ((3 - 1 : ℕ) : ℤ) * β u_lo1 -
        (α u_lo1 + ((1 : ℕ) : ℤ) * β u_lo1) = α u_hi1 + β u_hi1 + β u_lo1 - α u_lo1 := by
      norm_num; ring
    have h1 : ((3 - 1 : ℕ) : ℤ) * β u_lo1 = 2 * β u_lo1 := by norm_num
    rw [h2, h1] at h; exact h
  have hPhi1_gt : D < P₁ u_hi1 := by
    rw [hP1_hi_eq']; exact lt_min (by linarith [hα_pos u_hi1]) (by linarith [hα_pos u_lo1])
  have hPlo1_ge : 2 * D ≤ P₁ u_lo1 := by
    change ((3 - 1 : ℕ) : ℤ) * D ≤ P₁ u_lo1 at hP1_lo_ge
    norm_num at hP1_lo_ge; exact hP1_lo_ge
  have hc1_B_pos : ∀ b : Fin 4, (b = 2 ∨ b = 3) → 1 ≤ c₁ b := by
    intro b hb
    by_contra h0
    have hb0 : c₁ b = 0 := by omega
    have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
    have hPb0 : P₁ b = 0 := by rcases hb with rfl | rfl; exact hP1_2; exact hP1_3
    have hhi0 : c₁ u_hi1 = 0 := by
      by_contra hne
      have hpr := hc1_prio b u_hi1 hb12 (le_of_lt hu_hi1_21) (by omega)
      rw [hPb0, hb0] at hpr
      have : 0 ≤ ((c₁ u_hi1 - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hpr; linarith
    have hlo0 : c₁ u_lo1 = 0 := by
      by_contra hne
      have hpr := hc1_prio b u_lo1 hb12 (le_of_lt hu_lo1_21) (by omega)
      rw [hPb0, hb0] at hpr
      have : 0 ≤ ((c₁ u_lo1 - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hpr; linarith
    let b' : Fin 4 := if b = 2 then 3 else 2
    have hPb'0 : P₁ b' = 0 := by rcases hb with rfl | rfl <;> simp [b', hP1_2, hP1_3]
    have hb'_le1 : c₁ b' ≤ 1 := by
      by_contra hgt1
      have hwt := hc1_water b b' (by omega)
      rw [hPb0, hPb'0, hb0] at hwt
      have : (1 : ℤ) * D ≤ ((c₁ b' - 1 : ℕ) : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hwt; linarith
    have hsum_b : c₁ 2 + c₁ 3 = c₁ b + c₁ b' := by rcases hb with rfl | rfl <;> simp [b', add_comm]
    omega
  have hc1_2_pos : 1 ≤ c₁ 2 := hc1_B_pos 2 (Or.inl rfl)
  have hc1_3_pos : 1 ≤ c₁ 3 := hc1_B_pos 3 (Or.inr rfl)
  have hc1_23_gap : c₁ 2 ≤ c₁ 3 + 1 ∧ c₁ 3 ≤ c₁ 2 + 1 := by
    constructor
    · have hw := hc1_water 3 2 hc1_2_pos; rw [hP1_2, hP1_3, zero_add, zero_add] at hw
      have hle := le_of_mul_le_mul_right hw hD_pos; omega
    · have hw := hc1_water 2 3 hc1_3_pos; rw [hP1_2, hP1_3, zero_add, zero_add] at hw
      have hle := le_of_mul_le_mul_right hw hD_pos; omega
  let c1_bmin : ℕ := min (c₁ 2) (c₁ 3)
  let c1_bmax : ℕ := max (c₁ 2) (c₁ 3)
  have hc1_b_sum : c1_bmin + c1_bmax = c₁ 2 + c₁ 3 := min_add_max (c₁ 2) (c₁ 3)
  have hc1_bmin_eq : c1_bmin = c₁ 2 ∨ c1_bmin = c₁ 3 := by
    rcases min_choice (c₁ 2) (c₁ 3) with h | h <;> [exact Or.inl h; exact Or.inr h]
  have hc1_bmax_eq : c1_bmax = c₁ 2 ∨ c1_bmax = c₁ 3 := by
    rcases max_choice (c₁ 2) (c₁ 3) with h | h <;> [exact Or.inl h; exact Or.inr h]
  have hC1_wt_lo : (c1_bmax : ℤ) * D - D ≤ P₁ u_lo1 + (c₁ u_lo1 : ℤ) * D := by
    have hle_b : ∀ b : Fin 4, (b = 2 ∨ b = 3) → (c₁ b : ℤ) * D - D ≤ P₁ u_lo1 + (c₁ u_lo1 : ℤ) * D := by
      intro b hb
      have hbpos := hc1_B_pos b hb
      have hw := hc1_water u_lo1 b hbpos
      have hPb : P₁ b = 0 := by rcases hb with rfl | rfl; exact hP1_2; exact hP1_3
      rw [hPb, zero_add] at hw
      have : ((c₁ b - 1 : ℕ) : ℤ) * D = (c₁ b : ℤ) * D - D := by
        have : ((c₁ b - 1 : ℕ) : ℤ) = (c₁ b : ℤ) - 1 := by omega
        rw [this]; ring
      linarith
    rcases hc1_bmax_eq with h | h <;> rw [h]
    · exact hle_b 2 (Or.inl rfl)
    · exact hle_b 3 (Or.inr rfl)
  have hC1_hi_cases : (c₁ u_hi1 : ℤ) * D = 0 ∨
      (D ≤ (c₁ u_hi1 : ℤ) * D ∧ P₁ u_hi1 + (c₁ u_hi1 : ℤ) * D - D < (c1_bmin : ℤ) * D ∧
       (c₁ u_hi1 : ℤ) * D + D ≤ (c1_bmin : ℤ) * D ∧
       P₁ u_hi1 + (c₁ u_hi1 : ℤ) * D - D ≤ P₁ u_lo1 + (c₁ u_lo1 : ℤ) * D) := by
    by_cases hhi : 1 ≤ c₁ u_hi1
    · right
      have hc_sub : ((c₁ u_hi1 - 1 : ℕ) : ℤ) * D = (c₁ u_hi1 : ℤ) * D - D := by
        have : ((c₁ u_hi1 - 1 : ℕ) : ℤ) = (c₁ u_hi1 : ℤ) - 1 := by omega
        rw [this]; ring
      have hpr_b : ∀ b : Fin 4, (b = 2 ∨ b = 3) → P₁ u_hi1 + (c₁ u_hi1 : ℤ) * D - D < (c₁ b : ℤ) * D := by
        intro b hb
        have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
        have hPb : P₁ b = 0 := by rcases hb with rfl | rfl; exact hP1_2; exact hP1_3
        have hpr := hc1_prio b u_hi1 hb12 (le_of_lt hu_hi1_21) hhi
        rw [hPb, zero_add, hc_sub] at hpr; linarith
      have hlt_bmin : P₁ u_hi1 + (c₁ u_hi1 : ℤ) * D - D < (c1_bmin : ℤ) * D := by
        rcases hc1_bmin_eq with h | h <;> rw [h]
        · exact hpr_b 2 (Or.inl rfl)
        · exact hpr_b 3 (Or.inr rfl)
      have hlt_c : (c₁ u_hi1 : ℤ) < (c1_bmin : ℤ) :=
        lt_of_mul_lt_mul_right (by linarith : (c₁ u_hi1 : ℤ) * D < (c1_bmin : ℤ) * D) (le_of_lt hD_pos)
      have hwt_lo := hc1_water u_lo1 u_hi1 hhi
      rw [hc_sub] at hwt_lo
      refine ⟨?_, hlt_bmin, ?_, by linarith⟩
      · have : (1 : ℤ) * D ≤ (c₁ u_hi1 : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
      · have : ((c₁ u_hi1 : ℤ) + 1) * D ≤ (c1_bmin : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    · left; have : c₁ u_hi1 = 0 := by omega
      rw [this]; simp
  have hC1_lo_cases : (c₁ u_lo1 : ℤ) * D = 0 ∨
      (D ≤ (c₁ u_lo1 : ℤ) * D ∧ P₁ u_lo1 + (c₁ u_lo1 : ℤ) * D - D < (c1_bmin : ℤ) * D ∧
       (c₁ u_lo1 : ℤ) * D + 2 * D ≤ (c1_bmin : ℤ) * D ∧
       P₁ u_lo1 + (c₁ u_lo1 : ℤ) * D - D ≤ P₁ u_hi1 + (c₁ u_hi1 : ℤ) * D) := by
    by_cases hlo : 1 ≤ c₁ u_lo1
    · right
      have hc_sub : ((c₁ u_lo1 - 1 : ℕ) : ℤ) * D = (c₁ u_lo1 : ℤ) * D - D := by
        have : ((c₁ u_lo1 - 1 : ℕ) : ℤ) = (c₁ u_lo1 : ℤ) - 1 := by omega
        rw [this]; ring
      have hpr_b : ∀ b : Fin 4, (b = 2 ∨ b = 3) → P₁ u_lo1 + (c₁ u_lo1 : ℤ) * D - D < (c₁ b : ℤ) * D := by
        intro b hb
        have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
        have hPb : P₁ b = 0 := by rcases hb with rfl | rfl; exact hP1_2; exact hP1_3
        have hpr := hc1_prio b u_lo1 hb12 (le_of_lt hu_lo1_21) hlo
        rw [hPb, zero_add, hc_sub] at hpr; linarith
      have hlt_bmin : P₁ u_lo1 + (c₁ u_lo1 : ℤ) * D - D < (c1_bmin : ℤ) * D := by
        rcases hc1_bmin_eq with h | h <;> rw [h]
        · exact hpr_b 2 (Or.inl rfl)
        · exact hpr_b 3 (Or.inr rfl)
      have hlt_c : (c₁ u_lo1 : ℤ) + 1 < (c1_bmin : ℤ) :=
        lt_of_mul_lt_mul_right (by linarith : ((c₁ u_lo1 : ℤ) + 1) * D < (c1_bmin : ℤ) * D) (le_of_lt hD_pos)
      have hwt_hi := hc1_water u_hi1 u_lo1 hlo
      rw [hc_sub] at hwt_hi
      refine ⟨?_, hlt_bmin, ?_, by linarith⟩
      · have : (1 : ℤ) * D ≤ (c₁ u_lo1 : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
      · have : ((c₁ u_lo1 : ℤ) + 2) * D ≤ (c1_bmin : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    · left; have : c₁ u_lo1 = 0 := by omega
      rw [this]; simp
  have hobs1 : ((c₁ u_hi1 : ℤ) * D = 0 ∧ 2 * β u_lo1 + (c₁ u_lo1 : ℤ) * D < α u_lo1) ∨
      (D ≤ (c₁ u_hi1 : ℤ) * D ∧ α u_lo1 < D ∧
        2 * β u_lo1 + (c₁ u_lo1 : ℤ) * D < β u_lo1 + (c₁ u_hi1 : ℤ) * D ∧
        (c₁ u_lo1 : ℤ) * D + 2 * D ≤ (c₁ u_hi1 : ℤ) * D) ∨
      ((c1_bmin : ℤ) * D < αs + (c₁ u_hi1 : ℤ) * D ∧
        (c1_bmin : ℤ) * D + D ≤ (cu2 : ℤ) * D - (cs0 : ℤ) * D + (c₁ u_hi1 : ℤ) * D) := by
    rcases hobs1_raw with ⟨_, _, h1⟩ | ⟨_, h2⟩ | ⟨hhi0, _, h3⟩ | ⟨hhi1, hlo02, h4⟩ | ⟨b, hb, h5⟩
    · exfalso
      have h1' : w u_hi1 0 + w u_hi1 1 + (c₁ u_hi1 : ℤ) * w u_hi1 2 < w u_hi1 1 := by simpa using h1
      have hnn : 0 ≤ (c₁ u_hi1 : ℤ) * w u_hi1 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u_hi1 2))
      linarith [hpos u_hi1 0]
    · exfalso
      have h2' : 2 * w u_lo1 1 + (c₁ u_lo1 : ℤ) * w u_lo1 2 < w u_lo1 1 := by simpa using h2
      have hnn : 0 ≤ (c₁ u_lo1 : ℤ) * w u_lo1 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u_lo1 2))
      linarith [hpos u_lo1 1]
    · left
      have h3' : 2 * w u_lo1 1 + (c₁ u_lo1 : ℤ) * w u_lo1 2 < w u_lo1 0 := by simpa using h3
      have hm := mul_lt_mul_of_pos_right h3' (hσ_pos u_lo1)
      rw [add_mul, mul_assoc, mul_assoc, hσD u_lo1] at hm
      exact ⟨by rw [hhi0]; simp, hm⟩
    · right; left
      have h4' : 2 * w u_lo1 1 + (c₁ u_lo1 : ℤ) * w u_lo1 2 < w u_lo1 1 + (c₁ u_hi1 : ℤ) * w u_lo1 2 := by
        simpa using h4
      have hm := mul_lt_mul_of_pos_right h4' (hσ_pos u_lo1)
      rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, hσD u_lo1] at hm
      have hα_lt : α u_lo1 < D := by rw [← hσD u_lo1]; exact mul_lt_mul_of_pos_right hlo02 (hσ_pos u_lo1)
      have hlt_c : (c₁ u_lo1 : ℤ) + 1 < (c₁ u_hi1 : ℤ) :=
        lt_of_mul_lt_mul_right (by linarith : ((c₁ u_lo1 : ℤ) + 1) * D < (c₁ u_hi1 : ℤ) * D) (le_of_lt hD_pos)
      refine ⟨?_, hα_lt, hm, ?_⟩
      · have : (1 : ℤ) * D ≤ (c₁ u_hi1 : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
      · have : ((c₁ u_lo1 : ℤ) + 2) * D ≤ (c₁ u_hi1 : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    · have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
      have hbpos : 1 ≤ c₁ b := hc1_B_pos b hb
      have hαb : α b ≤ αs := hαb_le b hb
      have hcb_ge : (c1_bmin : ℤ) * D ≤ (c₁ b : ℤ) * D := by
        have : c1_bmin ≤ c₁ b := by rcases hb with rfl | rfl; exact min_le_left _ _; exact min_le_right _ _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (le_of_lt hD_pos)
      rcases h5 with ⟨_, _, h5a⟩ | h5b | ⟨_, h5c⟩ | ⟨hhi1, h5d⟩
      · exfalso
        have h5a' : (c₁ b : ℤ) * w b 2 < w b 1 := by simpa using h5a
        have : (1 : ℤ) * w b 2 ≤ (c₁ b : ℤ) * w b 2 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b 2))
        linarith
      · exfalso
        have h5b' : (c₁ b : ℤ) * w b 2 < w b 1 + (c₁ u_hi1 : ℤ) * w b 2 := by simpa using h5b
        have hle_b : c₁ u_hi1 + 1 ≤ c₁ b := by
          rcases hC1_hi_cases with hhi0 | ⟨_, _, hgap, _⟩
          · have : c₁ u_hi1 = 0 := by
              have := mul_eq_zero.mp hhi0; rcases this with h | h; omega; linarith
            omega
          · have hle' : (c₁ u_hi1 : ℤ) + 1 ≤ (c₁ b : ℤ) :=
              le_of_mul_le_mul_right (by linarith : ((c₁ u_hi1 : ℤ) + 1) * D ≤ (c₁ b : ℤ) * D) hD_pos
            omega
        have : ((c₁ u_hi1 : ℤ) + 1) * w b 2 ≤ (c₁ b : ℤ) * w b 2 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos b 2))
        linarith
      · right; right
        have h5c' : (c₁ b : ℤ) * w b 2 < w b 0 + (c₁ u_hi1 : ℤ) * w b 2 := by simpa using h5c
        have hm := mul_lt_mul_of_pos_right h5c' (hσ_pos b)
        rw [add_mul, mul_assoc, mul_assoc, hσD b] at hm
        have hlt1 : (c1_bmin : ℤ) * D < αs + (c₁ u_hi1 : ℤ) * D := by linarith
        have hlt_c : (c1_bmin : ℤ) < (cu2 : ℤ) - (cs0 : ℤ) + (c₁ u_hi1 : ℤ) :=
          lt_of_mul_lt_mul_right (by linarith : (c1_bmin : ℤ) * D < ((cu2 : ℤ) - (cs0 : ℤ) + (c₁ u_hi1 : ℤ)) * D) (le_of_lt hD_pos)
        have hle2 : ((c1_bmin : ℤ) + 1) * D ≤ ((cu2 : ℤ) - (cs0 : ℤ) + (c₁ u_hi1 : ℤ)) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        exact ⟨hlt1, by linarith⟩
      · right; right
        have hc_sub : ((c₁ u_hi1 - 1 : ℕ) : ℤ) * w b 2 = (c₁ u_hi1 : ℤ) * w b 2 - w b 2 := by
          have : ((c₁ u_hi1 - 1 : ℕ) : ℤ) = (c₁ u_hi1 : ℤ) - 1 := by omega
          rw [this]; ring
        have h5d' : (c₁ b : ℤ) * w b 2 < w b 0 + (c₁ u_hi1 : ℤ) * w b 2 := by
          simp only [Nat.cast_one, one_mul] at h5d; linarith
        have hm := mul_lt_mul_of_pos_right h5d' (hσ_pos b)
        rw [add_mul, mul_assoc, mul_assoc, hσD b] at hm
        have hlt1 : (c1_bmin : ℤ) * D < αs + (c₁ u_hi1 : ℤ) * D := by linarith
        have hlt_c : (c1_bmin : ℤ) < (cu2 : ℤ) - (cs0 : ℤ) + (c₁ u_hi1 : ℤ) :=
          lt_of_mul_lt_mul_right (by linarith : (c1_bmin : ℤ) * D < ((cu2 : ℤ) - (cs0 : ℤ) + (c₁ u_hi1 : ℤ)) * D) (le_of_lt hD_pos)
        have hle2 : ((c1_bmin : ℤ) + 1) * D ≤ ((cu2 : ℤ) - (cs0 : ℤ) + (c₁ u_hi1 : ℤ)) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        exact ⟨hlt1, by linarith⟩
  have hC1_sumD : (c₁ u_hi1 : ℤ) * D + (c₁ u_lo1 : ℤ) * D + (c1_bmin : ℤ) * D + (c1_bmax : ℤ) * D = (M₂ : ℤ) * D := by
    have : (c₁ u_hi1 : ℤ) + (c₁ u_lo1 : ℤ) + (c1_bmin : ℤ) + (c1_bmax : ℤ) = (M₂ : ℤ) := by omega
    calc _ = ((c₁ u_hi1 : ℤ) + (c₁ u_lo1 : ℤ) + (c1_bmin : ℤ) + (c1_bmax : ℤ)) * D := by ring
      _ = (M₂ : ℤ) * D := by rw [this]
  have hC1_ble : (c1_bmin : ℤ) * D ≤ (c1_bmax : ℤ) * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_max) (le_of_lt hD_pos)
  have hC1_bgap : (c1_bmax : ℤ) * D ≤ (c1_bmin : ℤ) * D + D := by
    have h1 : c1_bmax ≤ c1_bmin + 1 := by omega
    have : (c1_bmax : ℤ) * D ≤ ((c1_bmin : ℤ) + 1) * D :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
    linarith
  exact ⟨u_hi1, u_lo1, P₁ u_hi1, P₁ u_lo1, (c₁ u_hi1 : ℤ) * D, (c₁ u_lo1 : ℤ) * D,
    (c1_bmin : ℤ) * D, (c1_bmax : ℤ) * D, hu1_pair, hΔ1, hPhi1_gt, hP1_hi_eq', hP1_lo_eq',
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos), hC1_ble, hC1_bgap, hC1_sumD,
    hC1_wt_lo, hC1_hi_cases, hC1_lo_cases, hobs1⟩

/-- Extract normalized `ℤ`-linear bounds from `twoCoal_A_walrasian_spillover` at `(M₁, d) = (3, 0)`. -/
private lemma m1_eq_three_d0_extract
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    {M₂ : ℕ} (hM2_ge4 : 4 ≤ M₂)
    (hno : ¬∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then 3 else M₂) x ∧
      IsTypeCountEFX0 w x)
    {αs : ℤ} {cs0 cu2 : ℕ}
    (hαb_le : ∀ b : Fin 4, (b = 2 ∨ b = 3) →
      w b 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b, w l 2) ≤ αs)
    (hαs_ub : αs + (cs0 : ℤ) * (∏ l : Fin 4, w l 2) < (cu2 : ℤ) * (∏ l : Fin 4, w l 2)) :
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    let D : ℤ := ∏ l : Fin 4, w l 2
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    ∃ (u_hi0 u_lo0 : Fin 4) (Phi0 Plo0 C0_hi C0_lo C0_bmin C0_bmax : ℤ),
      ((u_hi0 = 0 ∧ u_lo0 = 1) ∨ (u_hi0 = 1 ∧ u_lo0 = 0)) ∧
      α u_lo0 - 3 * β u_lo0 ≤ α u_hi0 - 3 * β u_hi0 ∧
      0 < Phi0 ∧
      Phi0 = min (α u_hi0) (3 * β u_lo0 + α u_hi0 - 3 * β u_hi0) ∧
      Plo0 = min (3 * β u_lo0) (α u_hi0 + 3 * β u_lo0 - α u_lo0) ∧
      0 ≤ C0_hi ∧ 0 ≤ C0_lo ∧ D ≤ C0_bmin ∧ C0_bmin ≤ C0_bmax ∧ C0_bmax ≤ C0_bmin + D ∧
      C0_hi + C0_lo + C0_bmin + C0_bmax = (M₂ : ℤ) * D ∧
      C0_bmax - D ≤ Phi0 + C0_hi ∧ C0_bmax - D ≤ Plo0 + C0_lo ∧
      (C0_hi = 0 ∨ (D ≤ C0_hi ∧ Phi0 + C0_hi - D < C0_bmin ∧
        C0_hi ≤ C0_bmin ∧ Phi0 + C0_hi - D ≤ Plo0 + C0_lo)) ∧
      (C0_lo = 0 ∨ (D ≤ C0_lo ∧ Plo0 + C0_lo - D < C0_bmin ∧
        C0_lo + 3 * D ≤ C0_bmin ∧ Plo0 + C0_lo - D ≤ Phi0 + C0_hi)) ∧
      ((C0_lo = 0 ∧ α u_hi0 + C0_hi < 2 * β u_hi0) ∨
       (D ≤ C0_hi ∧ α u_lo0 < D ∧ 3 * β u_lo0 + C0_lo < C0_hi ∧ C0_lo + 4 * D ≤ C0_hi) ∨
       (C0_lo = 0 ∧ C0_bmin ≤ D) ∨
       (D ≤ C0_hi ∧ C0_bmin < αs + C0_hi - D ∧
         C0_bmin + 2 * D ≤ (cu2 : ℤ) * D - (cs0 : ℤ) * D + C0_hi)) := by
  intro σ D α β
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ i)
  have hβ0_gt : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0A (hσ_pos 0)
  have hβ1_gt : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1A (hσ_pos 1)
  rcases twoCoal_A_walrasian_spillover hpos h0A h1A h2B h3B (M₁ := 3) (d := 0) (by omega) M₂ with
    hx | ⟨u_hi0, u_lo0, P₀, c₀, hu0_pair, hΔ0_raw, hP0_hi_eq, hP0_lo_eq, hP0_2, hP0_3,
          hPhi0_gt, hP0_lo_ge, hc0_sum, hc0_water, hc0_prio, _, hobs0_raw⟩
  · exact False.elim (hno hx)
  have hu_hi0_21 : w u_hi0 2 < w u_hi0 1 := by rcases hu0_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hu_lo0_21 : w u_lo0 2 < w u_lo0 1 := by rcases hu0_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hβ_lo0_gt : D < β u_lo0 := by rcases hu0_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hΔ0 : α u_lo0 - 3 * β u_lo0 ≤ α u_hi0 - 3 * β u_hi0 := by
    change α u_lo0 - ((3 : ℕ) - 2 * (0 : ℕ) : ℤ) * β u_lo0 ≤
      α u_hi0 - ((3 : ℕ) - 2 * (0 : ℕ) : ℤ) * β u_hi0 at hΔ0_raw
    norm_num at hΔ0_raw; linarith
  have hP0_hi_eq' : P₀ u_hi0 = min (α u_hi0) (3 * β u_lo0 + α u_hi0 - 3 * β u_hi0) := by
    have h := hP0_hi_eq
    change P₀ u_hi0 = min (α u_hi0 + ((0 : ℕ) : ℤ) * β u_hi0)
      (((3 - 0 : ℕ) : ℤ) * β u_lo0 + α u_hi0 - ((3 : ℕ) - 2 * (0 : ℕ) : ℤ) * β u_hi0) at h
    have h1 : α u_hi0 + ((0 : ℕ) : ℤ) * β u_hi0 = α u_hi0 := by norm_num
    have h2 : ((3 - 0 : ℕ) : ℤ) * β u_lo0 + α u_hi0 - ((3 : ℕ) - 2 * (0 : ℕ) : ℤ) * β u_hi0 =
        3 * β u_lo0 + α u_hi0 - 3 * β u_hi0 := by norm_num
    rw [h1, h2] at h; exact h
  have hP0_lo_eq' : P₀ u_lo0 = min (3 * β u_lo0) (α u_hi0 + 3 * β u_lo0 - α u_lo0) := by
    have h := hP0_lo_eq
    change P₀ u_lo0 = min (((3 - 0 : ℕ) : ℤ) * β u_lo0)
      (α u_hi0 + ((0 : ℕ) : ℤ) * β u_hi0 + ((3 - 0 : ℕ) : ℤ) * β u_lo0 -
        (α u_lo0 + ((0 : ℕ) : ℤ) * β u_lo0)) at h
    have h2 : α u_hi0 + ((0 : ℕ) : ℤ) * β u_hi0 + ((3 - 0 : ℕ) : ℤ) * β u_lo0 -
        (α u_lo0 + ((0 : ℕ) : ℤ) * β u_lo0) = α u_hi0 + 3 * β u_lo0 - α u_lo0 := by
      norm_num
    have h1 : ((3 - 0 : ℕ) : ℤ) * β u_lo0 = 3 * β u_lo0 := by norm_num
    rw [h2, h1] at h; exact h
  have hPlo0_ge : 3 * D ≤ P₀ u_lo0 := by
    change ((3 - 0 : ℕ) : ℤ) * D ≤ P₀ u_lo0 at hP0_lo_ge
    norm_num at hP0_lo_ge; exact hP0_lo_ge
  have hc0_B_pos : ∀ b : Fin 4, (b = 2 ∨ b = 3) → 1 ≤ c₀ b := by
    intro b hb
    by_contra h0
    have hb0 : c₀ b = 0 := by omega
    have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
    have hPb0 : P₀ b = 0 := by rcases hb with rfl | rfl; exact hP0_2; exact hP0_3
    have hhi0 : c₀ u_hi0 = 0 := by
      by_contra hne
      have hpr := hc0_prio b u_hi0 hb12 (le_of_lt hu_hi0_21) (by omega)
      rw [hPb0, hb0] at hpr
      have : 0 ≤ ((c₀ u_hi0 - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hpr; linarith
    have hlo0 : c₀ u_lo0 = 0 := by
      by_contra hne
      have hpr := hc0_prio b u_lo0 hb12 (le_of_lt hu_lo0_21) (by omega)
      rw [hPb0, hb0] at hpr
      have : 0 ≤ ((c₀ u_lo0 - 1 : ℕ) : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hpr; linarith
    let b' : Fin 4 := if b = 2 then 3 else 2
    have hPb'0 : P₀ b' = 0 := by rcases hb with rfl | rfl <;> simp [b', hP0_2, hP0_3]
    have hb'_le1 : c₀ b' ≤ 1 := by
      by_contra hgt1
      have hwt := hc0_water b b' (by omega)
      rw [hPb0, hPb'0, hb0] at hwt
      have : (1 : ℤ) * D ≤ ((c₀ b' - 1 : ℕ) : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hwt; linarith
    have hsum_b : c₀ 2 + c₀ 3 = c₀ b + c₀ b' := by rcases hb with rfl | rfl <;> simp [b', add_comm]
    omega
  have hc0_2_pos : 1 ≤ c₀ 2 := hc0_B_pos 2 (Or.inl rfl)
  have hc0_3_pos : 1 ≤ c₀ 3 := hc0_B_pos 3 (Or.inr rfl)
  have hc0_23_gap : c₀ 2 ≤ c₀ 3 + 1 ∧ c₀ 3 ≤ c₀ 2 + 1 := by
    constructor
    · have hw := hc0_water 3 2 hc0_2_pos; rw [hP0_2, hP0_3, zero_add, zero_add] at hw
      have hle := le_of_mul_le_mul_right hw hD_pos; omega
    · have hw := hc0_water 2 3 hc0_3_pos; rw [hP0_2, hP0_3, zero_add, zero_add] at hw
      have hle := le_of_mul_le_mul_right hw hD_pos; omega
  let c0_bmin : ℕ := min (c₀ 2) (c₀ 3)
  let c0_bmax : ℕ := max (c₀ 2) (c₀ 3)
  have hc0_b_sum : c0_bmin + c0_bmax = c₀ 2 + c₀ 3 := min_add_max (c₀ 2) (c₀ 3)
  have hc0_bmin_eq : c0_bmin = c₀ 2 ∨ c0_bmin = c₀ 3 := by
    rcases min_choice (c₀ 2) (c₀ 3) with h | h <;> [exact Or.inl h; exact Or.inr h]
  have hc0_bmax_eq : c0_bmax = c₀ 2 ∨ c0_bmax = c₀ 3 := by
    rcases max_choice (c₀ 2) (c₀ 3) with h | h <;> [exact Or.inl h; exact Or.inr h]
  have hC0_wt_hi : (c0_bmax : ℤ) * D - D ≤ P₀ u_hi0 + (c₀ u_hi0 : ℤ) * D := by
    have hle_b : ∀ b : Fin 4, (b = 2 ∨ b = 3) → (c₀ b : ℤ) * D - D ≤ P₀ u_hi0 + (c₀ u_hi0 : ℤ) * D := by
      intro b hb
      have hbpos := hc0_B_pos b hb
      have hw := hc0_water u_hi0 b hbpos
      have hPb : P₀ b = 0 := by rcases hb with rfl | rfl; exact hP0_2; exact hP0_3
      rw [hPb, zero_add] at hw
      have : ((c₀ b - 1 : ℕ) : ℤ) * D = (c₀ b : ℤ) * D - D := by
        have : ((c₀ b - 1 : ℕ) : ℤ) = (c₀ b : ℤ) - 1 := by omega
        rw [this]; ring
      linarith
    rcases hc0_bmax_eq with h | h <;> rw [h]
    · exact hle_b 2 (Or.inl rfl)
    · exact hle_b 3 (Or.inr rfl)
  have hC0_wt_lo : (c0_bmax : ℤ) * D - D ≤ P₀ u_lo0 + (c₀ u_lo0 : ℤ) * D := by
    have hle_b : ∀ b : Fin 4, (b = 2 ∨ b = 3) → (c₀ b : ℤ) * D - D ≤ P₀ u_lo0 + (c₀ u_lo0 : ℤ) * D := by
      intro b hb
      have hbpos := hc0_B_pos b hb
      have hw := hc0_water u_lo0 b hbpos
      have hPb : P₀ b = 0 := by rcases hb with rfl | rfl; exact hP0_2; exact hP0_3
      rw [hPb, zero_add] at hw
      have : ((c₀ b - 1 : ℕ) : ℤ) * D = (c₀ b : ℤ) * D - D := by
        have : ((c₀ b - 1 : ℕ) : ℤ) = (c₀ b : ℤ) - 1 := by omega
        rw [this]; ring
      linarith
    rcases hc0_bmax_eq with h | h <;> rw [h]
    · exact hle_b 2 (Or.inl rfl)
    · exact hle_b 3 (Or.inr rfl)
  have hC0_hi_cases : (c₀ u_hi0 : ℤ) * D = 0 ∨
      (D ≤ (c₀ u_hi0 : ℤ) * D ∧ P₀ u_hi0 + (c₀ u_hi0 : ℤ) * D - D < (c0_bmin : ℤ) * D ∧
       (c₀ u_hi0 : ℤ) * D ≤ (c0_bmin : ℤ) * D ∧
       P₀ u_hi0 + (c₀ u_hi0 : ℤ) * D - D ≤ P₀ u_lo0 + (c₀ u_lo0 : ℤ) * D) := by
    by_cases hhi : 1 ≤ c₀ u_hi0
    · right
      have hc_sub : ((c₀ u_hi0 - 1 : ℕ) : ℤ) * D = (c₀ u_hi0 : ℤ) * D - D := by
        have : ((c₀ u_hi0 - 1 : ℕ) : ℤ) = (c₀ u_hi0 : ℤ) - 1 := by omega
        rw [this]; ring
      have hpr_b : ∀ b : Fin 4, (b = 2 ∨ b = 3) → P₀ u_hi0 + (c₀ u_hi0 : ℤ) * D - D < (c₀ b : ℤ) * D := by
        intro b hb
        have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
        have hPb : P₀ b = 0 := by rcases hb with rfl | rfl; exact hP0_2; exact hP0_3
        have hpr := hc0_prio b u_hi0 hb12 (le_of_lt hu_hi0_21) hhi
        rw [hPb, zero_add, hc_sub] at hpr; linarith
      have hlt_bmin : P₀ u_hi0 + (c₀ u_hi0 : ℤ) * D - D < (c0_bmin : ℤ) * D := by
        rcases hc0_bmin_eq with h | h <;> rw [h]
        · exact hpr_b 2 (Or.inl rfl)
        · exact hpr_b 3 (Or.inr rfl)
      have hlt_c : (c₀ u_hi0 : ℤ) - 1 < (c0_bmin : ℤ) :=
        lt_of_mul_lt_mul_right (by linarith : ((c₀ u_hi0 : ℤ) - 1) * D < (c0_bmin : ℤ) * D) (le_of_lt hD_pos)
      have hwt_lo := hc0_water u_lo0 u_hi0 hhi
      rw [hc_sub] at hwt_lo
      refine ⟨?_, hlt_bmin, ?_, by linarith⟩
      · have : (1 : ℤ) * D ≤ (c₀ u_hi0 : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
      · exact mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
    · left; have : c₀ u_hi0 = 0 := by omega
      rw [this]; simp
  have hC0_lo_cases : (c₀ u_lo0 : ℤ) * D = 0 ∨
      (D ≤ (c₀ u_lo0 : ℤ) * D ∧ P₀ u_lo0 + (c₀ u_lo0 : ℤ) * D - D < (c0_bmin : ℤ) * D ∧
       (c₀ u_lo0 : ℤ) * D + 3 * D ≤ (c0_bmin : ℤ) * D ∧
       P₀ u_lo0 + (c₀ u_lo0 : ℤ) * D - D ≤ P₀ u_hi0 + (c₀ u_hi0 : ℤ) * D) := by
    by_cases hlo : 1 ≤ c₀ u_lo0
    · right
      have hc_sub : ((c₀ u_lo0 - 1 : ℕ) : ℤ) * D = (c₀ u_lo0 : ℤ) * D - D := by
        have : ((c₀ u_lo0 - 1 : ℕ) : ℤ) = (c₀ u_lo0 : ℤ) - 1 := by omega
        rw [this]; ring
      have hpr_b : ∀ b : Fin 4, (b = 2 ∨ b = 3) → P₀ u_lo0 + (c₀ u_lo0 : ℤ) * D - D < (c₀ b : ℤ) * D := by
        intro b hb
        have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
        have hPb : P₀ b = 0 := by rcases hb with rfl | rfl; exact hP0_2; exact hP0_3
        have hpr := hc0_prio b u_lo0 hb12 (le_of_lt hu_lo0_21) hlo
        rw [hPb, zero_add, hc_sub] at hpr; linarith
      have hlt_bmin : P₀ u_lo0 + (c₀ u_lo0 : ℤ) * D - D < (c0_bmin : ℤ) * D := by
        rcases hc0_bmin_eq with h | h <;> rw [h]
        · exact hpr_b 2 (Or.inl rfl)
        · exact hpr_b 3 (Or.inr rfl)
      have hlt_c : (c₀ u_lo0 : ℤ) + 2 < (c0_bmin : ℤ) :=
        lt_of_mul_lt_mul_right (by linarith : ((c₀ u_lo0 : ℤ) + 2) * D < (c0_bmin : ℤ) * D) (le_of_lt hD_pos)
      have hwt_hi := hc0_water u_hi0 u_lo0 hlo
      rw [hc_sub] at hwt_hi
      refine ⟨?_, hlt_bmin, ?_, by linarith⟩
      · have : (1 : ℤ) * D ≤ (c₀ u_lo0 : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
      · have : ((c₀ u_lo0 : ℤ) + 3) * D ≤ (c0_bmin : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    · left; have : c₀ u_lo0 = 0 := by omega
      rw [this]; simp
  have hobs0 : ((c₀ u_lo0 : ℤ) * D = 0 ∧ α u_hi0 + (c₀ u_hi0 : ℤ) * D < 2 * β u_hi0) ∨
      (D ≤ (c₀ u_hi0 : ℤ) * D ∧ α u_lo0 < D ∧
        3 * β u_lo0 + (c₀ u_lo0 : ℤ) * D < (c₀ u_hi0 : ℤ) * D ∧
        (c₀ u_lo0 : ℤ) * D + 4 * D ≤ (c₀ u_hi0 : ℤ) * D) ∨
      ((c₀ u_lo0 : ℤ) * D = 0 ∧ (c0_bmin : ℤ) * D ≤ D) ∨
      (D ≤ (c₀ u_hi0 : ℤ) * D ∧ (c0_bmin : ℤ) * D < αs + (c₀ u_hi0 : ℤ) * D - D ∧
        (c0_bmin : ℤ) * D + 2 * D ≤ (cu2 : ℤ) * D - (cs0 : ℤ) * D + (c₀ u_hi0 : ℤ) * D) := by
    rcases hobs0_raw with ⟨hlo0, _, h1⟩ | ⟨_, h2⟩ | ⟨_, h01, _⟩ | ⟨hhi1, hlo02, h4⟩ | ⟨b, hb, h5⟩
    · left
      have h1' : w u_hi0 0 + (c₀ u_hi0 : ℤ) * w u_hi0 2 < 2 * w u_hi0 1 := by simpa using h1
      have hm := mul_lt_mul_of_pos_right h1' (hσ_pos u_hi0)
      rw [add_mul, mul_assoc, mul_assoc, hσD u_hi0] at hm
      exact ⟨by rw [hlo0]; simp, hm⟩
    · exfalso
      have h2' : 3 * w u_lo0 1 + (c₀ u_lo0 : ℤ) * w u_lo0 2 < 0 := by simpa using h2
      have hnn : 0 ≤ (c₀ u_lo0 : ℤ) * w u_lo0 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u_lo0 2))
      linarith [hpos u_lo0 1]
    · omega
    · right; left
      have h4' : 3 * w u_lo0 1 + (c₀ u_lo0 : ℤ) * w u_lo0 2 < (c₀ u_hi0 : ℤ) * w u_lo0 2 := by
        simpa using h4
      have hm := mul_lt_mul_of_pos_right h4' (hσ_pos u_lo0)
      rw [add_mul, mul_assoc, mul_assoc, mul_assoc, hσD u_lo0] at hm
      have hα_lt : α u_lo0 < D := by rw [← hσD u_lo0]; exact mul_lt_mul_of_pos_right hlo02 (hσ_pos u_lo0)
      have hlt_c : (c₀ u_lo0 : ℤ) + 3 < (c₀ u_hi0 : ℤ) :=
        lt_of_mul_lt_mul_right (by linarith : ((c₀ u_lo0 : ℤ) + 3) * D < (c₀ u_hi0 : ℤ) * D) (le_of_lt hD_pos)
      refine ⟨?_, hα_lt, hm, ?_⟩
      · have : (1 : ℤ) * D ≤ (c₀ u_hi0 : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
      · have : ((c₀ u_lo0 : ℤ) + 4) * D ≤ (c₀ u_hi0 : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        linarith
    · have hb12 : w b 1 < w b 2 := by rcases hb with rfl | rfl <;> assumption
      have hαb : α b ≤ αs := hαb_le b hb
      have hcb_ge_nat : c0_bmin ≤ c₀ b := by
        rcases hb with rfl | rfl; exact min_le_left _ _; exact min_le_right _ _
      have hcb_ge : (c0_bmin : ℤ) * D ≤ (c₀ b : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcb_ge_nat) (le_of_lt hD_pos)
      rcases h5 with ⟨hlo0, _, h5a⟩ | h5b | ⟨h01, _⟩ | ⟨hhi1, h5d⟩
      · right; right; left
        have h5a' : (c₀ b : ℤ) * w b 2 < 2 * w b 1 := by simpa using h5a
        have hlt2 : (c₀ b : ℤ) * w b 2 < 2 * w b 2 := by linarith
        have hlt2' : (c₀ b : ℤ) < 2 := lt_of_mul_lt_mul_right hlt2 (le_of_lt (hpos b 2))
        have hle1 : (c0_bmin : ℤ) * D ≤ (1 : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
        exact ⟨by rw [hlo0]; simp, by linarith⟩
      · exfalso
        have h5b' : (c₀ b : ℤ) * w b 2 < (c₀ u_hi0 : ℤ) * w b 2 := by simpa using h5b
        have hlt_c : (c₀ b : ℤ) < (c₀ u_hi0 : ℤ) := lt_of_mul_lt_mul_right h5b' (le_of_lt (hpos b 2))
        rcases hC0_hi_cases with hhi0 | ⟨_, _, hle_bmin, _⟩
        · have : c₀ u_hi0 = 0 := by
            have := mul_eq_zero.mp hhi0; rcases this with h | h; omega; linarith
          omega
        · have : (c₀ u_hi0 : ℤ) ≤ (c₀ b : ℤ) :=
            le_of_mul_le_mul_right (by linarith : (c₀ u_hi0 : ℤ) * D ≤ (c₀ b : ℤ) * D) hD_pos
          omega
      · omega
      · right; right; right
        have hc_sub : ((c₀ u_hi0 - 1 : ℕ) : ℤ) * w b 2 = (c₀ u_hi0 : ℤ) * w b 2 - w b 2 := by
          have : ((c₀ u_hi0 - 1 : ℕ) : ℤ) = (c₀ u_hi0 : ℤ) - 1 := by omega
          rw [this]; ring
        have h5d' : (c₀ b : ℤ) * w b 2 < w b 0 + ((c₀ u_hi0 : ℤ) * w b 2 - w b 2) := by
          simp only [Nat.cast_zero, zero_mul, add_zero] at h5d; linarith
        have hm := mul_lt_mul_of_pos_right h5d' (hσ_pos b)
        rw [add_mul, sub_mul, mul_assoc, mul_assoc, hσD b] at hm
        have hlt1 : (c0_bmin : ℤ) * D < αs + (c₀ u_hi0 : ℤ) * D - D := by linarith
        have hlt_c : (c0_bmin : ℤ) + 1 < (cu2 : ℤ) - (cs0 : ℤ) + (c₀ u_hi0 : ℤ) :=
          lt_of_mul_lt_mul_right (by linarith : ((c0_bmin : ℤ) + 1) * D < ((cu2 : ℤ) - (cs0 : ℤ) + (c₀ u_hi0 : ℤ)) * D) (le_of_lt hD_pos)
        refine ⟨?_, hlt1, ?_⟩
        · have : (1 : ℤ) * D ≤ (c₀ u_hi0 : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
          linarith
        · have : ((c0_bmin : ℤ) + 2) * D ≤ ((cu2 : ℤ) - (cs0 : ℤ) + (c₀ u_hi0 : ℤ)) * D :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
          linarith
  have hC0_sumD : (c₀ u_hi0 : ℤ) * D + (c₀ u_lo0 : ℤ) * D + (c0_bmin : ℤ) * D + (c0_bmax : ℤ) * D = (M₂ : ℤ) * D := by
    have : (c₀ u_hi0 : ℤ) + (c₀ u_lo0 : ℤ) + (c0_bmin : ℤ) + (c0_bmax : ℤ) = (M₂ : ℤ) := by omega
    calc _ = ((c₀ u_hi0 : ℤ) + (c₀ u_lo0 : ℤ) + (c0_bmin : ℤ) + (c0_bmax : ℤ)) * D := by ring
      _ = (M₂ : ℤ) * D := by rw [this]
  have hC0_bmin_pos : D ≤ (c0_bmin : ℤ) * D := by
    have h1 : 1 ≤ c0_bmin := by omega
    have : (1 : ℤ) * D ≤ (c0_bmin : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
    linarith
  have hC0_ble : (c0_bmin : ℤ) * D ≤ (c0_bmax : ℤ) * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_max) (le_of_lt hD_pos)
  have hC0_bgap : (c0_bmax : ℤ) * D ≤ (c0_bmin : ℤ) * D + D := by
    have h1 : c0_bmax ≤ c0_bmin + 1 := by omega
    have : (c0_bmax : ℤ) * D ≤ ((c0_bmin : ℤ) + 1) * D :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
    linarith
  exact ⟨u_hi0, u_lo0, P₀ u_hi0, P₀ u_lo0, (c₀ u_hi0 : ℤ) * D, (c₀ u_lo0 : ℤ) * D,
    (c0_bmin : ℤ) * D, (c0_bmax : ℤ) * D, hu0_pair, hΔ0, hPhi0_gt, hP0_hi_eq', hP0_lo_eq',
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos),
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos),
    hC0_bmin_pos, hC0_ble, hC0_bgap, hC0_sumD,
    hC0_wt_hi, hC0_wt_lo, hC0_hi_cases, hC0_lo_cases, hobs0⟩

/-- **Complete `M₁ = 3, ∀ M₂ ≥ 3` Existence Theorem (`m 0 = 1`, `|A| = 2`, `β`-sorted)**:
Every positive `β`-sorted `|A| = 2` four-agent three-type instance with `1 < |N₀|`, `M₁ = 3`,
and `3 ≤ M₂` admits a complete `IsTypeCountEFX0` allocation. -/
theorem exists_one_zero_cardA2_of_M1_eq_three
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (h0A : w 0 2 < w 0 1) (h1A : w 1 2 < w 1 1)
    (h2B : w 2 1 < w 2 2) (h3B : w 3 1 < w 3 2)
    (hβ10 : w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2))
    (hβ32 : w 3 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 2) ≤
      w 2 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 2))
    (hN₀ : 1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    {M₂ : ℕ} (hM₂ : 3 ≤ M₂) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then 3 else M₂) x ∧
      IsTypeCountEFX0 w x := by
  by_contra hno
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let D : ℤ := ∏ l : Fin 4, w l 2
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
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
  -- Step 1: `(2, 1, 0)` pair dichotomy
  rcases b2_two_slot_sharp_dichotomy (M₁ := 3) (d₁ := 2) (d₂ := 1)
      hpos h0A h1A h2B h3B hβ10 hβ32 hN₀ (by omega) (by omega) (by omega) M₂ with
    hx |
    ⟨s₀, u₁, u₂, u₃, P, c, hs0_B, hu3_eq, hu12_A, hwelf_B, hc_sum, hw_u3, hβu21_raw,
      hPs0_eq, hPu3_0, hs0_u2_P, hu3_u2_P, hPu2_lb_raw, _, hPu2_s0, hPu2_u1,
      hPu1_le1, hPu1_le2, hPu1_le3, hc_water, hc_prio, _, _, hcu2_le, hobs5⟩ |
    ⟨s₀, ap, b₁, b₂, P, c, hs0_A, hap, hb_pair, hβ_b21, hc_sum, hPb2, hPb1,
      _, hPs0_lb, _, hPs0_ge, hPs0_ub_b1, _, _, hw_s0_ap, _, hc_water, hc_prio, hobsA⟩
  · exact hno hx
  · -- `s₀ ∈ B`
    have hs0_12 : w s₀ 1 < w s₀ 2 := by rcases hs0_B with rfl | rfl <;> assumption
    have hu3_B : u₃ = 2 ∨ u₃ = 3 := by rw [hu3_eq]; rcases hs0_B with rfl | rfl <;> simp
    have hu3_12 : w u₃ 1 < w u₃ 2 := by rcases hu3_B with rfl | rfl <;> assumption
    have hu1_21 : w u₁ 2 < w u₁ 1 := by rcases hu12_A with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hu2_21 : w u₂ 2 < w u₂ 1 := by rcases hu12_A with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hβu1_gt : D < β u₁ := by rcases hu12_A with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hβu2_gt : D < β u₂ := by rcases hu12_A with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hβu21 : β u₂ ≤ β u₁ := by
      change ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) |> fun k => k * β u₂ ≤ k * β u₁ at hβu21_raw
      norm_num at hβu21_raw; exact hβu21_raw
    have hβs0_Pu2 : β s₀ ≤ P u₂ := by simpa [β] using hs0_u2_P
    have hβu3_Pu2 : β u₃ ≤ P u₂ := by simpa [β] using hu3_u2_P
    have hβ2_Pu2 : β 2 ≤ P u₂ := by
      rcases hs0_B with rfl | rfl
      · exact hβs0_Pu2
      · rw [hu3_eq] at hβu3_Pu2; simpa using hβu3_Pu2
    have hPu2_pos : 0 < P u₂ := lt_of_lt_of_le (hβ_pos s₀) hβs0_Pu2
    have hPu1_lb : P u₂ + β u₂ ≤ P u₁ := by
      have : ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 1 := by norm_num
      change P u₂ + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β u₂ ≤ P u₁ at hPu2_u1
      rw [this, one_mul] at hPu2_u1; exact hPu2_u1
    have hPu1_ub3 : P u₁ ≤ P u₂ + β u₁ := by
      have : ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 1 := by norm_num
      change P u₁ ≤ P u₂ + (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) * β u₁ at hPu1_le3
      rw [this, one_mul] at hPu1_le3; exact hPu1_le3
    have hPu1_gt_D : D < P u₁ := by linarith
    have hcu1_pos_gaps : 1 ≤ c u₁ → c u₁ + 1 ≤ c u₂ ∧ c u₁ + 1 ≤ c u₃ := by
      intro hcu1
      constructor
      · have hw := hc_water u₂ u₁ hcu1
        change P u₁ + ((c u₁ - 1 : ℕ) : ℤ) * D ≤ P u₂ + (c u₂ : ℤ) * D at hw
        have hc1_cast : ((c u₁ - 1 : ℕ) : ℤ) * D + D = (c u₁ : ℤ) * D := by
          have : ((c u₁ - 1 : ℕ) : ℤ) = (c u₁ : ℤ) - 1 := by omega
          rw [this]; ring
        have hlt : (c u₁ : ℤ) * D < (c u₂ : ℤ) * D := by linarith
        have hlt' : (c u₁ : ℤ) < (c u₂ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
        omega
      · have hpr := hc_prio u₃ u₁ hu3_12 (le_of_lt hu1_21) hcu1
        change P u₁ + ((c u₁ - 1 : ℕ) : ℤ) * D + 1 ≤ P u₃ + (c u₃ : ℤ) * D at hpr
        rw [hPu3_0, zero_add] at hpr
        have hc1_cast : ((c u₁ - 1 : ℕ) : ℤ) * D + D = (c u₁ : ℤ) * D := by
          have : ((c u₁ - 1 : ℕ) : ℤ) = (c u₁ : ℤ) - 1 := by omega
          rw [this]; ring
        have hlt : (c u₁ : ℤ) * D < (c u₃ : ℤ) * D := by linarith
        have hlt' : (c u₁ : ℤ) < (c u₃ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
        omega
    -- Helper: if `α s₀ ≤ D`, then `0, 1 ∈ N₀`, so `β 0 < α 0 ∧ β 1 < α 1`.
    have hN0_disj : (β 0 < α 0 ∧ β 1 < α 1) ∨ D < α s₀ := by
      by_cases hαs : D < α s₀
      · exact Or.inr hαs
      · left
        have hsub : Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0) ⊆ {0, 1} := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have hi2 : D < α i := by rw [← hσD i]; exact mul_lt_mul_of_pos_right hi.2.2 (hσ_pos i)
          have hne_s0 : i ≠ s₀ := by intro heq; rw [heq] at hi2; linarith
          have hne_u3 : i ≠ u₃ := by intro heq; rw [heq] at hi2; linarith [hw_u3]
          rcases hs0_B with rfl | rfl
          · rw [hu3_eq] at hne_u3; fin_cases i <;> simp_all
          · rw [hu3_eq] at hne_u3; fin_cases i <;> simp_all
        have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
        have hge : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card := by omega
        have heq : Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0) = {0, 1} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have h0in : (0 : Fin 4) ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0) := by
          rw [heq]; decide
        have h1in : (1 : Fin 4) ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0) := by
          rw [heq]; decide
        rw [Finset.mem_filter] at h0in h1in
        exact ⟨mul_lt_mul_of_pos_right h0in.2.1 (hσ_pos 0),
               mul_lt_mul_of_pos_right h1in.2.1 (hσ_pos 1)⟩
    -- Rule out Disjuncts 1, 3, 4, 5 of `hobs5` so Disjunct 2 holds:
    have hobs2 : w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < (c u₂ : ℤ) * w s₀ 2 := by
      rcases hobs5 with h1 | h2 | h3 | h4 | ⟨_, h5⟩
      · exfalso
        have h1' : w s₀ 0 + (c s₀ : ℤ) * w s₀ 2 < w s₀ 1 + (c u₁ : ℤ) * w s₀ 2 := by simpa using h1
        have h1D : α s₀ + (c s₀ : ℤ) * D < β s₀ + (c u₁ : ℤ) * D := by
          have hm := mul_lt_mul_of_pos_right h1' (hσ_pos s₀)
          rw [add_mul, add_mul, mul_assoc, mul_assoc, hσD s₀] at hm; exact hm
        by_cases hcu1 : 1 ≤ c u₁
        · have hpr := hc_prio s₀ u₁ hs0_12 (le_of_lt hu1_21) hcu1
          change P u₁ + ((c u₁ - 1 : ℕ) : ℤ) * D + 1 ≤ P s₀ + (c s₀ : ℤ) * D at hpr
          rw [hPs0_eq] at hpr
          have hc1_cast : ((c u₁ - 1 : ℕ) : ℤ) * D + D = (c u₁ : ℤ) * D := by
            have : ((c u₁ - 1 : ℕ) : ℤ) = (c u₁ : ℤ) - 1 := by omega
            rw [this]; ring
          linarith
        · have hcu1_0 : c u₁ = 0 := by omega
          rw [hcu1_0] at h1D; simp only [Nat.cast_zero, zero_mul, add_zero] at h1D
          have hcs0_nn : 0 ≤ (c s₀ : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
          have hβs0_le_β2 : β s₀ ≤ β 2 := by rcases hs0_B with rfl | rfl; exact le_rfl; exact hβ32
          have hαs0_lt_D : α s₀ < D := by linarith
          rcases hN0_disj with ⟨_, hβ1_α1⟩ | hD_αs0
          · have hw1 := hwelf_B 1 (Or.inr rfl)
            change α 1 + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 2 ≤
              α s₀ + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 at hw1
            norm_num at hw1; linarith
          · linarith
      · simpa using h2
      · exfalso
        have h3' : (c u₃ : ℤ) * w u₃ 2 < w u₃ 1 + (c u₁ : ℤ) * w u₃ 2 := by simpa using h3
        by_cases hcu1 : 1 ≤ c u₁
        · have hg := (hcu1_pos_gaps hcu1).2
          have hm : ((c u₁ : ℤ) + 1) * w u₃ 2 ≤ (c u₃ : ℤ) * w u₃ 2 :=
            mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₃ 2))
          linarith
        · have hcu1_0 : c u₁ = 0 := by omega
          rw [hcu1_0] at h3'; simp only [Nat.cast_zero, zero_mul, add_zero] at h3'
          by_cases hcu3 : 1 ≤ c u₃
          · have hm : (1 : ℤ) * w u₃ 2 ≤ (c u₃ : ℤ) * w u₃ 2 :=
              mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos u₃ 2))
            linarith
          · omega
      · exfalso
        have h4' : (c u₃ : ℤ) * w u₃ 2 < (c u₂ : ℤ) * w u₃ 2 := by simpa using h4
        have hm : (c u₂ : ℤ) * w u₃ 2 ≤ (c u₃ : ℤ) * w u₃ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcu2_le) (le_of_lt (hpos u₃ 2))
        linarith
      · exfalso
        have h5' : w u₂ 1 + (c u₂ : ℤ) * w u₂ 2 < w u₂ 1 := by simpa using h5
        have hnn : 0 ≤ (c u₂ : ℤ) * w u₂ 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u₂ 2))
        linarith
    have hαs_ub : α s₀ + (c s₀ : ℤ) * D < (c u₂ : ℤ) * D := by
      have hm := mul_lt_mul_of_pos_right hobs2 (hσ_pos s₀)
      rw [add_mul, mul_assoc, mul_assoc, hσD s₀] at hm; exact hm
    have hcu2_pos : 1 ≤ c u₂ := by
      have : (0 : ℤ) < (c u₂ : ℤ) * D := by
        have : 0 ≤ (c s₀ : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
        linarith [hα_pos s₀]
      have : (0 : ℤ) < (c u₂ : ℤ) := pos_of_mul_pos_left this (le_of_lt hD_pos)
      omega
    have hcu3_pos : 1 ≤ c u₃ := by omega
    have hcu2_eq_cu3 : c u₂ = c u₃ := by
      have hw := hc_water s₀ u₃ hcu3_pos
      change P u₃ + ((c u₃ - 1 : ℕ) : ℤ) * D ≤ P s₀ + (c s₀ : ℤ) * D at hw
      rw [hPu3_0, hPs0_eq, zero_add] at hw
      have hlt : ((c u₃ - 1 : ℕ) : ℤ) * D < (c u₂ : ℤ) * D := by linarith
      have hlt' : ((c u₃ - 1 : ℕ) : ℤ) < (c u₂ : ℤ) := lt_of_mul_lt_mul_right hlt (le_of_lt hD_pos)
      omega
    have hcu1_gap : c u₁ + 1 ≤ c u₂ := by
      by_cases hcu1 : 1 ≤ c u₁
      · exact (hcu1_pos_gaps hcu1).1
      · omega
    have hM2_ge4 : 4 ≤ M₂ := by
      by_contra hlt4
      have hM2_3 : M₂ = 3 := by omega
      have hcs0_lt : (c s₀ : ℤ) * D < (c u₂ : ℤ) * D := by linarith [hα_pos s₀]
      have hcs0_lt' : (c s₀ : ℤ) < (c u₂ : ℤ) := lt_of_mul_lt_mul_right hcs0_lt (le_of_lt hD_pos)
      omega
    have hPu2_lt : P u₂ < D := by
      have hpr := hc_prio u₃ u₂ hu3_12 (le_of_lt hu2_21) hcu2_pos
      change P u₂ + ((c u₂ - 1 : ℕ) : ℤ) * D + 1 ≤ P u₃ + (c u₃ : ℤ) * D at hpr
      rw [hPu3_0, zero_add, hcu2_eq_cu3] at hpr
      have hc2_cast : ((c u₃ - 1 : ℕ) : ℤ) * D + D = (c u₃ : ℤ) * D := by
        have : ((c u₃ - 1 : ℕ) : ℤ) = (c u₃ : ℤ) - 1 := by omega
        rw [this]; ring
      linarith
    have hPu2_lb : α s₀ + β u₂ - α u₂ ≤ P u₂ ∨ α s₀ + 2 * β u₁ - α u₁ - β u₂ ≤ P u₂ := by
      rw [hPs0_eq] at hPu2_lb_raw
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hPu2_lb_raw
      change min (min (β u₂) (β u₁))
        (min (α s₀ + β u₂ - α u₂) (α s₀ + 2 * β u₁ - α u₁ - (2 - 1) * β u₂)) ≤ P u₂ at hPu2_lb_raw
      rcases min_le_iff.mp hPu2_lb_raw with hleft | hright
      · exfalso; rcases min_le_iff.mp hleft with h | h <;> linarith
      · rcases min_le_iff.mp hright with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
    have hαs_lb : (c u₂ : ℤ) * D - D ≤ α s₀ + (c s₀ : ℤ) * D := by
      have hw := hc_water s₀ u₃ hcu3_pos
      change P u₃ + ((c u₃ - 1 : ℕ) : ℤ) * D ≤ P s₀ + (c s₀ : ℤ) * D at hw
      rw [hPu3_0, hPs0_eq, zero_add, ← hcu2_eq_cu3] at hw
      have : ((c u₂ - 1 : ℕ) : ℤ) * D = (c u₂ : ℤ) * D - D := by
        have : ((c u₂ - 1 : ℕ) : ℤ) = (c u₂ : ℤ) - 1 := by omega
        rw [this]; ring
      linarith
    have hCu1_wt : (c u₂ : ℤ) * D - D ≤ P u₁ + (c u₁ : ℤ) * D := by
      have hw := hc_water u₁ u₃ hcu3_pos
      change P u₃ + ((c u₃ - 1 : ℕ) : ℤ) * D ≤ P u₁ + (c u₁ : ℤ) * D at hw
      rw [hPu3_0, zero_add, ← hcu2_eq_cu3] at hw
      have : ((c u₂ - 1 : ℕ) : ℤ) * D = (c u₂ : ℤ) * D - D := by
        have : ((c u₂ - 1 : ℕ) : ℤ) = (c u₂ : ℤ) - 1 := by omega
        rw [this]; ring
      linarith
    -- Step 2 & 3: Extract `d = 1` and `d = 0` two-coalition `A` spillover bounds
    have hαb_le : ∀ b : Fin 4, (b = 2 ∨ b = 3) → α b ≤ α s₀ := by
      intro b hb
      rcases hs0_B with rfl | rfl <;> rcases hb with rfl | rfl
      · exact le_rfl
      · rw [hu3_eq] at hw_u3; exact hw_u3
      · rw [hu3_eq] at hw_u3; exact hw_u3
      · exact le_rfl
    obtain ⟨u_hi1, u_lo1, Phi1, Plo1, C1_hi, C1_lo, C1_bmin, C1_bmax,
      hu1_pair, hΔ1, hPhi1_gt, hP1_hi_eq', hP1_lo_eq', hC1_lo_nn, hC1_ble, hC1_bgap,
      hC1_sumD, hC1_wt_lo, hC1_hi_cases, hC1_lo_cases, hobs1⟩ :=
      m1_eq_three_d1_extract hpos h0A h1A h2B h3B hM2_ge4 hno hαb_le hαs_ub
    obtain ⟨u_hi0, u_lo0, Phi0, Plo0, C0_hi, C0_lo, C0_bmin, C0_bmax,
      hu0_pair, hΔ0, hPhi0_gt, hP0_hi_eq', hP0_lo_eq', hC0_hi_nn, hC0_lo_nn,
      hC0_bmin_pos, hC0_ble, hC0_bgap, hC0_sumD, hC0_wt_hi, hC0_wt_lo,
      hC0_hi_cases, hC0_lo_cases, hobs0⟩ :=
      m1_eq_three_d0_extract hpos h0A h1A h2B h3B hM2_ge4 hno hαb_le hαs_ub
    -- Step 4: Invoke `m1_eq_three_cross_absurd`
    have hwelf0 : α 0 + 2 * β 1 + β 2 ≤ α s₀ + 2 * β 0 + β 1 := by
      have h := hwelf_B 0 (Or.inl rfl)
      change α 0 + ((2 : ℕ) : ℤ) * β 1 + ((1 : ℕ) : ℤ) * β 2 ≤
        α s₀ + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 at h
      norm_num at h; exact h
    have hwelf1 : α 1 + 2 * β 0 + β 2 ≤ α s₀ + 2 * β 0 + β 1 := by
      have h := hwelf_B 1 (Or.inr rfl)
      change α 1 + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 2 ≤
        α s₀ + ((2 : ℕ) : ℤ) * β 0 + ((1 : ℕ) : ℤ) * β 1 at h
      norm_num at h; exact h
    have hM2D : 4 * D ≤ (M₂ : ℤ) * D := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
    have hC_sumD : (c s₀ : ℤ) * D + (c u₁ : ℤ) * D + 2 * ((c u₂ : ℤ) * D) = (M₂ : ℤ) * D := by
      have : (c s₀ : ℤ) + (c u₁ : ℤ) + 2 * (c u₂ : ℤ) = (M₂ : ℤ) := by omega
      calc (c s₀ : ℤ) * D + (c u₁ : ℤ) * D + 2 * ((c u₂ : ℤ) * D)
          = ((c s₀ : ℤ) + (c u₁ : ℤ) + 2 * (c u₂ : ℤ)) * D := by ring
        _ = (M₂ : ℤ) * D := by rw [this]
    have hPu2_ub : P u₂ ≤ α s₀ + β u₂ - α u₂ := by
      rw [hPs0_eq] at hPu2_s0
      change P u₂ ≤ α s₀ + ((1 : ℕ) : ℤ) * β u₂ - α u₂ at hPu2_s0
      norm_num at hPu2_s0; exact hPu2_s0
    have hPu1_ub1 : P u₁ ≤ 2 * β u₁ := by
      change P u₁ ≤ ((2 : ℕ) : ℤ) * β u₁ at hPu1_le1
      norm_num at hPu1_le1; exact hPu1_le1
    have hPu1_ub2 : P u₁ ≤ α s₀ + 2 * β u₁ - α u₁ := by
      rw [hPs0_eq] at hPu1_le2
      change P u₁ ≤ α s₀ + ((2 : ℕ) : ℤ) * β u₁ - α u₁ at hPu1_le2
      norm_num at hPu1_le2; exact hPu1_le2
    have hu1_ab : (α u_hi1 = α 0 ∧ β u_hi1 = β 0 ∧ α u_lo1 = α 1 ∧ β u_lo1 = β 1) ∨
        (α u_hi1 = α 1 ∧ β u_hi1 = β 1 ∧ α u_lo1 = α 0 ∧ β u_lo1 = β 0) := by
      rcases hu1_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    have hu0_ab : (α u_hi0 = α 0 ∧ β u_hi0 = β 0 ∧ α u_lo0 = α 1 ∧ β u_lo0 = β 1) ∨
        (α u_hi0 = α 1 ∧ β u_hi0 = β 1 ∧ α u_lo0 = α 0 ∧ β u_lo0 = β 0) := by
      rcases hu0_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    rcases hu12_A with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact m1_eq_three_cross_absurd hD_pos hM2D (hα_pos 0) (hα_pos 1)
        hβ0_gt hβ1_gt hβ10 (hβ_pos 2) hβ2_lt hwelf0 hwelf1
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
        hC_sumD hαs_lb hαs_ub hβ2_Pu2 hPu2_lt hPu2_ub
        hPu1_lb hPu1_ub1 hPu1_ub2 hPu1_ub3 hCu1_wt hN0_disj hPu2_lb
        hu1_ab hΔ1 hPhi1_gt hP1_hi_eq' hP1_lo_eq'
        hC1_lo_nn hC1_ble hC1_bgap hC1_sumD hC1_wt_lo hC1_hi_cases hC1_lo_cases hobs1
        hu0_ab hΔ0 hPhi0_gt hP0_hi_eq' hP0_lo_eq'
        hC0_hi_nn hC0_lo_nn hC0_bmin_pos hC0_ble hC0_bgap hC0_sumD hC0_wt_hi hC0_wt_lo
        hC0_hi_cases hC0_lo_cases hobs0
    · have hβeq : β 0 = β 1 := le_antisymm hβu21 hβ10
      exact m1_eq_three_cross_absurd hD_pos hM2D (hα_pos 1) (hα_pos 0)
        hβ1_gt hβ0_gt (le_of_eq hβeq) (hβ_pos 2) hβ2_lt
        (by linarith only [hwelf1, hβeq]) (by linarith only [hwelf0, hβeq])
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos))
        hC_sumD hαs_lb hαs_ub hβ2_Pu2 hPu2_lt hPu2_ub
        hPu1_lb hPu1_ub1 hPu1_ub2 hPu1_ub3 hCu1_wt
        (hN0_disj.imp (fun h => ⟨h.2, h.1⟩) id) hPu2_lb
        hu1_ab.symm hΔ1 hPhi1_gt hP1_hi_eq' hP1_lo_eq'
        hC1_lo_nn hC1_ble hC1_bgap hC1_sumD hC1_wt_lo hC1_hi_cases hC1_lo_cases hobs1
        hu0_ab.symm hΔ0 hPhi0_gt hP0_hi_eq' hP0_lo_eq'
        hC0_hi_nn hC0_lo_nn hC0_bmin_pos hC0_ble hC0_bgap hC0_sumD hC0_wt_hi hC0_wt_lo
        hC0_hi_cases hC0_lo_cases hobs0
  · -- `s₀ ∈ A`
    rcases hobsA with hk0 | hcap0 | ⟨hd2_2, _⟩
    · simp only [Nat.cast_one, one_mul] at hk0 hPb1 hPs0_lb
      exact conc_d2_eq_one_s0A_no_obs_k0 hpos h0A h1A h2B h3B hN₀
        hs0_A hap hb_pair hPb2 hPb1 hPs0_lb hPs0_ge hw_s0_ap hc_prio hk0
    · have hb1_12 : w b₁ 1 < w b₁ 2 := by rcases hb_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hb2_12 : w b₂ 1 < w b₂ 2 := by rcases hb_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      exact pair_s0A_no_obs_cap0 hpos (d₁ := 2) (d₂ := 1)
        (by omega) (by omega) (by omega) (by omega) hb1_12 hb2_12 hβ_b21 hc_sum
        hPb2 hPb1 hPs0_ge hPs0_ub_b1 hc_water ⟨hcap0.1, by simpa using hcap0.2⟩
    · omega

end OneZeroWalk

end TruthMines.AdditiveEFX
