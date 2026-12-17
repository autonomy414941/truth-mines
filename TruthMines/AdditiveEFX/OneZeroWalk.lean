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

end OneZeroWalk

end TruthMines.AdditiveEFX
