import TruthMines.MetricTSPFourThirds.SubdividedTriangularPrisms
import Mathlib.Tactic.FieldSimp

/-!
# Strict `< 4/3` Bound and Unique Balanced Extremizer Across `𝓕₃(n)`

Proves that `prism3GapRatio L₀ L₁ L₂ < 4 / 3` for every `(L₀, L₁, L₂) ∈ ℕ_{≥ 1}^3` and that among
all subdivided triangular prisms on `N ≥ 6` vertices (`L₀ + L₁ + L₂ + 3 = N`), the integrality gap
ratio `prism3GapRatio L₀ L₁ L₂` is **uniquely maximized** (up to permutation of the three spoke
lengths) by the balanced triple `((N - 3) / 3, (N - 2) / 3, (N - 1) / 3)`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

/-- Balanced spoke lengths `⌊(N - 3) / 3⌋`, `⌊(N - 2) / 3⌋`, `⌊(N - 1) / 3⌋` on `N ≥ 6` vertices. -/
def balLen₀ (N : ℕ) : ℕ := (N - 3) / 3
def balLen₁ (N : ℕ) : ℕ := (N - 2) / 3
def balLen₂ (N : ℕ) : ℕ := (N - 1) / 3

lemma one_le_balLen₀ {N : ℕ} (hN : 6 ≤ N) : 1 ≤ balLen₀ N := by
  dsimp [balLen₀]; omega

lemma one_le_balLen₁ {N : ℕ} (hN : 6 ≤ N) : 1 ≤ balLen₁ N := by
  dsimp [balLen₁]; omega

lemma one_le_balLen₂ {N : ℕ} (hN : 6 ≤ N) : 1 ≤ balLen₂ N := by
  dsimp [balLen₂]; omega

lemma prism3Vertices_balanced {N : ℕ} (hN : 6 ≤ N) :
    prism3Vertices (balLen₀ N) (balLen₁ N) (balLen₂ N) = N := by
  dsimp [prism3Vertices, balLen₀, balLen₁, balLen₂]
  omega

/-- Every subdivided triangular prism `(L₀, L₁, L₂) ∈ ℕ_{≥ 1}^3` satisfies
`prism3GapRatio L₀ L₁ L₂ < 4 / 3`. -/
theorem prism3GapRatio_lt_four_thirds {L₀ L₁ L₂ : ℕ}
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    prism3GapRatio L₀ L₁ L₂ < (4 : ℝ) / 3 := by
  dsimp only [prism3GapRatio]
  set S : ℝ := (1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)
  have hp₀ : 0 < (1 : ℝ) / (L₀ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₁ : 0 < (1 : ℝ) / (L₁ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hp₂ : 0 < (1 : ℝ) / (L₂ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hS : 0 < S := by dsimp [S]; linarith
  have hden : 0 < 3 + 2 * S := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma gap_func_le_iff {S₁ S₂ : ℝ} (h₁ : 0 < S₁) (h₂ : 0 < S₂) :
    (4 + 2 * S₂) / (3 + 2 * S₂) ≤ (4 + 2 * S₁) / (3 + 2 * S₁) ↔ S₁ ≤ S₂ := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

private lemma gap_func_eq_iff {S₁ S₂ : ℝ} (h₁ : 0 < S₁) (h₂ : 0 < S₂) :
    (4 + 2 * S₂) / (3 + 2 * S₂) = (4 + 2 * S₁) / (3 + 2 * S₁) ↔ S₁ = S₂ := by
  rw [div_eq_div_iff (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Discrete secant-line identity for `x ↦ 1 / x` across `[q, q + 1]`:
`1 / x - (1 / q - (x - q) / (q * (q + 1))) = (x - q) * (x - (q + 1)) / (x * q * (q + 1))`. -/
private lemma inv_sub_secant_eq {x q : ℝ} (hx : x ≠ 0) (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) :
    (1 : ℝ) / x - ((1 : ℝ) / q - (x - q) / (q * (q + 1))) =
      ((x - q) * (x - (q + 1))) / (x * q * (q + 1)) := by
  field_simp
  ring

private lemma nat_secant_num_nonneg (a q : ℕ) :
    (0 : ℝ) ≤ ((a : ℝ) - (q : ℝ)) * ((a : ℝ) - ((q : ℝ) + 1)) := by
  by_cases hle : a ≤ q
  · have h1 : (a : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hle
    nlinarith
  · have hge : q + 1 ≤ a := by omega
    have h1 : (q : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hge
    nlinarith

private lemma nat_secant_num_eq_zero_iff (a q : ℕ) :
    ((a : ℝ) - (q : ℝ)) * ((a : ℝ) - ((q : ℝ) + 1)) = 0 ↔ a = q ∨ a = q + 1 := by
  rw [mul_eq_zero]
  constructor
  · rintro (h1 | h2)
    · left
      have heq : (a : ℝ) = (q : ℝ) := by linarith
      exact Nat.cast_injective heq
    · right
      have heq : (a : ℝ) = ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_injective heq
  · rintro (rfl | rfl)
    · left; ring
    · right; push_cast; ring

private lemma inv_sub_secant_nonneg {a q : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q) :
    (0 : ℝ) ≤
      (1 : ℝ) / (a : ℝ) -
        ((1 : ℝ) / (q : ℝ) - ((a : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [inv_sub_secant_eq (ne_of_gt ha_pos) (ne_of_gt hq_pos) (by linarith)]
  exact div_nonneg (nat_secant_num_nonneg a q) (by positivity)

private lemma inv_sub_secant_eq_zero_iff {a q : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q) :
    (1 : ℝ) / (a : ℝ) -
        ((1 : ℝ) / (q : ℝ) - ((a : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1))) = 0 ↔
      a = q ∨ a = q + 1 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (a : ℝ) * (q : ℝ) * ((q : ℝ) + 1) := by positivity
  rw [inv_sub_secant_eq (ne_of_gt ha_pos) (ne_of_gt hq_pos) (by linarith),
    div_eq_zero_iff, or_iff_left (ne_of_gt hden_pos)]
  exact nat_secant_num_eq_zero_iff a q

private lemma balLen_in_secant {N : ℕ} (hN : 6 ≤ N) :
    (balLen₀ N = balLen₀ N ∨ balLen₀ N = balLen₀ N + 1) ∧
    (balLen₁ N = balLen₀ N ∨ balLen₁ N = balLen₀ N + 1) ∧
    (balLen₂ N = balLen₀ N ∨ balLen₂ N = balLen₀ N + 1) := by
  dsimp [balLen₀, balLen₁, balLen₂]
  refine ⟨Or.inl rfl, ?_, ?_⟩ <;> omega

/-- **Global Balanced Maximizer Across `𝓕₃(N)`**:
For every `N ≥ 6` and every spoke triple `(L₀, L₁, L₂)` with `1 ≤ L₀, L₁, L₂` and
`prism3Vertices L₀ L₁ L₂ = N`, the balanced triple `(balLen₀ N, balLen₁ N, balLen₂ N)` maximizes
`prism3GapRatio` across `𝓕₃(N)`. -/
theorem prism3GapRatio_le_balanced {N L₀ L₁ L₂ : ℕ} (hN : 6 ≤ N)
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (hVert : prism3Vertices L₀ L₁ L₂ = N) :
    prism3GapRatio L₀ L₁ L₂ ≤ prism3GapRatio (balLen₀ N) (balLen₁ N) (balLen₂ N) := by
  let q := balLen₀ N
  have hq : 1 ≤ q := one_le_balLen₀ hN
  have hb₀ := one_le_balLen₀ hN
  have hb₁ := one_le_balLen₁ hN
  have hb₂ := one_le_balLen₂ hN
  have hSumEq : (L₀ : ℝ) + (L₁ : ℝ) + (L₂ : ℝ) =
      (balLen₀ N : ℝ) + (balLen₁ N : ℝ) + (balLen₂ N : ℝ) := by
    have hNat : L₀ + L₁ + L₂ = balLen₀ N + balLen₁ N + balLen₂ N := by
      have hB := prism3Vertices_balanced hN
      dsimp [prism3Vertices] at hVert hB
      omega
    exact_mod_cast hNat
  have ⟨hm₀, hm₁, hm₂⟩ := balLen_in_secant hN
  have ze₀ := (inv_sub_secant_eq_zero_iff hb₀ hq).mpr hm₀
  have ze₁ := (inv_sub_secant_eq_zero_iff hb₁ hq).mpr hm₁
  have ze₂ := (inv_sub_secant_eq_zero_iff hb₂ hq).mpr hm₂
  have ge₀ := inv_sub_secant_nonneg h₀ hq
  have ge₁ := inv_sub_secant_nonneg h₁ hq
  have ge₂ := inv_sub_secant_nonneg h₂ hq
  set SL : ℝ := (1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)
  set SB : ℝ := (1 : ℝ) / (balLen₀ N : ℝ) + (1 : ℝ) / (balLen₁ N : ℝ) +
    (1 : ℝ) / (balLen₂ N : ℝ)
  have hSL_pos : 0 < SL := by
    have p0 : 0 < (1 : ℝ) / (L₀ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    have p1 : 0 < (1 : ℝ) / (L₁ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    have p2 : 0 < (1 : ℝ) / (L₂ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    dsimp [SL]; linarith
  have hSB_pos : 0 < SB := by
    have p0 : 0 < (1 : ℝ) / (balLen₀ N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    have p1 : 0 < (1 : ℝ) / (balLen₁ N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    have p2 : 0 < (1 : ℝ) / (balLen₂ N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    dsimp [SB]; linarith
  have hDiff :
      SL - SB =
        ((1 : ℝ) / (L₀ : ℝ) -
          ((1 : ℝ) / (q : ℝ) - ((L₀ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)))) +
        ((1 : ℝ) / (L₁ : ℝ) -
          ((1 : ℝ) / (q : ℝ) - ((L₁ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)))) +
        ((1 : ℝ) / (L₂ : ℝ) -
          ((1 : ℝ) / (q : ℝ) - ((L₂ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)))) := by
    dsimp only [SL, SB]
    have hLin :
        ((L₀ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((L₁ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((L₂ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) =
        ((balLen₀ N : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((balLen₁ N : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((balLen₂ N : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]
      congr 1
      linarith
    linarith
  have hSB_le_SL : SB ≤ SL := by linarith
  dsimp only [prism3GapRatio]
  exact (gap_func_le_iff hSB_pos hSL_pos).mpr hSB_le_SL

/-- **Strict Uniqueness of the Balanced Extremizer Across `𝓕₃(N)`**:
For every `N ≥ 6` and `(L₀, L₁, L₂)` with `1 ≤ L₀, L₁, L₂` and `prism3Vertices L₀ L₁ L₂ = N`,
`prism3GapRatio L₀ L₁ L₂ = prism3GapRatio (balLen₀ N) (balLen₁ N) (balLen₂ N)` holds **if and only
if** `[L₀, L₁, L₂]` is a permutation of `[balLen₀ N, balLen₁ N, balLen₂ N]`. -/
theorem prism3GapRatio_eq_balanced_iff {N L₀ L₁ L₂ : ℕ} (hN : 6 ≤ N)
    (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂)
    (hVert : prism3Vertices L₀ L₁ L₂ = N) :
    prism3GapRatio L₀ L₁ L₂ = prism3GapRatio (balLen₀ N) (balLen₁ N) (balLen₂ N) ↔
      [L₀, L₁, L₂].Perm [balLen₀ N, balLen₁ N, balLen₂ N] := by
  constructor
  · intro hEq
    let q := balLen₀ N
    have hq : 1 ≤ q := one_le_balLen₀ hN
    have hb₀ := one_le_balLen₀ hN
    have hb₁ := one_le_balLen₁ hN
    have hb₂ := one_le_balLen₂ hN
    have hNat : L₀ + L₁ + L₂ = balLen₀ N + balLen₁ N + balLen₂ N := by
      have hB := prism3Vertices_balanced hN
      dsimp [prism3Vertices] at hVert hB
      omega
    have hSumEq : (L₀ : ℝ) + (L₁ : ℝ) + (L₂ : ℝ) =
        (balLen₀ N : ℝ) + (balLen₁ N : ℝ) + (balLen₂ N : ℝ) := by
      exact_mod_cast hNat
    have ⟨hm₀, hm₁, hm₂⟩ := balLen_in_secant hN
    have ze₀ := (inv_sub_secant_eq_zero_iff hb₀ hq).mpr hm₀
    have ze₁ := (inv_sub_secant_eq_zero_iff hb₁ hq).mpr hm₁
    have ze₂ := (inv_sub_secant_eq_zero_iff hb₂ hq).mpr hm₂
    have ge₀ := inv_sub_secant_nonneg h₀ hq
    have ge₁ := inv_sub_secant_nonneg h₁ hq
    have ge₂ := inv_sub_secant_nonneg h₂ hq
    set SL : ℝ := (1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ)
    set SB : ℝ := (1 : ℝ) / (balLen₀ N : ℝ) + (1 : ℝ) / (balLen₁ N : ℝ) +
      (1 : ℝ) / (balLen₂ N : ℝ)
    have hSL_pos : 0 < SL := by
      have p0 : 0 < (1 : ℝ) / (L₀ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
      have p1 : 0 < (1 : ℝ) / (L₁ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
      have p2 : 0 < (1 : ℝ) / (L₂ : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
      dsimp [SL]; linarith
    have hSB_pos : 0 < SB := by
      have p0 : 0 < (1 : ℝ) / (balLen₀ N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
      have p1 : 0 < (1 : ℝ) / (balLen₁ N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
      have p2 : 0 < (1 : ℝ) / (balLen₂ N : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
      dsimp [SB]; linarith
    have hSL_eq_SB : SB = SL := by
      dsimp only [prism3GapRatio] at hEq
      exact (gap_func_eq_iff hSB_pos hSL_pos).mp hEq
    have hLin :
        ((L₀ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((L₁ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((L₂ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) =
        ((balLen₀ N : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((balLen₁ N : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) +
          ((balLen₂ N : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1)) := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]
      congr 1
      linarith
    have hZero₀ :
        (1 : ℝ) / (L₀ : ℝ) -
          ((1 : ℝ) / (q : ℝ) - ((L₀ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1))) = 0 := by
      dsimp only [SL, SB] at hSL_eq_SB; linarith
    have hZero₁ :
        (1 : ℝ) / (L₁ : ℝ) -
          ((1 : ℝ) / (q : ℝ) - ((L₁ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1))) = 0 := by
      dsimp only [SL, SB] at hSL_eq_SB; linarith
    have hZero₂ :
        (1 : ℝ) / (L₂ : ℝ) -
          ((1 : ℝ) / (q : ℝ) - ((L₂ : ℝ) - (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1))) = 0 := by
      dsimp only [SL, SB] at hSL_eq_SB; linarith
    have hc₀ : L₀ = q ∨ L₀ = q + 1 := (inv_sub_secant_eq_zero_iff h₀ hq).mp hZero₀
    have hc₁ : L₁ = q ∨ L₁ = q + 1 := (inv_sub_secant_eq_zero_iff h₁ hq).mp hZero₁
    have hc₂ : L₂ = q ∨ L₂ = q + 1 := (inv_sub_secant_eq_zero_iff h₂ hq).mp hZero₂
    -- Classify mod 3 remainder of N - 3
    have hRem :
        (balLen₁ N = q ∧ balLen₂ N = q) ∨
        (balLen₁ N = q ∧ balLen₂ N = q + 1) ∨
        (balLen₁ N = q + 1 ∧ balLen₂ N = q + 1) := by
      dsimp [q, balLen₀, balLen₁, balLen₂]
      omega
    change [L₀, L₁, L₂].Perm [q, balLen₁ N, balLen₂ N]
    rcases hRem with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [r1, r2] at hNat ⊢
      have heq : L₀ = q ∧ L₁ = q ∧ L₂ = q := by
        rcases hc₀ with rfl | rfl <;> rcases hc₁ with rfl | rfl <;>
          rcases hc₂ with rfl | rfl <;> omega
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact List.Perm.refl _
    · rw [r1, r2] at hNat ⊢
      have hcases :
          (L₀ = q ∧ L₁ = q ∧ L₂ = q + 1) ∨
          (L₀ = q ∧ L₁ = q + 1 ∧ L₂ = q) ∨
          (L₀ = q + 1 ∧ L₁ = q ∧ L₂ = q) := by
        rcases hc₀ with rfl | rfl <;> rcases hc₁ with rfl | rfl <;>
          rcases hc₂ with rfl | rfl <;> omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact List.Perm.refl _
      · exact List.Perm.cons q (List.Perm.swap q (q + 1) [])
      · exact (List.Perm.swap q (q + 1) [q]).trans
          (List.Perm.cons q (List.Perm.swap q (q + 1) []))
    · rw [r1, r2] at hNat ⊢
      have hcases :
          (L₀ = q ∧ L₁ = q + 1 ∧ L₂ = q + 1) ∨
          (L₀ = q + 1 ∧ L₁ = q ∧ L₂ = q + 1) ∨
          (L₀ = q + 1 ∧ L₁ = q + 1 ∧ L₂ = q) := by
        rcases hc₀ with rfl | rfl <;> rcases hc₁ with rfl | rfl <;>
          rcases hc₂ with rfl | rfl <;> omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact List.Perm.refl _
      · exact List.Perm.swap q (q + 1) [q + 1]
      · exact (List.Perm.cons (q + 1) (List.Perm.swap q (q + 1) [])).trans
          (List.Perm.swap q (q + 1) [q + 1])
  · intro hPerm
    have hMapSum := List.Perm.sum_eq (hPerm.map (fun L : ℕ => (1 : ℝ) / (L : ℝ)))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hMapSum
    have hS :
        (1 : ℝ) / (L₀ : ℝ) + (1 : ℝ) / (L₁ : ℝ) + (1 : ℝ) / (L₂ : ℝ) =
          (1 : ℝ) / (balLen₀ N : ℝ) + (1 : ℝ) / (balLen₁ N : ℝ) + (1 : ℝ) / (balLen₂ N : ℝ) := by
      linarith
    dsimp only [prism3GapRatio]
    rw [hS]

end TruthMines.MetricTSPFourThirds
