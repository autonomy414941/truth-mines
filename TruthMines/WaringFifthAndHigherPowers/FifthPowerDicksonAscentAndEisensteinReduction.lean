import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.WaringFifthAndHigherPowers.Defs
import TruthMines.WaringFifthAndHigherPowers.SingularSeriesDescentObstructions
import TruthMines.WaringFifthAndHigherPowers.ExactPositivePowerAnchors

/-!
# Fifth-Power `O(N^(7/10))` Eisenstein–Loeschian Gap Compression, Threshold Certificates, and Local Obstructions

Classical greedy single-fifth-power descent (`N - ⌊N^(1/5)⌋^5`, Dickson 1933; Benfield & Lippard
`arXiv:2404.08193v2`, Section 11) and symmetric two-power pairing `(u + v)^5 + (u - v)^5` both
encounter consecutive gaps of order `Θ(N^(4/5))`.

This module breaks the `N^(4/5)` greedy fifth-power gap barrier unconditionally down to
`O(N^(7/10))` using the Eisenstein zero-sum six-fifth-power biquadratic collapse, proves sharp
threshold certificates for Benfield–Lippard Conjecture 5.2 (`87918`) and `g(5) = 37` (`223`),
and establishes three machine-checked local obstructions (`mod 3`, `mod 25`, `mod 11`) governing
Eisenstein fifth-power decompositions:

1. **Unconditional `O(N^(7/10))` Six-Fifth-Power Gap Compression
   (`eisenstein_six_fifth_power_sub_four_fifths_gap_compression` &
   `fifth_power_global_seven_tenths_compression`)**:
   Via parity-matched two-stage Bachet–Loeschian `X^2 + 3 Y^2 = 4 Q` approximation
   (`loeschian_two_stage_quarter_power_approx`, `0 ≤ T - Q ≤ 6 * Nat.sqrt u + 5`) inside the
   Cauchy–Loeschian positivity cone `4 Q ≤ 3 u^2 ⟹ v₁ + v₂ ≤ u`, every integer `N ≥ 6144`
   lies within `420 * u^3 * Nat.sqrt u + 458 * u^3 = O(N^(7/10))` above a sum of `6`
   nonnegative fifth powers (`6 u^5 ≤ N ≤ 34 u^5`).
2. **Dickson Single-Step and Eisenstein Six-Step Ascent Transfers
   (`dickson_single_step_ascent` & `eisenstein_six_step_ascent`)**:
   Non-weakening finite-band to higher-band representation transfers for `IsSumOfAtMostPowers 5`.
3. **Sharp Pure-Kernel Obstruction Certificates for Conjecture 5.2 and `g(5) = 37`
   (`conjecture_five_two_sharp_threshold_witness`, `fifth_power_sixteen_and_eighteen_obstruction_witnesses`,
   `wieferich_chen_thirtyseven_sharp_witness`)**:
   Certifies `¬ IsSumOfAtMostPowers 5 17 87918` (with exact `18`-summand witness),
   `¬ IsSumOfAtMostPowers 5 16 98604`, `¬ IsSumOfAtMostPowers 5 18 32016`, and
   `¬ IsSumOfAtMostPowers 5 36 223`.
4. **Universal `mod 3`, Equal-Center `25`-Adic, and Single-Block `mod 11` Eisenstein Obstructions**:
   - Every Eisenstein `6`-fifth-power block—and any finite sum of blocks even with arbitrary
     distinct centers—is universally divisible by `3` (`eisenstein_multiblock_universal_mod_three_obstruction`).
   - Any `m`-block equal-center Eisenstein sum with `¬ (5 ∣ m)` (`6, 12, 18, 24` fifth powers)
     never has `5`-adic valuation `1` (`5 ∣ S ⟹ 25 ∣ S`), whereas two varied centers `(u₁, u₂)`
     escape every nonzero multiple of `5` modulo `25`.
   - Every single Eisenstein `6`-block avoids `±4 (mod 11)`.
-/

set_option autoImplicit false

namespace TruthMines.WaringFifthAndHigherPowers

/-! ## Part I: Unconditional `O(N^(7/10))` Eisenstein–Loeschian Six-Fifth-Power Gap Compression -/

/-- Cauchy–Loeschian positivity cone: `4 * (v₁^2 + v₁ * v₂ + v₂^2) ≤ 3 * u^2` implies `v₁ + v₂ ≤ u`. -/
theorem loeschian_cone_sum_le {u v₁ v₂ : ℕ}
    (hcone : 4 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) ≤ 3 * u ^ 2) :
    v₁ + v₂ ≤ u := by
  have hsq : 3 * (v₁ + v₂) ^ 2 ≤ 4 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) := by
    zify
    have hdiff : 4 * ((v₁ : ℤ) ^ 2 + v₁ * v₂ + v₂ ^ 2) - 3 * ((v₁ : ℤ) + v₂) ^ 2 =
        ((v₁ : ℤ) - v₂) ^ 2 := by ring
    nlinarith [sq_nonneg ((v₁ : ℤ) - v₂)]
  have hle : 3 * (v₁ + v₂) ^ 2 ≤ 3 * u ^ 2 := le_trans hsq hcone
  by_contra hgt
  have hge : u + 1 ≤ v₁ + v₂ := by omega
  have hstrict : 3 * u ^ 2 < 3 * (v₁ + v₂) ^ 2 := by nlinarith
  omega

/-- Whenever `v₁ + v₂ ≤ u`, `6 u^5 + 40 u^3 Q + 20 u Q^2` (`Q = v₁^2 + v₁ v₂ + v₂^2`) is a sum of
`6` nonnegative fifth powers (`IsSumOfAtMostPowers 5 6`). -/
theorem isSumOfAtMostPowers_five_six_of_eisenstein_norm {u v₁ v₂ : ℕ}
    (huv : v₁ + v₂ ≤ u) :
    let Q := v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2
    IsSumOfAtMostPowers 5 6 (6 * u ^ 5 + 40 * u ^ 3 * Q + 20 * u * Q ^ 2) := by
  intro Q
  refine ⟨[u + v₁, u - v₁, u + v₂, u - v₂, u + v₁ + v₂, u - (v₁ + v₂)], rfl, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  zify [show v₁ ≤ u by omega, show v₂ ≤ u by omega, huv]
  have hid := (eisenstein_six_fifth_powers_biquadratic_identity (u : ℤ) (v₁ : ℤ) (v₂ : ℤ)).1
  dsimp only [Q]
  push_cast
  linarith

/-- **Two-Stage Parity-Matched Bachet–Loeschian `O(T^(1/4))` Approximation**:
for every `u ≥ 4` and `1 ≤ T ≤ (3 * u^2) / 4`, there exist `v₁, v₂ : ℕ` in the positivity cone
`v₁ + v₂ ≤ u` such that `Q = v₁^2 + v₁ * v₂ + v₂^2 ≤ T` and `T - Q ≤ 6 * u.sqrt + 5`. -/
theorem loeschian_two_stage_quarter_power_approx {u T : ℕ}
    (hu : 4 ≤ u) (hT_lo : 1 ≤ T) (hT_hi : 4 * T ≤ 3 * u ^ 2) :
    ∃ v₁ v₂ : ℕ,
      v₁ + v₂ ≤ u ∧
      v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 ≤ T ∧
      T - (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) ≤ 6 * u.sqrt + 5 := by
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 4 * T := ⟨4 * T, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = M.sqrt := ⟨M.sqrt, rfl⟩
  have hs_lo : s * s ≤ M := by rw [hs_def]; exact Nat.sqrt_le M
  have hs_hi : M < (s + 1) * (s + 1) := by rw [hs_def]; exact Nat.lt_succ_sqrt M
  clear hs_def
  have hs_exp : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  have hs_ge_two : 2 ≤ s := by
    by_contra hlt
    have hs1 : s ≤ 1 := by omega
    nlinarith
  have hs_lt_two_u : s < 2 * u := by
    by_contra hge
    have h4u : 4 * u ^ 2 ≤ s * s := by nlinarith
    have h3u : s * s ≤ 3 * u ^ 2 := by linarith
    nlinarith
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = if 3 ≤ M - s * s then s else s - 1 :=
    ⟨if 3 ≤ M - s * s then s else s - 1, rfl⟩
  have hX_props : 1 ≤ X ∧ X * X ≤ M ∧ 3 ≤ M - X * X ∧ M - X * X ≤ 4 * s - 1 ∧
      M - X * X ≤ 4 * X + 3 := by
    split_ifs at hX_def with hcond
    · rw [hX_def]
      exact ⟨by omega, hs_lo, hcond, by omega, by omega⟩
    · rw [hX_def]
      obtain ⟨d, rfl⟩ : ∃ d, s = d + 2 := ⟨s - 2, by omega⟩
      have hd1 : d + 2 - 1 = d + 1 := by omega
      rw [hd1]
      have hexp1 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by ring
      have hexp2 : (d + 2) * (d + 2) = d * d + 4 * d + 4 := by ring
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  clear hX_def
  rcases hX_props with ⟨hX1, hX2_le, hR3, hR_s, hR_X⟩
  obtain ⟨R, hR_def⟩ : ∃ R : ℕ, R = M - X * X := ⟨M - X * X, rfl⟩
  rw [← hR_def] at hR3 hR_s hR_X
  obtain ⟨y₀, hy0_def⟩ : ∃ y₀ : ℕ, y₀ = (R / 3).sqrt := ⟨(R / 3).sqrt, rfl⟩
  have hy0_lo : y₀ * y₀ ≤ R / 3 := by rw [hy0_def]; exact Nat.sqrt_le (R / 3)
  have hy0_hi : R / 3 < (y₀ + 1) * (y₀ + 1) := by rw [hy0_def]; exact Nat.lt_succ_sqrt (R / 3)
  clear hy0_def
  have hy0_ge_one : 1 ≤ y₀ := by
    by_contra hlt
    have hy0_z : y₀ = 0 := by omega
    rw [hy0_z] at hy0_hi
    omega
  obtain ⟨Y, hY_def⟩ : ∃ Y : ℕ, Y = if y₀ % 2 = X % 2 then y₀ else y₀ - 1 :=
    ⟨if y₀ % 2 = X % 2 then y₀ else y₀ - 1, rfl⟩
  have hY_props : Y ≤ y₀ ∧ y₀ ≤ Y + 1 ∧ Y % 2 = X % 2 := by
    rw [hY_def]
    split_ifs with hp
    · exact ⟨le_refl _, by omega, hp⟩
    · exact ⟨by omega, by omega, by omega⟩
  clear hY_def
  rcases hY_props with ⟨hY_le_y0, hy0_le_Y1, hY_par⟩
  have h3Y_le_R : 3 * (Y * Y) ≤ R := by
    have h1 : 3 * (Y * Y) ≤ 3 * (y₀ * y₀) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul hY_le_y0 hY_le_y0)
    have h2 : 3 * (y₀ * y₀) ≤ 3 * (R / 3) := Nat.mul_le_mul_left 3 hy0_lo
    have h3 : 3 * (R / 3) ≤ R := Nat.mul_div_le R 3
    omega
  have hY_le_X : Y ≤ X := by
    by_contra hgt
    have hYX1 : X + 1 ≤ Y := by omega
    have h3X : 3 * ((X + 1) * (X + 1)) ≤ 3 * (Y * Y) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul hYX1 hYX1)
    have hexpX : 3 * ((X + 1) * (X + 1)) = 3 * (X * X) + 6 * X + 3 := by ring
    omega
  have hR_gap : R - 3 * (Y * Y) ≤ 12 * Y + 11 := by
    have hR_div : R ≤ 3 * (R / 3) + 2 := by omega
    have hy1_le : (y₀ + 1) * (y₀ + 1) ≤ (Y + 2) * (Y + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hY2_exp : 3 * ((Y + 2) * (Y + 2)) = 3 * (Y * Y) + 12 * Y + 12 := by ring
    omega
  obtain ⟨ru, hru_def⟩ : ∃ ru : ℕ, ru = u.sqrt := ⟨u.sqrt, rfl⟩
  have hru_hi : u < (ru + 1) * (ru + 1) := by rw [hru_def]; exact Nat.lt_succ_sqrt u
  rw [← hru_def]
  clear hru_def
  have hY_sqrt : Y ≤ 2 * ru + 1 := by
    have hR_8u : R < 8 * u := by omega
    by_contra hgt
    have hYr : 2 * ru + 2 ≤ Y := by omega
    have h3Yr : 3 * ((2 * ru + 2) * (2 * ru + 2)) ≤ 3 * (Y * Y) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul hYr hYr)
    have hexp_ru : (ru + 1) * (ru + 1) = ru * ru + 2 * ru + 1 := by ring
    have hexp_2ru : 3 * ((2 * ru + 2) * (2 * ru + 2)) = 12 * (ru * ru) + 24 * ru + 12 := by ring
    omega
  let v₁ := (X - Y) / 2
  let v₂ := Y
  have hv_rel : 2 * v₁ + v₂ = X := by
    dsimp [v₁, v₂]; omega
  have h4Q : 4 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) = X * X + 3 * (Y * Y) := by
    have halg : 4 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) = (2 * v₁ + v₂) ^ 2 + 3 * v₂ ^ 2 := by ring
    rw [halg, hv_rel]
    dsimp [v₂]; ring
  have h4Q_le_M : 4 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) ≤ M := by
    rw [h4Q]; omega
  refine ⟨v₁, v₂, ?_, ?_, ?_⟩
  · exact loeschian_cone_sum_le (by linarith)
  · omega
  · omega

/-- **Unconditional `O(N^(7/10))` Eisenstein Six-Fifth-Power Gap Compression on `[6 u^5, 34 u^5]`**:
for every center `u ≥ 4` and every target `N ∈ [6 u^5, 34 u^5]`, there exists a sum `E ≤ N` of
`6` nonnegative fifth powers satisfying `N - E ≤ 420 * u^3 * u.sqrt + 458 * u^3`. -/
theorem eisenstein_six_fifth_power_sub_four_fifths_gap_compression {u N : ℕ}
    (hu : 4 ≤ u) (hlo : 6 * u ^ 5 ≤ N) (hhi : N ≤ 34 * u ^ 5) :
    ∃ E : ℕ, IsSumOfAtMostPowers 5 6 E ∧ E ≤ N ∧
      N - E ≤ 420 * u ^ 3 * u.sqrt + 458 * u ^ 3 := by
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = (N + 14 * u ^ 5) / (20 * u) :=
    ⟨(N + 14 * u ^ 5) / (20 * u), rfl⟩
  have hu_pos : 0 < 20 * u := by omega
  have hK_mul_le : 20 * u * K ≤ N + 14 * u ^ 5 := by
    rw [hK_def]; exact Nat.mul_div_le _ _
  have hdiv_lt : N + 14 * u ^ 5 < 20 * u * (K + 1) := by
    rw [hK_def]
    have hdm := Nat.div_add_mod (N + 14 * u ^ 5) (20 * u)
    have hmlt := Nat.mod_lt (N + 14 * u ^ 5) hu_pos
    nlinarith
  have hK_lo : u ^ 4 ≤ K := by
    rw [hK_def]
    have h20 : 20 * u ^ 5 ≤ N + 14 * u ^ 5 := by omega
    have hfac : u ^ 4 * (20 * u) = 20 * u ^ 5 := by ring
    exact (Nat.le_div_iff_mul_le hu_pos).mpr (by linarith)
  have h20K_le : 20 * K ≤ 48 * u ^ 4 := by
    have h48 : N + 14 * u ^ 5 ≤ 48 * u ^ 5 := by omega
    have h1 : 20 * u * K ≤ 48 * u ^ 5 := le_trans hK_mul_le h48
    have heq1 : 20 * u * K = u * (20 * K) := by ring
    have heq2 : 48 * u ^ 5 = u * (48 * u ^ 4) := by ring
    have h2 : u * (20 * K) ≤ u * (48 * u ^ 4) := by linarith
    exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < u)
  clear hK_def
  obtain ⟨W, hW_def⟩ : ∃ W : ℕ, W = K.sqrt := ⟨K.sqrt, rfl⟩
  have hW_sq_le : W * W ≤ K := by rw [hW_def]; exact Nat.sqrt_le K
  have hK_lt_W1 : K < (W + 1) * (W + 1) := by
    have h := Nat.lt_succ_sqrt K
    rw [← hW_def] at h
    exact h
  clear hW_def
  have hW_lo : u ^ 2 ≤ W := by
    by_contra hlt
    have hW_ub : W + 1 ≤ u ^ 2 := by omega
    have hW_sq : (W + 1) * (W + 1) ≤ u ^ 4 := by
      calc (W + 1) * (W + 1) ≤ u ^ 2 * u ^ 2 := Nat.mul_le_mul hW_ub hW_ub
        _ = u ^ 4 := by ring
    omega
  let T := W - u ^ 2
  have hW_eq : W = T + u ^ 2 := by omega
  have h4T_le : 4 * T ≤ 3 * u ^ 2 := by
    by_contra hgt
    have h4W : 7 * u ^ 2 + 1 ≤ 4 * W := by omega
    have h49 : (7 * u ^ 2 + 1) * (7 * u ^ 2 + 1) ≤ (4 * W) * (4 * W) :=
      Nat.mul_le_mul h4W h4W
    have hexpL : (7 * u ^ 2 + 1) * (7 * u ^ 2 + 1) = 49 * u ^ 4 + 14 * u ^ 2 + 1 := by ring
    have hexpR : (4 * W) * (4 * W) = 16 * (W * W) := by ring
    omega
  by_cases hT0 : T = 0
  · refine ⟨6 * u ^ 5, ?_, hlo, ?_⟩
    · simpa using isSumOfAtMostPowers_five_six_of_eisenstein_norm (u := u) (v₁ := 0) (v₂ := 0) (by omega)
    · have hW_u2 : W = u ^ 2 := by omega
      have hK_lt : K < (u ^ 2 + 1) * (u ^ 2 + 1) := by rwa [← hW_u2]
      have hK_exp : (u ^ 2 + 1) * (u ^ 2 + 1) = u ^ 4 + 2 * u ^ 2 + 1 := by ring
      have hK1_le : K + 1 ≤ u ^ 4 + 2 * u ^ 2 + 1 := by omega
      have hN_ub : N + 14 * u ^ 5 ≤ 20 * u * (u ^ 4 + 2 * u ^ 2 + 1) :=
        le_trans (Nat.le_of_lt hdiv_lt) (Nat.mul_le_mul_left (20 * u) hK1_le)
      have hmul_exp : 20 * u * (u ^ 4 + 2 * u ^ 2 + 1) = 20 * u ^ 5 + 40 * u ^ 3 + 20 * u := by ring
      have hu_le_u3 : u ≤ u ^ 3 := by
        calc u = u ^ 1 := by ring
          _ ≤ u ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
  · obtain ⟨v₁, v₂, huv, hQ_le, hQ_gap⟩ :=
      loeschian_two_stage_quarter_power_approx hu (by omega : 1 ≤ T) h4T_le
    obtain ⟨ru, hru_def⟩ : ∃ ru : ℕ, ru = u.sqrt := ⟨u.sqrt, rfl⟩
    have hru_le_u : ru ≤ u := by
      have hsq : ru * ru ≤ u := by rw [hru_def]; exact Nat.sqrt_le u
      by_contra hgt
      have hge : u + 1 ≤ ru := by omega
      have hmul : (u + 1) * (u + 1) ≤ ru * ru := Nat.mul_le_mul hge hge
      have hexp : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by ring
      omega
    rw [← hru_def] at hQ_gap ⊢
    clear hru_def
    obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, Q = v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 :=
      ⟨v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2, rfl⟩
    rw [← hQ_def] at hQ_le hQ_gap
    let E := 6 * u ^ 5 + 40 * u ^ 3 * Q + 20 * u * Q ^ 2
    have hE_rep : IsSumOfAtMostPowers 5 6 E := by
      dsimp [E]; rw [hQ_def]
      exact isSumOfAtMostPowers_five_six_of_eisenstein_norm huv
    have hE_id : E + 14 * u ^ 5 = 20 * u * ((Q + u ^ 2) * (Q + u ^ 2)) := by
      dsimp [E]; ring
    have hQ_W : Q + u ^ 2 ≤ W := by omega
    have hE_le_N : E ≤ N := by
      have h1 : (Q + u ^ 2) * (Q + u ^ 2) ≤ K :=
        le_trans (Nat.mul_le_mul hQ_W hQ_W) hW_sq_le
      have h2 : 20 * u * ((Q + u ^ 2) * (Q + u ^ 2)) ≤ 20 * u * K :=
        Nat.mul_le_mul_left (20 * u) h1
      omega
    refine ⟨E, hE_rep, hE_le_N, ?_⟩
    have hN_W1 : N + 14 * u ^ 5 ≤ 20 * u * ((W + 1) * (W + 1)) := by
      have hK1 : K + 1 ≤ (W + 1) * (W + 1) := by omega
      exact le_trans (Nat.le_of_lt hdiv_lt) (Nat.mul_le_mul_left (20 * u) hK1)
    have hstep1 : W + 1 - (Q + u ^ 2) ≤ 6 * ru + 6 := by omega
    have hstep2 : 2 * (W + 1 + (Q + u ^ 2)) ≤ 7 * u ^ 2 + 2 := by omega
    have hdiff_sq : 2 * ((W + 1) * (W + 1) - (Q + u ^ 2) * (Q + u ^ 2)) ≤
        (6 * ru + 6) * (7 * u ^ 2 + 2) := by
      have hfac : (W + 1) * (W + 1) - (Q + u ^ 2) * (Q + u ^ 2) =
          (W + 1 - (Q + u ^ 2)) * (W + 1 + (Q + u ^ 2)) := by
        obtain ⟨c, hc⟩ : ∃ c, W + 1 = (Q + u ^ 2) + c := ⟨W + 1 - (Q + u ^ 2), by omega⟩
        have hsub_c : W + 1 - (Q + u ^ 2) = c := by omega
        rw [hsub_c, hc]
        have hexp_c : ((Q + u ^ 2) + c) * ((Q + u ^ 2) + c) =
            (Q + u ^ 2) * (Q + u ^ 2) + c * ((Q + u ^ 2) + c + (Q + u ^ 2)) := by ring
        rw [hexp_c, Nat.add_sub_cancel_left]
      rw [hfac]
      calc 2 * ((W + 1 - (Q + u ^ 2)) * (W + 1 + (Q + u ^ 2)))
          = (W + 1 - (Q + u ^ 2)) * (2 * (W + 1 + (Q + u ^ 2))) := by ring
        _ ≤ (6 * ru + 6) * (7 * u ^ 2 + 2) := Nat.mul_le_mul hstep1 hstep2
    have hNE : N - E ≤ 20 * u * ((W + 1) * (W + 1) - (Q + u ^ 2) * (Q + u ^ 2)) := by
      have hsub_mul : 20 * u * ((W + 1) * (W + 1)) - 20 * u * ((Q + u ^ 2) * (Q + u ^ 2)) =
          20 * u * ((W + 1) * (W + 1) - (Q + u ^ 2) * (Q + u ^ 2)) :=
        (Nat.mul_sub_left_distrib (20 * u) _ _).symm
      omega
    have hrem_2 : 2 * (N - E) ≤ 2 * (10 * u * ((6 * ru + 6) * (7 * u ^ 2 + 2))) := by
      calc 2 * (N - E)
          ≤ 2 * (20 * u * ((W + 1) * (W + 1) - (Q + u ^ 2) * (Q + u ^ 2))) :=
            Nat.mul_le_mul_left 2 hNE
        _ = 20 * u * (2 * ((W + 1) * (W + 1) - (Q + u ^ 2) * (Q + u ^ 2))) := by ring
        _ ≤ 20 * u * ((6 * ru + 6) * (7 * u ^ 2 + 2)) := Nat.mul_le_mul_left _ hdiff_sq
        _ = 2 * (10 * u * ((6 * ru + 6) * (7 * u ^ 2 + 2))) := by ring
    have hpoly : 10 * u * ((6 * ru + 6) * (7 * u ^ 2 + 2)) ≤
        420 * u ^ 3 * ru + 458 * u ^ 3 := by
      have hexp : 10 * u * ((6 * ru + 6) * (7 * u ^ 2 + 2)) =
          420 * u ^ 3 * ru + 420 * u ^ 3 + 120 * u * ru + 120 * u := by ring
      have h1 : 120 * u * ru ≤ 120 * u ^ 2 := by
        have hrew : 120 * u ^ 2 = 120 * u * u := by ring
        rw [hrew]
        exact Nat.mul_le_mul_left (120 * u) hru_le_u
      have h2 : 120 * u ^ 2 + 120 * u ≤ 38 * u ^ 3 := by
        obtain ⟨d, rfl⟩ : ∃ d, u = d + 4 := ⟨u - 4, by omega⟩
        have hcub : 38 * (d + 4) ^ 3 =
            (120 * (d + 4) ^ 2 + 120 * (d + 4)) + (38 * d ^ 3 + 336 * d ^ 2 + 744 * d + 32) := by ring
        omega
      omega
    omega

private theorem six_succ_fifth_le_thirtyfour_fifth {u : ℕ} (hu : 4 ≤ u) :
    6 * (u + 1) ^ 5 ≤ 34 * u ^ 5 := by
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 4 := ⟨u - 4, by omega⟩
  have hdiff : 34 * (d + 4) ^ 5 =
      6 * (d + 4 + 1) ^ 5 +
      (28 * d ^ 5 + 530 * d ^ 4 + 3940 * d ^ 3 + 14260 * d ^ 2 + 24770 * d + 16066) := by
    ring
  omega

private theorem exists_eisenstein_band_center :
    ∀ N : ℕ, 6144 ≤ N → ∃ u : ℕ, 4 ≤ u ∧ 6 * u ^ 5 ≤ N ∧ N ≤ 34 * u ^ 5
  | 0, h => by omega
  | N + 1, h => by
    by_cases hbase : N + 1 = 6144
    · exact ⟨4, by decide, by omega, by omega⟩
    · obtain ⟨u, hu4, hlo, hhi⟩ := exists_eisenstein_band_center N (by omega)
      by_cases hfit : N + 1 ≤ 34 * u ^ 5
      · exact ⟨u, hu4, by omega, hfit⟩
      · refine ⟨u + 1, by omega, ?_, ?_⟩
        · exact le_trans (six_succ_fifth_le_thirtyfour_fifth hu4) (by omega)
        · have hlt : u ^ 5 < (u + 1) ^ 5 :=
            Nat.pow_lt_pow_left (Nat.lt_succ_self u) (by decide)
          omega

/-- **Global All-`N` `O(N^(7/10))` Six-Fifth-Power Gap Compression (`N ≥ 6144`)**:
every integer `N ≥ 6144` admits a center `u ≥ 4` with `6 u^5 ≤ N ≤ 34 u^5` and a sum `E ≤ N` of
`6` nonnegative fifth powers satisfying `N - E ≤ 420 * u^3 * u.sqrt + 458 * u^3`. -/
theorem fifth_power_global_seven_tenths_compression {N : ℕ} (hN : 6144 ≤ N) :
    ∃ u E : ℕ, 4 ≤ u ∧ 6 * u ^ 5 ≤ N ∧ N ≤ 34 * u ^ 5 ∧
      IsSumOfAtMostPowers 5 6 E ∧ E ≤ N ∧
      N - E ≤ 420 * u ^ 3 * u.sqrt + 458 * u ^ 3 := by
  obtain ⟨u, hu4, hlo, hhi⟩ := exists_eisenstein_band_center N hN
  obtain ⟨E, hE, hEle, hrem⟩ :=
    eisenstein_six_fifth_power_sub_four_fifths_gap_compression hu4 hlo hhi
  exact ⟨u, E, hu4, hlo, hhi, hE, hEle, hrem⟩

/-- Minkowski additivity of at-most-`s` representations. -/
theorem isSumOfAtMostPowers_add {k s₁ s₂ n₁ n₂ : ℕ}
    (h₁ : IsSumOfAtMostPowers k s₁ n₁) (h₂ : IsSumOfAtMostPowers k s₂ n₂) :
    IsSumOfAtMostPowers k (s₁ + s₂) (n₁ + n₂) := by
  rcases h₁ with ⟨L₁, hlen₁, hsum₁⟩
  rcases h₂ with ⟨L₂, hlen₂, hsum₂⟩
  exact ⟨L₁ ++ L₂, by rw [List.length_append, hlen₁, hlen₂],
    by rw [List.map_append, List.sum_append, hsum₁, hsum₂]⟩

/-- Classical Dickson single-step ascent on `[A + x^5, B + x^5]`. -/
theorem dickson_single_step_ascent {s A B x N : ℕ}
    (hband : ∀ m : ℕ, A ≤ m → m ≤ B → IsSumOfAtMostPowers 5 s m)
    (hlo : A + x ^ 5 ≤ N) (hhi : N ≤ B + x ^ 5) :
    IsSumOfAtMostPowers 5 (s + 1) N := by
  have hm : IsSumOfAtMostPowers 5 s (N - x ^ 5) := hband (N - x ^ 5) (by omega) (by omega)
  have hx : IsSumOfAtMostPowers 5 1 (x ^ 5) := ⟨[x], rfl, by simp⟩
  have hc := isSumOfAtMostPowers_add hm hx
  have heq : N - x ^ 5 + x ^ 5 = N := by omega
  rwa [heq] at hc

/-- **Eisenstein `O(N^(7/10))` Six-Step Ascent Transfer**:
if `[A, B]` is representable with `≤ s` fifth powers and `u ≥ 4` satisfies
`420 * u^3 * u.sqrt + 458 * u^3 ≤ B - A`, then every `N ∈ [6 u^5 + B, 34 u^5 + A]` is
representable with `≤ s + 6` fifth powers. -/
theorem eisenstein_six_step_ascent {s A B u N : ℕ}
    (hu : 4 ≤ u)
    (hband : ∀ m : ℕ, A ≤ m → m ≤ B → IsSumOfAtMostPowers 5 s m)
    (hwidth : 420 * u ^ 3 * u.sqrt + 458 * u ^ 3 ≤ B - A)
    (hlo : 6 * u ^ 5 + B ≤ N) (hhi : N ≤ 34 * u ^ 5 + A) :
    IsSumOfAtMostPowers 5 (s + 6) N := by
  have hu3_pos : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u (by omega)
  have hAB : A < B := by omega
  obtain ⟨E, hE, hEle, hrem⟩ :=
    eisenstein_six_fifth_power_sub_four_fifths_gap_compression (u := u) (N := N - A)
      hu (by omega) (by omega)
  have hm : IsSumOfAtMostPowers 5 s (N - E) := hband (N - E) (by omega) (by omega)
  have hc := isSumOfAtMostPowers_add hm hE
  have heq : N - E + E = N := by omega
  rwa [heq] at hc

/-! ## Part II: Sharp Threshold Certificates for Conjecture 5.2 (`87918`) and `g(5) = 37` (`223`) -/

/-- Top-level structural inner loop over base multiplicity `0..maxC` for kernel `decide` reduction. -/
def canRepFifthLoop (prev : ℕ → ℕ → Bool) (slots target p : ℕ) : ℕ → Bool
  | 0 => prev slots target
  | c + 1 =>
    if prev (slots - (c + 1)) (target - (c + 1) * p) then true
    else canRepFifthLoop prev slots target p c

/-- Pure-kernel structural fifth-power subset-sum decision procedure. -/
def canRepFifthMulti : ℕ → ℕ → ℕ → Bool
  | 0, _, target => target == 0
  | b + 1, slots, target =>
    let p := (b + 1) ^ 5
    if slots * p < target then false
    else canRepFifthLoop (canRepFifthMulti b) slots target p (min slots (target / p))

private theorem list_partition_fifth_val (v : ℕ) :
    ∀ (L : List ℕ),
      (L.filter (fun x => !(x == v))).length + (L.filter (fun x => x == v)).length = L.length ∧
      ((L.filter (fun x => !(x == v))).map (fun x => x ^ 5)).sum +
        (L.filter (fun x => x == v)).length * v ^ 5 = (L.map (fun x => x ^ 5)).sum
  | [] => by simp
  | a :: tl => by
    obtain ⟨ih₁, ih₂⟩ := list_partition_fifth_val v tl
    by_cases hav : a = v
    · subst hav
      simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.map_cons, List.sum_cons]
      exact ⟨by omega, by nlinarith⟩
    · have hbeq : (a == v) = false := beq_false_of_ne hav
      simp only [List.filter_cons, hbeq, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.map_cons, List.sum_cons]
      exact ⟨by omega, by linarith⟩

private theorem list_sum_fifth_le_mul_max (m : ℕ) :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ m) → (L.map (fun x => x ^ 5)).sum ≤ L.length * m ^ 5
  | [], _ => by simp
  | a :: tl, hall => by
    have ha : a ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left (hall a (by simp)) 5
    have ih := list_sum_fifth_le_mul_max m tl (fun x hx => hall x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem canRepFifthLoop_true (prev : ℕ → ℕ → Bool) (slots target p : ℕ)
    {c : ℕ} (htrue : (if c = 0 then prev slots target
      else prev (slots - c) (target - c * p)) = true) :
    ∀ k : ℕ, c ≤ k → canRepFifthLoop prev slots target p k = true
  | 0, hc => by
    have hc0 : c = 0 := by omega
    subst hc0
    simpa [canRepFifthLoop] using htrue
  | k + 1, hc => by
    unfold canRepFifthLoop
    by_cases hck : c = k + 1
    · subst hck
      simp at htrue
      simp [htrue]
    · have hle : c ≤ k := by omega
      have ih := canRepFifthLoop_true prev slots target p htrue k hle
      by_cases hbranch : prev (slots - (k + 1)) (target - (k + 1) * p) = true
      · simp [hbranch]
      · simp [hbranch, ih]

private theorem canRepFifthMulti_of_bounded_list :
    ∀ (b : ℕ) (L : List ℕ), (∀ x ∈ L, x ≤ b) →
      canRepFifthMulti b L.length (L.map (fun x => x ^ 5)).sum = true
  | 0, L, hall => by
    have hsum0 : (L.map (fun x => x ^ 5)).sum = 0 := by
      induction L with
      | nil => simp
      | cons a tl ih =>
        have ha0 : a = 0 := Nat.le_zero.mp (hall a (by simp))
        subst ha0
        simp [ih (fun x hx => hall x (by simp [hx]))]
    simp [canRepFifthMulti, hsum0]
  | b + 1, L, hall => by
    let slots := L.length
    let target := (L.map (fun x => x ^ 5)).sum
    let p := (b + 1) ^ 5
    have hnot_gt : ¬ (slots * p < target) := by
      have hle := list_sum_fifth_le_mul_max (b + 1) L hall
      dsimp [slots, target, p]; omega
    let L_keep := L.filter (fun x => !(x == b + 1))
    let c := (L.filter (fun x => x == b + 1)).length
    obtain ⟨hlen_part, hsum_part⟩ := list_partition_fifth_val (b + 1) L
    have hc_slots : c ≤ slots := by dsimp [c, slots] at *; omega
    have hc_div : c ≤ target / p := by
      have hp_pos : 0 < p := by dsimp [p]; positivity
      exact (Nat.le_div_iff_mul_le hp_pos).mpr (by dsimp [c, target, p] at *; omega)
    have hc_min : c ≤ min slots (target / p) := le_min hc_slots hc_div
    have hkeep_bound : ∀ x ∈ L_keep, x ≤ b := by
      intro x hx
      have hmem := List.mem_filter.mp hx
      have hle := hall x hmem.1
      have hne : x ≠ b + 1 := by
        intro heq; subst heq; simp at hmem
      omega
    have ih := canRepFifthMulti_of_bounded_list b L_keep hkeep_bound
    have hlen_keep : L_keep.length = slots - c := by dsimp [L_keep, c, slots] at *; omega
    have hsum_keep : (L_keep.map (fun x => x ^ 5)).sum = target - c * p := by
      dsimp [L_keep, c, target, p] at *; omega
    rw [hlen_keep, hsum_keep] at ih
    have hbranch : (if c = 0 then canRepFifthMulti b slots target
        else canRepFifthMulti b (slots - c) (target - c * p)) = true := by
      by_cases hc0 : c = 0
      · rw [hc0] at ih ⊢; simpa using ih
      · simp [hc0, ih]
    change canRepFifthMulti (b + 1) slots target = true
    unfold canRepFifthMulti
    simp only [show ¬ (slots * (b + 1) ^ 5 < target) from hnot_gt, ↓reduceIte]
    exact canRepFifthLoop_true (canRepFifthMulti b) slots target ((b + 1) ^ 5) hbranch _ hc_min

/-- Soundness criterion: if `target < (b + 1)^5` and `canRepFifthMulti b slots target = false`,
then `target` is not a sum of at most `slots` fifth powers. -/
theorem not_isSumOfAtMostPowers_five_of_canRepFifthMulti_false {b slots target : ℕ}
    (htarget : target < (b + 1) ^ 5) (hfalse : canRepFifthMulti b slots target = false) :
    ¬ IsSumOfAtMostPowers 5 slots target := by
  rintro ⟨L, hlen, hsum⟩
  have hbound : ∀ x ∈ L, x ≤ b := by
    intro x hx
    have hmem : x ^ 5 ∈ L.map (fun y => y ^ 5) := List.mem_map_of_mem hx
    have hx_le : x ^ 5 ≤ (L.map (fun y => y ^ 5)).sum := List.le_sum_of_mem hmem
    have hx5 : x ^ 5 ≤ target := by rw [← hsum]; exact hx_le
    by_contra hgt
    have hge : b + 1 ≤ x := by omega
    have hpow : (b + 1) ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left hge 5
    omega
  have htrue := canRepFifthMulti_of_bounded_list b L hbound
  rw [hlen, hsum] at htrue
  rw [htrue] at hfalse
  cases hfalse

/-- **Sharpness of the `87918` Threshold in Benfield–Lippard Conjecture 5.2**:
`87918` cannot be written as a sum of at most `17` fifth powers, whereas it is a sum of
`18` positive fifth powers. -/
theorem conjecture_five_two_sharp_threshold_witness :
    ¬ IsSumOfAtMostPowers 5 17 87918 ∧
    IsSumOfPositivePowers 5 18 87918 := by
  refine ⟨not_isSumOfAtMostPowers_five_of_canRepFifthMulti_false (b := 9) (by decide) (by decide),
    isSumOfPositivePowers_of_cert
      [9, 7, 6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] rfl (by decide) (by decide)⟩

/-- Sharp last-exception certificates for `≤ 16` fifth powers (`98604`) and `≤ 18` fifth powers (`32016`). -/
theorem fifth_power_sixteen_and_eighteen_obstruction_witnesses :
    ¬ IsSumOfAtMostPowers 5 16 98604 ∧
    IsSumOfPositivePowers 5 17 98604 ∧
    ¬ IsSumOfAtMostPowers 5 18 32016 ∧
    IsSumOfPositivePowers 5 19 32016 := by
  refine ⟨not_isSumOfAtMostPowers_five_of_canRepFifthMulti_false (b := 9) (by decide) (by decide),
    isSumOfPositivePowers_of_cert
      [9, 7, 7, 5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1] rfl (by decide) (by decide),
    not_isSumOfAtMostPowers_five_of_canRepFifthMulti_false (b := 7) (by decide) (by decide),
    isSumOfPositivePowers_of_cert
      [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1] rfl (by decide) (by decide)⟩

/-- Sharp lower witness for Wieferich–Chen's `g(5) = 37`: `223` is not a sum of `≤ 36` fifth powers. -/
theorem wieferich_chen_thirtyseven_sharp_witness :
    ¬ IsSumOfAtMostPowers 5 36 223 ∧
    IsSumOfPositivePowers 5 37 223 := by
  refine ⟨not_isSumOfAtMostPowers_five_of_canRepFifthMulti_false (b := 2) (by decide) (by decide),
    isSumOfPositivePowers_of_cert
      ([2, 2, 2, 2, 2, 2] ++ List.replicate 31 1) rfl (by decide) (by decide)⟩

/-! ## Part III: Universal `mod 3`, Equal-Center `25`-Adic, and Single-Block `mod 11` Obstructions -/

/-- Exact Eisenstein six-fifth-power block polynomial `E(u, v₁, v₂)`. -/
def eisensteinFifthBlock (u v₁ v₂ : ℤ) : ℤ :=
  (u + v₁) ^ 5 + (u - v₁) ^ 5 + (u + v₂) ^ 5 + (u - v₂) ^ 5 +
    (u + v₁ + v₂) ^ 5 + (u - v₁ - v₂) ^ 5

/-- **Universal `mod 3` Eisenstein Six-Fifth-Power Divisibility Obstruction**:
every Eisenstein zero-sum six-fifth-power block is divisible by `3` for all `(u, v₁, v₂) ∈ ℤ³`. -/
theorem eisenstein_block_universal_mod_three_obstruction (u v₁ v₂ : ℤ) :
    (3 : ℤ) ∣ eisensteinFifthBlock u v₁ v₂ := by
  let Q := v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2
  have hid := (eisenstein_six_fifth_powers_biquadratic_identity u v₁ v₂).1
  change (3 : ℤ) ∣ (u + v₁) ^ 5 + (u - v₁) ^ 5 + (u + v₂) ^ 5 + (u - v₂) ^ 5 +
    (u + v₁ + v₂) ^ 5 + (u - v₁ - v₂) ^ 5
  rw [hid]
  have hdecomp : 6 * u ^ 5 + 40 * u ^ 3 * Q + 20 * u * Q ^ 2 =
      3 * (2 * u ^ 5 + 13 * u ^ 3 * Q + 7 * u * Q ^ 2) + u * Q * (u ^ 2 - Q) := by ring
  rw [hdecomp]
  refine dvd_add (dvd_mul_right 3 _) ?_
  let w := v₁ - v₂
  have hQ_w : Q = w ^ 2 + 3 * v₁ * v₂ := by dsimp [Q, w]; ring
  obtain ⟨qu, hqu⟩ : ∃ qu : ℤ, qu = u / 3 := ⟨u / 3, rfl⟩
  obtain ⟨qw, hqw⟩ : ∃ qw : ℤ, qw = w / 3 := ⟨w / 3, rfl⟩
  have hru : 3 * qu + u % 3 = u := by rw [hqu]; exact Int.mul_ediv_add_emod u 3
  have hr_lo : 0 ≤ u % 3 := Int.emod_nonneg u (by decide)
  have hr_hi : u % 3 < 3 := Int.emod_lt_of_pos u (by decide)
  have hrw : 3 * qw + w % 3 = w := by rw [hqw]; exact Int.mul_ediv_add_emod w 3
  have hw_lo : 0 ≤ w % 3 := Int.emod_nonneg w (by decide)
  have hw_hi : w % 3 < 3 := Int.emod_lt_of_pos w (by decide)
  clear hqu hqw
  rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with hu0 | hu1 | hu2
  · refine ⟨qu * Q * (u ^ 2 - Q), ?_⟩
    have hu_eq : u = 3 * qu := by omega
    conv_lhs => arg 1; arg 1; rw [hu_eq]
    ring
  · rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with hw0 | hw1 | hw2
    · have hw3 : w = 3 * qw := by omega
      refine ⟨u * (3 * qw ^ 2 + v₁ * v₂) * (u ^ 2 - Q), ?_⟩
      have hQ3 : Q = 3 * (3 * qw ^ 2 + v₁ * v₂) := by rw [hQ_w, hw3]; ring
      conv_lhs => arg 1; arg 2; rw [hQ3]
      ring
    · have hu_eq : u = 3 * qu + 1 := by omega
      have hw_eq : w = 3 * qw + 1 := by omega
      refine ⟨u * Q * (3 * qu ^ 2 + 2 * qu - 3 * qw ^ 2 - 2 * qw - v₁ * v₂), ?_⟩
      have hdiff : u ^ 2 - Q =
          3 * (3 * qu ^ 2 + 2 * qu - 3 * qw ^ 2 - 2 * qw - v₁ * v₂) := by
        rw [hQ_w, hu_eq, hw_eq]; ring
      rw [hdiff]; ring
    · have hu_eq : u = 3 * qu + 1 := by omega
      have hw_eq : w = 3 * qw + 2 := by omega
      refine ⟨u * Q * (3 * qu ^ 2 + 2 * qu - 3 * qw ^ 2 - 4 * qw - 1 - v₁ * v₂), ?_⟩
      have hdiff : u ^ 2 - Q =
          3 * (3 * qu ^ 2 + 2 * qu - 3 * qw ^ 2 - 4 * qw - 1 - v₁ * v₂) := by
        rw [hQ_w, hu_eq, hw_eq]; ring
      rw [hdiff]; ring
  · rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with hw0 | hw1 | hw2
    · have hw3 : w = 3 * qw := by omega
      refine ⟨u * (3 * qw ^ 2 + v₁ * v₂) * (u ^ 2 - Q), ?_⟩
      have hQ3 : Q = 3 * (3 * qw ^ 2 + v₁ * v₂) := by rw [hQ_w, hw3]; ring
      conv_lhs => arg 1; arg 2; rw [hQ3]
      ring
    · have hu_eq : u = 3 * qu + 2 := by omega
      have hw_eq : w = 3 * qw + 1 := by omega
      refine ⟨u * Q * (3 * qu ^ 2 + 4 * qu + 1 - 3 * qw ^ 2 - 2 * qw - v₁ * v₂), ?_⟩
      have hdiff : u ^ 2 - Q =
          3 * (3 * qu ^ 2 + 4 * qu + 1 - 3 * qw ^ 2 - 2 * qw - v₁ * v₂) := by
        rw [hQ_w, hu_eq, hw_eq]; ring
      rw [hdiff]; ring
    · have hu_eq : u = 3 * qu + 2 := by omega
      have hw_eq : w = 3 * qw + 2 := by omega
      refine ⟨u * Q * (3 * qu ^ 2 + 4 * qu - 3 * qw ^ 2 - 4 * qw - v₁ * v₂), ?_⟩
      have hdiff : u ^ 2 - Q =
          3 * (3 * qu ^ 2 + 4 * qu - 3 * qw ^ 2 - 4 * qw - v₁ * v₂) := by
        rw [hQ_w, hu_eq, hw_eq]; ring
      rw [hdiff]; ring

/-- **All-Multiplicity Varied-Center `mod 3` Obstruction**:
any finite sum of Eisenstein zero-sum six-fifth-power blocks—even with arbitrary distinct centers
`(u_i, v_{i,1}, v_{i,2})`—is divisible by `3`. -/
theorem eisenstein_multiblock_universal_mod_three_obstruction :
    ∀ (blocks : List (ℤ × ℤ × ℤ)),
      (3 : ℤ) ∣ (blocks.map (fun b => eisensteinFifthBlock b.1 b.2.1 b.2.2)).sum
  | [] => by simp
  | b :: tl => by
    simp only [List.map_cons, List.sum_cons]
    exact dvd_add (eisenstein_block_universal_mod_three_obstruction b.1 b.2.1 b.2.2)
      (eisenstein_multiblock_universal_mod_three_obstruction tl)

private theorem int_five_prime_mul_not_dvd {a b : ℤ}
    (ha : ¬ ((5 : ℤ) ∣ a)) (hb : ¬ ((5 : ℤ) ∣ b)) :
    ¬ ((5 : ℤ) ∣ a * b) := by
  intro hdvd
  have hmod : (a * b) % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd
  rw [Int.mul_emod] at hmod
  have ha0 : a % 5 ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
  have hb0 : b % 5 ≠ 0 := fun h => hb (Int.dvd_of_emod_eq_zero h)
  have halo : 0 ≤ a % 5 := Int.emod_nonneg a (by decide)
  have hahi : a % 5 < 5 := Int.emod_lt_of_pos a (by decide)
  have hblo : 0 ≤ b % 5 := Int.emod_nonneg b (by decide)
  have hbhi : b % 5 < 5 := Int.emod_lt_of_pos b (by decide)
  rcases (by omega : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4) with h1 | h1 | h1 | h1 <;>
    rcases (by omega : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4) with h2 | h2 | h2 | h2 <;>
    (rw [h1, h2] at hmod; norm_num at hmod)

/-- **Equal-Center `25`-Adic Ramification Obstruction (`6, 12, 18, 24` Fifth Powers)**:
for any finite list `pairs` of displacement pairs `(v_{i,1}, v_{i,2})` with `¬ (5 ∣ pairs.length)`
and any common center `u : ℤ`, if `5` divides `∑_i E(u, v_{i,1}, v_{i,2})`, then `25` divides it. -/
theorem eisenstein_equal_center_ramified_twentyfive_obstruction (u : ℤ)
    (pairs : List (ℤ × ℤ)) (hlen_ndvd : ¬ ((5 : ℤ) ∣ (pairs.length : ℤ)))
    (hdvd5 : (5 : ℤ) ∣ (pairs.map (fun p => eisensteinFifthBlock u p.1 p.2)).sum) :
    (25 : ℤ) ∣ (pairs.map (fun p => eisensteinFifthBlock u p.1 p.2)).sum := by
  by_cases hu5 : (5 : ℤ) ∣ u
  · rcases hu5 with ⟨t, rfl⟩
    clear hlen_ndvd hdvd5
    induction pairs with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine dvd_add ?_ ih
      have hid := (eisenstein_six_fifth_powers_biquadratic_identity (5 * t) p.1 p.2).1
      change (25 : ℤ) ∣ (5 * t + p.1) ^ 5 + (5 * t - p.1) ^ 5 + (5 * t + p.2) ^ 5 +
        (5 * t - p.2) ^ 5 + (5 * t + p.1 + p.2) ^ 5 + (5 * t - p.1 - p.2) ^ 5
      rw [hid]
      let Q := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2
      exact ⟨750 * t ^ 5 + 200 * t ^ 3 * Q + 4 * t * Q ^ 2, by dsimp [Q]; ring⟩
  · exfalso
    have hsum_mod : (5 : ℤ) ∣
        (pairs.map (fun p => eisensteinFifthBlock u p.1 p.2)).sum - (pairs.length : ℤ) * u ^ 5 := by
      clear hlen_ndvd hdvd5
      induction pairs with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hhead : (5 : ℤ) ∣ eisensteinFifthBlock u p.1 p.2 - u ^ 5 := by
          have hid := (eisenstein_six_fifth_powers_biquadratic_identity u p.1 p.2).1
          change (5 : ℤ) ∣ ((u + p.1) ^ 5 + (u - p.1) ^ 5 + (u + p.2) ^ 5 +
            (u - p.2) ^ 5 + (u + p.1 + p.2) ^ 5 + (u - p.1 - p.2) ^ 5) - u ^ 5
          rw [hid]
          let Q := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2
          exact ⟨u ^ 5 + 8 * u ^ 3 * Q + 4 * u * Q ^ 2, by dsimp [Q]; ring⟩
        have hsplit : (eisensteinFifthBlock u p.1 p.2 +
            (tl.map (fun q => eisensteinFifthBlock u q.1 q.2)).sum) - ((tl.length : ℤ) + 1) * u ^ 5 =
            (eisensteinFifthBlock u p.1 p.2 - u ^ 5) +
            ((tl.map (fun q => eisensteinFifthBlock u q.1 q.2)).sum - (tl.length : ℤ) * u ^ 5) := by
          ring
        rw [hsplit]
        exact dvd_add hhead ih
    have h5_mul : (5 : ℤ) ∣ (pairs.length : ℤ) * u ^ 5 := by
      have := dvd_sub hdvd5 hsum_mod
      simpa using this
    have hu2_nd : ¬ ((5 : ℤ) ∣ u * u) := int_five_prime_mul_not_dvd hu5 hu5
    have hu4_nd : ¬ ((5 : ℤ) ∣ (u * u) * (u * u)) := int_five_prime_mul_not_dvd hu2_nd hu2_nd
    have hu5_nd : ¬ ((5 : ℤ) ∣ u ^ 5) := by
      have : u ^ 5 = ((u * u) * (u * u)) * u := by ring
      rw [this]
      exact int_five_prime_mul_not_dvd hu4_nd hu5
    exact int_five_prime_mul_not_dvd hlen_ndvd hu5_nd h5_mul

/-- **Varied-Center `25`-Adic Escape**:
allowing two distinct centers `(u₁, u₂)` hits all four ramified residue classes `5, 10, 15, 20 (mod 25)`. -/
theorem eisenstein_varied_center_twentyfive_escape :
    (eisensteinFifthBlock 1 2 0 + eisensteinFifthBlock 4 0 0) % 25 = 5 ∧
    (eisensteinFifthBlock 1 1 0 + eisensteinFifthBlock 4 0 0) % 25 = 10 ∧
    (eisensteinFifthBlock 3 1 0 + eisensteinFifthBlock 2 0 0) % 25 = 15 ∧
    (eisensteinFifthBlock 2 2 0 + eisensteinFifthBlock 3 0 0) % 25 = 20 := by
  decide

private def checkModElevenGrid : Bool :=
  (List.range 11).all fun u =>
    (List.range 11).all fun v₁ =>
      (List.range 11).all fun v₂ =>
        let q := (v₁ * v₁ + v₁ * v₂ + v₂ * v₂) % 11
        let e := (6 * (u ^ 5) + 40 * (u ^ 3) * q + 20 * u * q * q) % 11
        decide (e ≠ 4 ∧ e ≠ 7)

/-- **Single-Block `mod 11` Germain Obstruction**:
for all `(u, v₁, v₂) ∈ ℤ³`, `eisensteinFifthBlock u v₁ v₂ % 11 ∉ {4, 7}`. -/
theorem eisenstein_single_block_mod_eleven_obstruction (u v₁ v₂ : ℤ) :
    eisensteinFifthBlock u v₁ v₂ % 11 ≠ 4 ∧
    eisensteinFifthBlock u v₁ v₂ % 11 ≠ 7 := by
  have hgrid : checkModElevenGrid = true := by decide
  have hid := (eisenstein_six_fifth_powers_biquadratic_identity u v₁ v₂).1
  change ((u + v₁) ^ 5 + (u - v₁) ^ 5 + (u + v₂) ^ 5 + (u - v₂) ^ 5 +
      (u + v₁ + v₂) ^ 5 + (u - v₁ - v₂) ^ 5) % 11 ≠ 4 ∧
    ((u + v₁) ^ 5 + (u - v₁) ^ 5 + (u + v₂) ^ 5 + (u - v₂) ^ 5 +
      (u + v₁ + v₂) ^ 5 + (u - v₁ - v₂) ^ 5) % 11 ≠ 7
  rw [hid]
  let ru := (u % 11).toNat
  let r₁ := (v₁ % 11).toNat
  let r₂ := (v₂ % 11).toNat
  have hu_lo : 0 ≤ u % 11 := Int.emod_nonneg u (by decide)
  have hu_hi : u % 11 < 11 := Int.emod_lt_of_pos u (by decide)
  have h1_lo : 0 ≤ v₁ % 11 := Int.emod_nonneg v₁ (by decide)
  have h1_hi : v₁ % 11 < 11 := Int.emod_lt_of_pos v₁ (by decide)
  have h2_lo : 0 ≤ v₂ % 11 := Int.emod_nonneg v₂ (by decide)
  have h2_hi : v₂ % 11 < 11 := Int.emod_lt_of_pos v₂ (by decide)
  have hru_lt : ru < 11 := by dsimp [ru]; omega
  have hr1_lt : r₁ < 11 := by dsimp [r₁]; omega
  have hr2_lt : r₂ < 11 := by dsimp [r₂]; omega
  have hall_u := List.all_eq_true.mp hgrid ru (List.mem_range.mpr hru_lt)
  have hall_1 := List.all_eq_true.mp hall_u r₁ (List.mem_range.mpr hr1_lt)
  have hall_2 : (6 * (ru ^ 5) + 40 * (ru ^ 3) * ((r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11) +
      20 * ru * ((r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11) *
        ((r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11)) % 11 ≠ 4 ∧
      (6 * (ru ^ 5) + 40 * (ru ^ 3) * ((r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11) +
      20 * ru * ((r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11) *
        ((r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11)) % 11 ≠ 7 :=
    of_decide_eq_true (List.all_eq_true.mp hall_1 r₂ (List.mem_range.mpr hr2_lt))
  have hu_cast : (ru : ℤ) = u % 11 := Int.toNat_of_nonneg hu_lo
  have h1_cast : (r₁ : ℤ) = v₁ % 11 := Int.toNat_of_nonneg h1_lo
  have h2_cast : (r₂ : ℤ) = v₂ % 11 := Int.toNat_of_nonneg h2_lo
  have hq_mod : (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) % 11 =
      (((r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11 : ℕ) : ℤ) := by
    have d1 : (11 : ℤ) ∣ v₁ - r₁ := ⟨v₁ / 11, by linarith [Int.mul_ediv_add_emod v₁ 11, h1_cast]⟩
    have d2 : (11 : ℤ) ∣ v₂ - r₂ := ⟨v₂ / 11, by linarith [Int.mul_ediv_add_emod v₂ 11, h2_cast]⟩
    rcases d1 with ⟨k₁, hk₁⟩
    rcases d2 with ⟨k₂, hk₂⟩
    have hv1 : v₁ = 11 * k₁ + r₁ := by linarith
    have hv2 : v₂ = 11 * k₂ + r₂ := by linarith
    have hrew : v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 =
        ((r₁ : ℤ) ^ 2 + r₁ * r₂ + r₂ ^ 2) +
        (11 * k₁ ^ 2 + 2 * k₁ * r₁ + 11 * k₁ * k₂ + k₁ * r₂ + k₂ * r₁ + 11 * k₂ ^ 2 + 2 * k₂ * r₂) * 11 := by
      rw [hv1, hv2]; ring
    rw [hrew, Int.add_mul_emod_self_right]
    push_cast
    congr 1
    ring
  let qn := (r₁ * r₁ + r₁ * r₂ + r₂ * r₂) % 11
  have he_mod : (6 * u ^ 5 + 40 * u ^ 3 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) +
      20 * u * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) ^ 2) % 11 =
      (((6 * (ru ^ 5) + 40 * (ru ^ 3) * qn + 20 * ru * qn * qn) % 11 : ℕ) : ℤ) := by
    let Q := v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2
    have d_u : (11 : ℤ) ∣ u - ru := ⟨u / 11, by linarith [Int.mul_ediv_add_emod u 11, hu_cast]⟩
    have d_q : (11 : ℤ) ∣ Q - qn := by
      refine ⟨Q / 11, ?_⟩
      have hdm := Int.mul_ediv_add_emod Q 11
      have hqm : Q % 11 = (qn : ℤ) := hq_mod
      linarith
    rcases d_u with ⟨ku, hku⟩
    rcases d_q with ⟨kq, hkq⟩
    have hu_rep : u = 11 * ku + ru := by linarith
    have hq_rep : Q = 11 * kq + qn := by linarith
    let ke : ℤ :=
      2420 * kq ^ 2 * ku + 220 * kq ^ 2 * ru + 53240 * kq * ku ^ 3 +
      14520 * kq * ku ^ 2 * ru + 440 * kq * ku * qn + 1320 * kq * ku * ru ^ 2 +
      40 * kq * qn * ru + 40 * kq * ru ^ 3 + 87846 * ku ^ 5 + 39930 * ku ^ 4 * ru +
      4840 * ku ^ 3 * qn + 7260 * ku ^ 3 * ru ^ 2 + 1320 * ku ^ 2 * qn * ru +
      660 * ku ^ 2 * ru ^ 3 + 20 * ku * qn ^ 2 + 120 * ku * qn * ru ^ 2 + 30 * ku * ru ^ 4
    have hrew : 6 * u ^ 5 + 40 * u ^ 3 * Q + 20 * u * Q ^ 2 =
        (6 * (ru : ℤ) ^ 5 + 40 * (ru : ℤ) ^ 3 * qn + 20 * (ru : ℤ) * qn * qn) + ke * 11 := by
      dsimp [ke]
      rw [hu_rep, hq_rep]
      ring
    change (6 * u ^ 5 + 40 * u ^ 3 * Q + 20 * u * Q ^ 2) % 11 = _
    rw [hrew, Int.add_mul_emod_self_right]
    push_cast
    rfl
  rw [he_mod]
  dsimp [qn]
  exact ⟨by exact_mod_cast hall_2.1, by exact_mod_cast hall_2.2⟩

end TruthMines.WaringFifthAndHigherPowers
