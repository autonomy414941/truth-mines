-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ZetaAddition
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-! # Complex Lambert and Tate addition series

The archimedean branch of the adopted Tate-coordinate calculations:
absolute summability, Eisenstein coefficients, periodicity, and the
Roquette–Tate addition identity over the complex numbers. The coordinates
are the existing shared Tate coordinates; only the convergence and
analytic identities differ from the nonarchimedean branch. -/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix Complex
open scoped Real Topology Matrix

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

section ComplexEisenstein

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries SlashInvariantForm SlashInvariantFormClass
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

/-- Complex summability of `lambertTerm (fun n ↦ (n : ℤ) ^ k) q` for `‖q‖ < 1` and `1 ≤ k`. -/
theorem complex_summable_tateS_term {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable (lambertTerm (fun n : ℕ ↦ (n : ℤ) ^ k) q) := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℂ) ^ k * q ^ n / (1 - q ^ n)) :=
    summable_norm_pow_mul_geometric_div_one_sub k hq
  refine hbase.congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lambertTerm, zero_pow (by omega : k ≠ 0)]
  · simp [lambertTerm, hn.ne']

/-- Over `ℂ` (`‖q‖ < 1`, `1 ≤ k`), `tateS k q` agrees with the divisor-sum `q`-series
`∑' n : ℕ+, σ k n * q ^ (n : ℕ)`. -/
theorem complex_tateS_eq_tsum_sigma {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    tateS k q = ∑' n : ℕ+, (σ k n : ℂ) * q ^ (n : ℕ) := by
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma hq k]
  unfold tateS lambertSeries
  rw [← tsum_zero_pnat_eq_tsum_nat (complex_summable_tateS_term hq hk)]
  have h0 : lambertTerm (fun n : ℕ ↦ (n : ℤ) ^ k) q 0 = 0 := by simp [lambertTerm]
  rw [h0, zero_add]
  refine tsum_congr fun n ↦ ?_
  simp [lambertTerm, n.ne_zero]

/-- Over `ℂ` (`‖q‖ < 1`), `12 * tateA6 q = -(5 * tateS 3 q + 7 * tateS 5 q)`. -/
theorem complex_twelve_mul_tateA6_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (12 : ℂ) * tateA6 q = -(5 * tateS 3 q + 7 * tateS 5 q) := by
  have hs3 := complex_summable_tateS_term hq (by norm_num : 1 ≤ 3)
  have hs5 := complex_summable_tateS_term hq (by norm_num : 1 ≤ 5)
  have hterm : ∀ n : ℕ, (12 : ℂ) * lambertTerm (fun m ↦ -(tateA6Coeff m : ℤ)) q n =
      -(5 * lambertTerm (fun m ↦ (m : ℤ) ^ 3) q n +
        7 * lambertTerm (fun m ↦ (m : ℤ) ^ 5) q n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lambertTerm]
    · simp only [lambertTerm, hn.ne', ↓reduceIte, Int.cast_neg]
      have h12 : (12 : ℂ) * ((tateA6Coeff n : ℤ) : ℂ) =
          5 * (n : ℂ) ^ 3 + 7 * (n : ℂ) ^ 5 := by
        exact_mod_cast twelve_mul_tateA6Coeff n
      calc (12 : ℂ) * (-((tateA6Coeff n : ℤ) : ℂ) * q ^ n / (1 - q ^ n))
          = -(((12 : ℂ) * ((tateA6Coeff n : ℤ) : ℂ)) * q ^ n / (1 - q ^ n)) := by ring
        _ = -((5 * (n : ℂ) ^ 3 + 7 * (n : ℂ) ^ 5) * q ^ n / (1 - q ^ n)) := by rw [h12]
        _ = -(5 * (((n : ℤ) ^ 3 : ℤ) * q ^ n / (1 - q ^ n)) +
              7 * (((n : ℤ) ^ 5 : ℤ) * q ^ n / (1 - q ^ n))) := by push_cast; ring
  unfold tateA6 tateS lambertSeries
  rw [← tsum_mul_left, tsum_congr hterm, tsum_neg,
    (hs3.mul_left (5 : ℂ)).tsum_add (hs5.mul_left (7 : ℂ)), tsum_mul_left, tsum_mul_left]

/-- Identification of `E₄ τ` with `tateE4 (cexp (2 * π * I * τ))` and `-48 * tateShortA`. -/
theorem E4_eq_tateE4_and_tateShortA (τ : ℍ) :
    E₄ τ = tateE4 (cexp (2 * Real.pi * I * τ)) ∧
      tateShortA (cexp (2 * Real.pi * I * τ)) = -E₄ τ / 48 := by
  set q : ℂ := cexp (2 * Real.pi * I * τ)
  have hq : ‖q‖ < 1 := by simpa [q] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hE4 : E₄ τ = tateE4 q := by
    have hqexp := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ τ
    simp_rw [zpow_natCast] at hqexp
    have hb4 : (bernoulli 4 : ℂ) = -1 / 30 := by
      rw [show bernoulli 4 = -1 / 30 by decide +kernel]; norm_num
    rw [hqexp]
    push_cast
    rw [hb4, ← complex_tateS_eq_tsum_sigma hq (by norm_num : 1 ≤ 3)]
    unfold tateE4
    ring
  refine ⟨hE4, ?_⟩
  rw [hE4, tateShortA, tateA4_eq_neg_five_mul_tateS, tateE4]
  ring

/-- Identification of `E₆ τ` with `tateE6 (cexp (2 * π * I * τ))` and `864 * tateShortB`. -/
theorem E6_eq_tateE6_and_tateShortB (τ : ℍ) :
    E₆ τ = tateE6 (cexp (2 * Real.pi * I * τ)) ∧
      tateShortB (cexp (2 * Real.pi * I * τ)) = E₆ τ / 864 := by
  set q : ℂ := cexp (2 * Real.pi * I * τ)
  have hq : ‖q‖ < 1 := by simpa [q] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hE6 : E₆ τ = tateE6 q := by
    have hqexp := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ τ
    simp_rw [zpow_natCast] at hqexp
    have hb6 : (bernoulli 6 : ℂ) = 1 / 42 := by
      rw [show bernoulli 6 = 1 / 42 by decide +kernel]; norm_num
    rw [hqexp]
    push_cast
    rw [hb6, ← complex_tateS_eq_tsum_sigma hq (by norm_num : 1 ≤ 5)]
    unfold tateE6
    ring
  refine ⟨hE6, ?_⟩
  have h12 := complex_twelve_mul_tateA6_eq hq
  have ha6 : tateA6 q = -(5 * tateS 3 q + 7 * tateS 5 q) / 12 := by
    linear_combination (1 / 12 : ℂ) * h12
  rw [hE6, tateShortB, ha6, tateA4_eq_neg_five_mul_tateS, tateE6]
  ring

/-- When `q_r ∈ ℝ` satisfies `|q_r| < 1`, `tateS k (q_r : ℂ)` is real (`im = 0`). -/
theorem im_tateS_ofReal {q_r : ℝ} (_hq : |q_r| < 1) (k : ℕ) :
    (tateS k (q_r : ℂ)).im = 0 := by
  have hcast : tateS k (q_r : ℂ) = ((tateS k q_r : ℝ) : ℂ) := by
    unfold tateS lambertSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [lambertTerm]
    · simp [lambertTerm, hn.ne']
  rw [hcast, Complex.ofReal_im]

end ComplexEisenstein

/-! ## Section 2B: Complex Roquette–Tate Identity, Holomorphic Derivatives, and Addition Law -/

section ComplexTateUniformization

theorem complex_summable_tateZetaKernel_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateZetaKernel (q ^ (n + 1) * w)) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  have hev : ∀ᶠ n : ℕ in atTop, ‖q ^ (n + 1) * w‖ ≤ 1 / 2 := by
    filter_upwards [hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [norm_mul, norm_pow]
    exact le_of_lt hn
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (2 * ‖w‖) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    ?_
  filter_upwards [hev] with n hn
  unfold tateZetaKernel
  rw [norm_div, norm_mul, norm_pow]
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1) * w)
    rw [norm_one] at hrev; linarith
  rw [div_le_iff₀ (by linarith)]
  calc ‖q‖ ^ (n + 1) * ‖w‖ = (2 * ‖w‖ * ‖q‖ ^ (n + 1)) * (1 / 2) := by ring
    _ ≤ (2 * ‖w‖ * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - q ^ (n + 1) * w‖ :=
        mul_le_mul_of_nonneg_left hden (by positivity)

theorem complex_summable_tateXKernel_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateXKernel (q ^ (n + 1) * w)) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  have hev : ∀ᶠ n : ℕ in atTop, ‖q ^ (n + 1) * w‖ ≤ 1 / 2 := by
    filter_upwards [hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [norm_mul, norm_pow]; exact le_of_lt hn
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (4 * ‖w‖) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    ?_
  filter_upwards [hev] with n hn
  unfold tateXKernel
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have hden1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1) * w)
    rw [norm_one] at hrev; linarith
  have hden : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  calc ‖q‖ ^ (n + 1) * ‖w‖ = (4 * ‖w‖ * ‖q‖ ^ (n + 1)) * (1 / 4) := by ring
    _ ≤ (4 * ‖w‖ * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by positivity)

theorem complex_summable_tateXKernel_inv_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateXKernel (q ^ (n + 1) * w)⁻¹) := by
  simpa only [tateXKernel_inv] using complex_summable_tateXKernel_shift hq1 w

theorem complex_summable_tateYKernel_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateYKernel (q ^ (n + 1) * w)) := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
        (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  have hev : ∀ᶠ n : ℕ in atTop, ‖q ^ (n + 1) * w‖ ≤ 1 / 2 := by
    filter_upwards [hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [norm_mul, norm_pow]; exact le_of_lt hn
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (8 * ‖w‖) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    ?_
  filter_upwards [hev] with n hn
  unfold tateYKernel
  rw [norm_div, norm_pow, norm_pow]
  have hden1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1) * w)
    rw [norm_one] at hrev; linarith
  have hden : (1 / 8 : ℝ) ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 3 :=
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hden1 3
  have hnum : ‖q ^ (n + 1) * w‖ ^ 2 ≤ ‖q‖ ^ (n + 1) * ‖w‖ := by
    have hle1 : ‖q ^ (n + 1) * w‖ ≤ 1 := hn.trans (by norm_num)
    calc ‖q ^ (n + 1) * w‖ ^ 2 = ‖q ^ (n + 1) * w‖ * ‖q ^ (n + 1) * w‖ := sq _
      _ ≤ ‖q ^ (n + 1) * w‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ = ‖q‖ ^ (n + 1) * ‖w‖ := by rw [mul_one, norm_mul, norm_pow]
  rw [div_le_iff₀ (by linarith)]
  calc ‖q ^ (n + 1) * w‖ ^ 2 ≤ ‖q‖ ^ (n + 1) * ‖w‖ := hnum
    _ = (8 * ‖w‖ * ‖q‖ ^ (n + 1)) * (1 / 8) := by ring
    _ ≤ (8 * ‖w‖ * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - q ^ (n + 1) * w‖ ^ 3 :=
        mul_le_mul_of_nonneg_left hden (by positivity)

theorem complex_summable_tateYKernel_inv_shift {q : ℂ} (hq1 : ‖q‖ < 1) (w : ℂ) :
    Summable (fun n : ℕ ↦ tateYKernel (q ^ (n + 1) * w)⁻¹) := by
  have hs := (complex_summable_tateYKernel_shift hq1 w).add
    (complex_summable_tateXKernel_shift hq1 w)
  have hneg := hs.neg
  refine hneg.congr fun n ↦ ?_
  have hid := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * w)
  linear_combination -hid

theorem complex_tateShortX_zpow_mul {u q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortX (q ^ m * u) q = tateShortX u q := by
  simp only [tateShortX, tateX,
    bilateralTateSum_zpow_mul hq0 (complex_summable_tateXKernel_shift hq1)
      (complex_summable_tateXKernel_inv_shift hq1) m]

theorem complex_tateShortY_zpow_mul {u q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    tateShortY (q ^ m * u) q = tateShortY u q := by
  simp only [tateShortY, tateY, tateX,
    bilateralTateSum_zpow_mul hq0 (complex_summable_tateYKernel_shift hq1)
      (complex_summable_tateYKernel_inv_shift hq1) m,
    bilateralTateSum_zpow_mul hq0 (complex_summable_tateXKernel_shift hq1)
      (complex_summable_tateXKernel_inv_shift hq1) m]

theorem complex_tateShortY_inv {u q : ℂ} (hq1 : ‖q‖ < 1) :
    tateShortY u⁻¹ q = -tateShortY u q := by
  have hsum : (tateY u⁻¹ q) + (tateY u q) + (tateX u q) = 0 := by
    unfold tateY tateX bilateralTateSum
    rw [inv_inv]
    have hs1 := (complex_summable_tateYKernel_shift hq1 u⁻¹).add
      (complex_summable_tateYKernel_inv_shift hq1 u)
    have hs2 := (complex_summable_tateYKernel_shift hq1 u).add
      (complex_summable_tateYKernel_inv_shift hq1 u⁻¹)
    have hs3 := (complex_summable_tateXKernel_shift hq1 u).add
      (complex_summable_tateXKernel_inv_shift hq1 u⁻¹)
    have htsum : (∑' n : ℕ, (tateYKernel (q ^ (n + 1) * u⁻¹) + tateYKernel (q ^ (n + 1) * u)⁻¹)) +
        (∑' n : ℕ, (tateYKernel (q ^ (n + 1) * u) + tateYKernel (q ^ (n + 1) * u⁻¹)⁻¹)) +
        (∑' n : ℕ, (tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹)⁻¹)) = 0 := by
      rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
      convert tsum_zero with n
      have hv := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * u)
      have hw := tateYKernel_inv_add_tateYKernel_add_tateXKernel (q ^ (n + 1) * u⁻¹)
      rw [tateXKernel_inv]
      linear_combination hv + hw
    have hlead := tateYKernel_inv_add_tateYKernel_add_tateXKernel u
    linear_combination hlead + htsum
  unfold tateShortY
  rw [tateX_inv]
  linear_combination hsum

theorem complex_tateZeta_inv {u q : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    tateZeta u⁻¹ q = -tateZeta u q := by
  unfold tateZeta
  rw [inv_inv]
  have htsum : (∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u⁻¹) -
      tateZetaKernel (q ^ (n + 1) * u))) =
      -(∑' n : ℕ, (tateZetaKernel (q ^ (n + 1) * u) -
        tateZetaKernel (q ^ (n + 1) * u⁻¹))) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ by ring
  rw [htsum]
  have hlead := tateZetaKernel_add_inv hu0 hu1
  linear_combination hlead

theorem complex_tendsto_tateZetaPartial {u q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaPartial N u q) atTop (𝓝 (tateZeta u q)) := by
  unfold tateZetaPartial tateZeta
  have hs := ((complex_summable_tateZetaKernel_shift hq1 u).sub
    (complex_summable_tateZetaKernel_shift hq1 u⁻¹)).hasSum
  exact tendsto_const_nhds.add hs.tendsto_sum_nat

theorem complex_tendsto_tateXPartial {u q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateXPartial N u q - 2 * tateS 1 q + 1 / 12) atTop
      (𝓝 (tateShortX u q)) := by
  unfold tateXPartial tateShortX
  rw [tateX_eq_series]
  have hs := ((complex_summable_tateXKernel_shift hq1 u).add
    (complex_summable_tateXKernel_shift hq1 u⁻¹)).hasSum
  exact ((tendsto_const_nhds.add hs.tendsto_sum_nat).sub tendsto_const_nhds).add tendsto_const_nhds

theorem complex_tendsto_tateS1Triangular {q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateS1Triangular N q) atTop (𝓝 (tateS 1 q)) := by
  have hs_lam := complex_summable_tateS_term hq1 (by norm_num : 1 ≤ 1)
  have hmain : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℂ) * tateZetaKernel (q ^ (i + 1)))
      atTop (𝓝 (tateS 1 q)) := by
    unfold tateS lambertSeries
    have hs1 : Summable (fun i : ℕ ↦ lambertTerm (fun n ↦ (n : ℤ) ^ 1) q (i + 1)) :=
      (summable_nat_add_iff 1).mpr hs_lam
    have hshift : (∑' n : ℕ, lambertTerm (fun n ↦ (n : ℤ) ^ 1) q n) =
        ∑' i : ℕ, ((i + 1 : ℕ) : ℂ) * tateZetaKernel (q ^ (i + 1)) := by
      rw [← hs_lam.sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, lambertTerm, ↓reduceIte, zero_add]
      refine tsum_congr fun i ↦ ?_
      simp [tateZetaKernel, mul_div_assoc]
    rw [hshift]
    have hs' : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℂ) * tateZetaKernel (q ^ (i + 1))) :=
      hs1.congr fun i ↦ by simp [lambertTerm, tateZetaKernel, mul_div_assoc]
    exact hs'.hasSum.tendsto_sum_nat
  have hrem : Tendsto
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
        ((N - i : ℕ) : ℂ) * tateZetaKernel (q ^ (N + 1 + i))) atTop (𝓝 0) := by
    set c_den : ℝ := 1 - ‖q‖
    have hc_pos : 0 < c_den := sub_pos.mpr hq1
    have hlim0 : Tendsto (fun N : ℕ ↦ (c_den⁻¹) * ((N : ℝ) ^ 2 * ‖q‖ ^ N)) atTop (𝓝 0) := by
      have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hq1
      have ht := hs.tendsto_atTop_zero
      simpa only [mul_zero, norm_mul, norm_pow, Complex.norm_natCast] using
        ht.const_mul (c_den⁻¹)
    refine squeeze_zero_norm (fun N ↦ ?_) hlim0
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range N,
        ‖((N - i : ℕ) : ℂ) * tateZetaKernel (q ^ (N + 1 + i))‖ ≤
          c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N) := by
      intro i hi
      have hlt : i < N := Finset.mem_range.mp hi
      unfold tateZetaKernel
      rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
      have hden_ge : c_den ≤ ‖(1 : ℂ) - q ^ (N + 1 + i)‖ := by
        have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (N + 1 + i))
        have hpow_le : ‖q ^ (N + 1 + i)‖ ≤ ‖q‖ := by
          rw [norm_pow]
          simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega : 1 ≤ N + 1 + i)
        rw [norm_one] at hrev; dsimp [c_den]; linarith
      have h1 : ‖q‖ ^ (N + 1 + i) / ‖(1 : ℂ) - q ^ (N + 1 + i)‖ ≤ c_den⁻¹ * ‖q‖ ^ N := by
        rw [div_le_iff₀ (lt_of_lt_of_le hc_pos hden_ge)]
        have hp : ‖q‖ ^ (N + 1 + i) ≤ ‖q‖ ^ N :=
          pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
        calc ‖q‖ ^ (N + 1 + i) ≤ ‖q‖ ^ N := hp
          _ = (c_den⁻¹ * ‖q‖ ^ N) * c_den := by field_simp [hc_pos.ne']
          _ ≤ (c_den⁻¹ * ‖q‖ ^ N) * ‖(1 : ℂ) - q ^ (N + 1 + i)‖ :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have hni : ((N - i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N i
      calc ((N - i : ℕ) : ℝ) * (‖q‖ ^ (N + 1 + i) / ‖(1 : ℂ) - q ^ (N + 1 + i)‖)
          ≤ (N : ℝ) * (c_den⁻¹ * ‖q‖ ^ N) :=
            mul_le_mul hni h1 (by positivity) (Nat.cast_nonneg N)
        _ = c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N) := by ring
    calc ∑ i ∈ Finset.range N, ‖((N - i : ℕ) : ℂ) * tateZetaKernel (q ^ (N + 1 + i))‖
        ≤ ∑ _i ∈ Finset.range N, c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (c_den⁻¹ * ((N : ℝ) * ‖q‖ ^ N)) := by simp
      _ = c_den⁻¹ * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by ring
  simpa only [tateS1Triangular, Finset.sum_add_distrib, add_zero] using hmain.add hrem

theorem complex_eventually_norm_tateZetaKernel_shift_le {w q : ℂ} (hq1 : ‖q‖ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖tateZetaKernel (q ^ n * w)‖ ≤ C * ‖q‖ ^ n := by
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖q‖ ^ n * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).mul_const ‖w‖
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (hpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let B : ℝ := (Finset.range (K₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k ↦ if ‖q‖ = 0 then (1 : ℝ) else ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1))
  let C : ℝ := max (max 1 (2 * ‖w‖)) B
  refine ⟨C, (le_max_left 1 _).trans (le_max_left _ _), fun n hn ↦ ?_⟩
  by_cases hge : K₀ ≤ n
  · have hlt_half : ‖q ^ n * w‖ < 1 / 2 := by rw [norm_mul, norm_pow]; exact hK₀ n hge
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - q ^ n * w‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ n * w)
      rw [norm_one] at hrev; linarith
    unfold tateZetaKernel
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
    have h2w : 2 * ‖w‖ ≤ C := (le_max_right 1 _).trans (le_max_left _ _)
    calc ‖q‖ ^ n * ‖w‖ = (2 * ‖w‖) * ‖q‖ ^ n * (1 / 2) := by ring
      _ ≤ C * ‖q‖ ^ n * ‖(1 : ℂ) - q ^ n * w‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2w (pow_nonneg (norm_nonneg q) n)) hden
            (by norm_num) (mul_nonneg (zero_le_one.trans ((le_max_left 1 _).trans (le_max_left _ _)))
              (pow_nonneg (norm_nonneg q) n))
  · by_cases hq0 : ‖q‖ = 0
    · have hqn : q ^ n = 0 := norm_eq_zero.mp (by rw [norm_pow, hq0, zero_pow (by omega)])
      have hC0 : 0 ≤ C := zero_le_one.trans ((le_max_left 1 _).trans (le_max_left _ _))
      simp [hqn, tateZetaKernel, mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n)]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (by omega)
      have hpos : 0 < ‖q‖ ^ (k + 1) := pow_pos (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)) _
      have hle_B : ‖tateZetaKernel (q ^ (k + 1) * w)‖ / ‖q‖ ^ (k + 1) ≤ B := by
        dsimp only [B]
        have hs := Finset.le_sup'
          (f := fun j ↦ if ‖q‖ = 0 then (1 : ℝ) else
            ‖tateZetaKernel (q ^ (j + 1) * w)‖ / ‖q‖ ^ (j + 1)) hk
        simpa [hq0] using hs
      exact (div_le_iff₀ hpos).mp (hle_B.trans (le_max_right _ _))

theorem complex_tendsto_tateZetaSelfRem_zero {u q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaSelfRem N u q) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨C₂, _, hb₂⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  obtain ⟨C₀, _, hb₀⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := 1) hq1
  let C : ℝ := max (max C₁ C₂) C₀
  have hC1 : 1 ≤ C := hC₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hlim0 : Tendsto (fun N : ℕ ↦ (8 * C ^ 2) * ((N : ℝ) ^ 2 * ‖q‖ ^ N)) atTop (𝓝 0) := by
    have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hq1
    simpa only [mul_zero, norm_mul, norm_pow, Complex.norm_natCast] using
      hs.tendsto_atTop_zero.const_mul (8 * C ^ 2)
  refine squeeze_zero_norm (fun N ↦ ?_) hlim0
  unfold tateZetaSelfRem
  rw [norm_mul, norm_neg, Complex.norm_two]
  have hsum_le : ‖∑ i ∈ Finset.range N,
      (tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
        ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
      4 * C ^ 2 * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_i : ∀ i ∈ Finset.range N,
        ‖(tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)) *
          ∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
        4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by
      intro i hi
      have hlt : i < N := Finset.mem_range.mp hi
      rw [norm_mul]
      have hp : ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ ≤
          2 * C * ‖q‖ ^ (i + 1) := by
        have h1 : ‖tateZetaKernel (q ^ (i + 1) * u)‖ ≤ C * ‖q‖ ^ (i + 1) :=
          (hb₁ (i + 1) (by omega)).trans
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              (pow_nonneg (norm_nonneg q) _))
        have h2 : ‖tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ ≤ C * ‖q‖ ^ (i + 1) :=
          (hb₂ (i + 1) (by omega)).trans
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
              (pow_nonneg (norm_nonneg q) _))
        linarith [norm_add_le (tateZetaKernel (q ^ (i + 1) * u))
          (tateZetaKernel (q ^ (i + 1) * u⁻¹))]
      have hinner : ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖ ≤
          (2 * (N : ℝ)) * (C * ‖q‖ ^ (N - i)) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm_j : ∀ j ∈ Finset.range (2 * (i + 1)),
            ‖tateZetaKernel (q ^ (N - i + j))‖ ≤ C * ‖q‖ ^ (N - i) := by
          intro j _
          have hj1 : ‖tateZetaKernel (q ^ (N - i + j) * 1)‖ ≤ C * ‖q‖ ^ (N - i + j) :=
            (hb₀ (N - i + j) (by omega)).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg q) _))
          rw [mul_one] at hj1
          exact hj1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)) hC0)
        calc ∑ j ∈ Finset.range (2 * (i + 1)), ‖tateZetaKernel (q ^ (N - i + j))‖
            ≤ ∑ _j ∈ Finset.range (2 * (i + 1)), C * ‖q‖ ^ (N - i) := Finset.sum_le_sum hterm_j
          _ = ((2 * (i + 1) : ℕ) : ℝ) * (C * ‖q‖ ^ (N - i)) := by simp
          _ ≤ (2 * (N : ℝ)) * (C * ‖q‖ ^ (N - i)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
              exact_mod_cast (by omega : 2 * (i + 1) ≤ 2 * N)
      have hpow_prod : ‖q‖ ^ (i + 1) * ‖q‖ ^ (N - i) ≤ ‖q‖ ^ N := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
      calc ‖tateZetaKernel (q ^ (i + 1) * u) + tateZetaKernel (q ^ (i + 1) * u⁻¹)‖ *
              ‖∑ j ∈ Finset.range (2 * (i + 1)), tateZetaKernel (q ^ (N - i + j))‖
          ≤ (2 * C * ‖q‖ ^ (i + 1)) * ((2 * (N : ℝ)) * (C * ‖q‖ ^ (N - i))) :=
            mul_le_mul hp hinner (norm_nonneg _) (by positivity)
        _ = 4 * C ^ 2 * (N : ℝ) * (‖q‖ ^ (i + 1) * ‖q‖ ^ (N - i)) := by ring
        _ ≤ 4 * C ^ 2 * (N : ℝ) * ‖q‖ ^ N :=
            mul_le_mul_of_nonneg_left hpow_prod (by positivity)
        _ = 4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by ring
    calc ∑ i ∈ Finset.range N, _
        ≤ ∑ _i ∈ Finset.range N, 4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := Finset.sum_le_sum hterm_i
      _ = (N : ℝ) * (4 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N)) := by simp
      _ = 4 * C ^ 2 * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by ring
  linarith

theorem complex_tendsto_tateZetaCrossRem_zero {u₁ u₂ u₃ q : ℂ} (hq1 : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₁) hq1
  obtain ⟨C₁', _, hb₁'⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₁⁻¹) hq1
  obtain ⟨C₂, _, hb₂⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₂) hq1
  obtain ⟨C₂', _, hb₂'⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₂⁻¹) hq1
  obtain ⟨C₃, _, hb₃⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₃) hq1
  obtain ⟨C₃', _, hb₃'⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u₃⁻¹) hq1
  let C : ℝ := max (max (max C₁ C₁') (max C₂ C₂')) (max C₃ C₃')
  have hC1 : 1 ≤ C := hC₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hlim0 : Tendsto (fun N : ℕ ↦ (6 * C ^ 2) * ((N : ℝ) ^ 2 * ‖q‖ ^ N)) atTop (𝓝 0) := by
    have hs := summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) 2 hq1
    simpa only [mul_zero, norm_mul, norm_pow, Complex.norm_natCast] using
      hs.tendsto_atTop_zero.const_mul (6 * C ^ 2)
  refine squeeze_zero_norm (fun N ↦ ?_) hlim0
  unfold tateZetaCrossRem
  refine (norm_sum_le _ _).trans ?_
  have hterm_i : ∀ i ∈ Finset.range N,
      ‖∑ j ∈ Finset.range (i + 1),
        tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q‖ ≤
      6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by
    intro i hi
    have hlt : i < N := Finset.mem_range.mp hi
    refine (norm_sum_le _ _).trans ?_
    have hterm_j : ∀ j ∈ Finset.range (i + 1),
        ‖tateZetaCrossPair (i + 1) (N - i + j) u₁ u₂ u₃ q‖ ≤ 6 * C ^ 2 * ‖q‖ ^ N := by
      intro j _
      set a := i + 1
      set b := N - i + j
      have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by omega
      have hab : N ≤ a + b := by omega
      have hpair : ∀ {w₁ w₂ : ℂ},
          ‖tateZetaKernel (q ^ a * w₁)‖ ≤ C * ‖q‖ ^ a →
          ‖tateZetaKernel (q ^ b * w₂)‖ ≤ C * ‖q‖ ^ b →
          ‖tateZetaKernel (q ^ a * w₁) * tateZetaKernel (q ^ b * w₂)‖ ≤ C ^ 2 * ‖q‖ ^ N := by
        intro w₁ w₂ h₁ h₂
        rw [norm_mul]
        calc ‖tateZetaKernel (q ^ a * w₁)‖ * ‖tateZetaKernel (q ^ b * w₂)‖
            ≤ (C * ‖q‖ ^ a) * (C * ‖q‖ ^ b) :=
              mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC0 (pow_nonneg (norm_nonneg q) _))
          _ = C ^ 2 * ‖q‖ ^ (a + b) := by rw [pow_add]; ring
          _ ≤ C ^ 2 * ‖q‖ ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le hab)
                (sq_nonneg C)
      have hleC : ∀ {x : ℝ}, x ≤ C → ∀ {r : ℝ}, 0 ≤ r → x * r ≤ C * r :=
        fun {_} hx {_} hr ↦ mul_le_mul_of_nonneg_right hx hr
      have hqa0 : 0 ≤ ‖q‖ ^ a := pow_nonneg (norm_nonneg q) a
      have hqb0 : 0 ≤ ‖q‖ ^ b := pow_nonneg (norm_nonneg q) b
      have t1 := hpair ((hb₁ a ha).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
        ((hb₂ b hb).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
      have t2 := hpair ((hb₁' a ha).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqa0))
        ((hb₂' b hb).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqb0))
      have t3 := hpair ((hb₂ a ha).trans (hleC ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
        ((hb₃ b hb).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqb0))
      have t4 := hpair ((hb₂' a ha).trans (hleC ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hqa0))
        ((hb₃' b hb).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqb0))
      have t5 := hpair ((hb₃ a ha).trans (hleC ((le_max_left _ _).trans (le_max_right _ _)) hqa0))
        ((hb₁ b hb).trans (hleC ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
      have t6 := hpair ((hb₃' a ha).trans (hleC ((le_max_right _ _).trans (le_max_right _ _)) hqa0))
        ((hb₁' b hb).trans (hleC ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hqb0))
      unfold tateZetaCrossPair
      have na1 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
          tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃) +
          tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹) +
          tateZetaKernel (q ^ a * u₃) * tateZetaKernel (q ^ b * u₁))
        (tateZetaKernel (q ^ a * u₃⁻¹) * tateZetaKernel (q ^ b * u₁⁻¹))
      have na2 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
          tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃) +
          tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹))
        (tateZetaKernel (q ^ a * u₃) * tateZetaKernel (q ^ b * u₁))
      have na3 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹) +
          tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃))
        (tateZetaKernel (q ^ a * u₂⁻¹) * tateZetaKernel (q ^ b * u₃⁻¹))
      have na4 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂) +
          tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹))
        (tateZetaKernel (q ^ a * u₂) * tateZetaKernel (q ^ b * u₃))
      have na5 := norm_add_le
        (tateZetaKernel (q ^ a * u₁) * tateZetaKernel (q ^ b * u₂))
        (tateZetaKernel (q ^ a * u₁⁻¹) * tateZetaKernel (q ^ b * u₂⁻¹))
      linarith
    calc ∑ j ∈ Finset.range (i + 1), _
        ≤ ∑ _j ∈ Finset.range (i + 1), 6 * C ^ 2 * ‖q‖ ^ N := Finset.sum_le_sum hterm_j
      _ = ((i + 1 : ℕ) : ℝ) * (6 * C ^ 2 * ‖q‖ ^ N) := by simp
      _ ≤ (N : ℝ) * (6 * C ^ 2 * ‖q‖ ^ N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : i + 1 ≤ N)
      _ = 6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := by ring
  calc ∑ i ∈ Finset.range N, _
      ≤ ∑ _i ∈ Finset.range N, 6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N) := Finset.sum_le_sum hterm_i
    _ = (N : ℝ) * (6 * C ^ 2 * ((N : ℝ) * ‖q‖ ^ N)) := by simp
    _ = (6 * C ^ 2) * ((N : ℝ) ^ 2 * ‖q‖ ^ N) := by ring

/-- **Complex Roquette–Tate Quasi-Period Quadratic Identity**:
For `0 < ‖q‖ < 1` in `ℂ` and any `u₁, u₂, u₃ ∈ ℂˣ \ q^ℤ` with `u₁ * u₂ * u₃ = 1`,
`(tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q)² = tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q`. -/
theorem complex_tateZeta_sum_three_sq {u₁ u₂ u₃ q : ℂ} (hprod : u₁ * u₂ * u₃ = 1)
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₃ : ∀ m : ℤ, q ^ m * u₃ ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hq_pow1 : ∀ d : ℕ, 1 ≤ d → q ^ d ≠ 1 := by
    intro d hd h1
    have hn : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [h1, norm_one] at hn; exact lt_irrefl 1 hn
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2)
      atTop (𝓝 ((tateZeta u₁ q + tateZeta u₂ q + tateZeta u₃ q) ^ 2)) :=
    (((complex_tendsto_tateZetaPartial hq1).add (complex_tendsto_tateZetaPartial hq1)).add
      (complex_tendsto_tateZetaPartial hq1)).pow 2
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦
        ((tateXPartial N u₁ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₂ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₃ q - 2 * tateS 1 q + 1 / 12)) +
        (6 * tateS 1 q - 6 * tateS1Triangular N q) +
        (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q))
      atTop (𝓝 (tateShortX u₁ q + tateShortX u₂ q + tateShortX u₃ q)) := by
    have hx := ((complex_tendsto_tateXPartial (u := u₁) hq1).add
      (complex_tendsto_tateXPartial (u := u₂) hq1)).add
      (complex_tendsto_tateXPartial (u := u₃) hq1)
    have hs : Tendsto (fun N : ℕ ↦ 6 * tateS 1 q - 6 * tateS1Triangular N q) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := 6 * tateS 1 q)).sub
          ((complex_tendsto_tateS1Triangular hq1).const_mul (6 : ℂ))
    have hr : Tendsto (fun N : ℕ ↦
        tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
      have h12 := (complex_tendsto_tateZetaSelfRem_zero (u := u₁) hq1).add
        (complex_tendsto_tateZetaSelfRem_zero (u := u₂) hq1)
      have h123 := h12.add (complex_tendsto_tateZetaSelfRem_zero (u := u₃) hq1)
      have hc2 : Tendsto (fun N : ℕ ↦ 2 * tateZetaCrossRem N u₁ u₂ u₃ q) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (complex_tendsto_tateZetaCrossRem_zero (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) hq1).const_mul 2
      simpa only [add_zero] using h123.add hc2
    simpa only [add_zero] using (hx.add hs).add hr
  have heq : (fun N : ℕ ↦
      (tateZetaPartial N u₁ q + tateZetaPartial N u₂ q + tateZetaPartial N u₃ q) ^ 2) =
      (fun N : ℕ ↦
        ((tateXPartial N u₁ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₂ q - 2 * tateS 1 q + 1 / 12) +
          (tateXPartial N u₃ q - 2 * tateS 1 q + 1 / 12)) +
        (6 * tateS 1 q - 6 * tateS1Triangular N q) +
        (tateZetaSelfRem N u₁ q + tateZetaSelfRem N u₂ q + tateZetaSelfRem N u₃ q +
          2 * tateZetaCrossRem N u₁ u₂ u₃ q)) := by
    ext N
    rw [tateZetaPartial_sum_three_sq hprod hq_ne0 hq_pow1 hu₁ hu₂ hu₃ N]
    ring
  rw [heq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Two-variable form `(Z(u₁) + Z(u₂) - Z(u₁ u₂))² = x_s(u₁) + x_s(u₂) + x_s(u₁ u₂)` over `ℂ`. -/
theorem complex_tateZeta_add_sub_sq {u₁ u₂ q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q) ^ 2 =
      tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q := by
  have h12_ne0 : u₁ * u₂ ≠ 0 := mul_ne_zero hu₁0 hu₂0
  have h12_ne1 : u₁ * u₂ ≠ 1 := by simpa using hu₁₂ 0
  have hu₃ : ∀ m : ℤ, q ^ m * (u₁ * u₂)⁻¹ ≠ 1 := by
    intro m hm
    apply hu₁₂ (-m)
    rw [_root_.zpow_neg]
    have h1 : q ^ m = u₁ * u₂ := (mul_inv_eq_one₀ h12_ne0).mp hm
    rw [h1, inv_mul_cancel₀ h12_ne0]
  have hprod : u₁ * u₂ * (u₁ * u₂)⁻¹ = 1 := mul_inv_cancel₀ h12_ne0
  have hmain := complex_tateZeta_sum_three_sq hprod hq0 hq1 hu₁ hu₂ hu₃
  rw [complex_tateZeta_inv h12_ne0 h12_ne1, tateShortX_inv] at hmain
  simpa only [sub_eq_add_neg] using hmain

end ComplexTateUniformization

end TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

end
