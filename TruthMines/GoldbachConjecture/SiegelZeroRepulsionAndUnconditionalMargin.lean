/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.ExceptionalLocalGroupingAndPhysicalPositivity

/-!
# Siegel-Zero Uniqueness & Simplicity, Log-Free Residue-Shifted Beta-Kernel Dominance, Sharp Universal Totient Lower Bounds, and Unconditional Cutoff-Dominated Dyadic Failure Bounds

This twenty-fifth module of the `GoldbachConjecture` flagship campaign continues Phase 15 by
establishing four unconditional pillars for the exceptional-character major-arc margin:

1. **Uniqueness, Realness, and Simplicity of Any Siegel Zero of `L(s, χ)` (`Section 1`)**:
   - `siegelZero_unique_real_and_simple_of_quadratic`:
     applies `two_zeros_repulsion_on_ball` to the entire two-factor product
     `G(z) = riemannZeta₁ z * DirichletCharacter.LFunction χ z` around
     `s₀ = 1 + (1 / 10^6) / (1 + log(12 r))^3` with the ramification-free Euler-product lower bound
     `1 ≤ ‖ζ(1 + δ) L(1 + δ, χ)‖` (`one_le_norm_riemannZeta_mul_LFunction_of_quadratic`) to prove
     that in the closed disk `closedBall (1 : ℂ) ((1 / 10^6) / (1 + log(12 r))^3)`:
     - **Uniqueness**: at most one zero `ρ` of `L(s, χ)` can exist (`L(ρ₁, χ) = 0 → L(ρ₂, χ) = 0 → ρ₁ = ρ₂`),
     - **Strict realness**: any zero `ρ` in that disk satisfies `ρ.im = 0` and `ρ.re < 1`
       (via `LFunction_conj_of_quadratic` + uniqueness), and
     - **Simplicity**: `deriv (DirichletCharacter.LFunction χ) ρ ≠ 0` (eliminating higher-order
       residues `(x^β log^k x)` when shifting `-L'/L(s, χ)` across `s = β`).
2. **Log-Free Residue-Shifted Siegel Power Wave `betaExpSum` and Grouped Beta-Kernel Positivity
   (`Section 2`)**:
   - `betaExpSum` & `norm_betaExpSum_le`:
     summation by parts on the positive decreasing sequence `n ↦ n^{β - 1}` (`0 < β ≤ 1`) proves
     `‖betaExpSum M X β k‖ ≤ M / (2 |k|)` for `1 ≤ |k|`, `2 |k| ≤ M` — **completely free of
     `log X`** (contrasting Parseval's `(15/8) X log X`).
   - `sum_rpow_beta_sub_one_conv_le` & `abs_betaArchimedeanKernel_le`:
     proves the physical-space beta-convolution bound
     `0 ≤ ∑_{n = 1}^{N - 1} n^{β - 1} (N - n)^{β - 1} ≤ (N - 1)^β < N - 1` (`0 < β < 1`, `2 ≤ N`)
     via `(n - 1)(N - 1 - n) ≥ 0 ⟹ N - 1 ≤ n(N - n)`, and deduces
     `|betaArchimedeanKernel M X H N β| ≤ (N - 1)^β + M / (2 H)` for all `N ∈ Icc 2 X`.
   - `grouped_principal_beta_margin_ge`:
     combines `abs_exceptionalDiagLocalFactor_two_mul_le_of_squarefree`, `archimedeanKernelIntegral_ge`,
     and `abs_betaArchimedeanKernel_le` on the factorial grid `M = 2 Q₀ X, H = 4 Q_* Q₀` to prove
     the grouped principal-vs-Siegel net margin lower bound
     `truncatedSingularSeries r (2 * m) * ((2 * m - 1) - (2 * m - 1)^β - X / (2 Q_*))` across
     **all** even targets `2 * m` (whether `r ∣ 2 * m` or `¬ r ∣ 2 * m`).
3. **Sharp Universal Totient Lower Bound & Unconditional Cutoff-Dominated Dyadic Failure Bound
   (`Section 3`)**:
   - `two_div_twenty_seven_mul_cube_le_totient_pow_four`,
     `abs_exceptionalCrossLocalFactor_le_four_div_sqrt`,
     `abs_coprimeCutoffSingularSeries_le_four_mul_sqrt_div`, &
     `groupedThreeTerms_ge_third_X_of_lt_conductor`:
     proves `(2 / 27 : ℝ) * (r : ℝ) ^ 3 ≤ (r.totient : ℝ) ^ 4` for **every** `r ≥ 1` (squarefree or
     not, with exact equality at `r = 6`), deduces `|exceptionalCrossLocalFactor χ_exc N| ≤ 4 / √r`
     and `|coprimeCutoffSingularSeries Q_* r N| ≤ 4 * √(Q_* / r)` (so the total cross weight decays
     as `32 * √Q_* / r`), and proves `(X : ℝ) / 3 ≤ groupedThreeTerms` on `dyadicGoldbachFailures X`
     whenever `Q_* < r`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Metric
open scoped Classical BigOperators

/-! ## 1. Uniqueness, Realness, and Simplicity of Any Siegel Zero of `L(s, χ)` -/

/-- If `G(z) = A(z) * B(z)` with entire `A, B`, `B ρ₁ = 0`, and either `B ρ₂ = 0` (`ρ₂ ≠ ρ₁`) or
`deriv B ρ₁ = 0` (`ρ₂ = ρ₁`), then `G ρ₁ = 0` and `dslope G ρ₁ ρ₂ = 0`. -/
private lemma dslope_zero_of_right_factor_two_zeros {A B : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    {ρ₁ ρ₂ : ℂ} (hB₁ : B ρ₁ = 0)
    (h₂ : (ρ₂ ≠ ρ₁ ∧ B ρ₂ = 0) ∨ (ρ₂ = ρ₁ ∧ deriv B ρ₁ = 0)) :
    (fun z => A z * B z) ρ₁ = 0 ∧ dslope (fun z => A z * B z) ρ₁ ρ₂ = 0 := by
  refine ⟨by simp [hB₁], ?_⟩
  rcases h₂ with ⟨hne, hB₂⟩ | ⟨heq, hdB₁⟩
  · rw [dslope_of_ne _ hne, slope_def_field]
    simp [hB₁, hB₂]
  · subst heq
    rw [dslope_same]
    have hd : deriv (fun z => A z * B z) ρ₂ = deriv A ρ₂ * B ρ₂ + A ρ₂ * deriv B ρ₂ :=
      deriv_fun_mul (hA ρ₂) (hB ρ₂)
    rw [hd, hB₁, hdB₁]
    ring

/-- Core two-zero / double-zero impossibility in `closedBall (1 : ℂ) δ` for a single nontrivial
quadratic `L(s, χ)`: there cannot exist `ρ₁, ρ₂ ∈ closedBall (1 : ℂ) δ`
(`δ = (1 / 10^6) / (1 + log(12 r))^3`) with `L(ρ₁, χ) = 0` and either `ρ₂ ≠ ρ₁ ∧ L(ρ₂, χ) = 0`
or `ρ₂ = ρ₁ ∧ deriv (LFunction χ) ρ₁ = 0`. -/
private lemma not_two_or_double_zero_in_siegel_disk {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1)
    {ρ₁ ρ₂ : ℂ}
    (hρ₁ : ρ₁ ∈ closedBall (1 : ℂ)
      ((1 / (10 ^ 6 : ℝ)) / (1 + Real.log ((12 * r : ℕ) : ℝ)) ^ 3))
    (hρ₂ : ρ₂ ∈ closedBall (1 : ℂ)
      ((1 / (10 ^ 6 : ℝ)) / (1 + Real.log ((12 * r : ℕ) : ℝ)) ^ 3))
    (hz₁ : DirichletCharacter.LFunction χ ρ₁ = 0)
    (h₂ : (ρ₂ ≠ ρ₁ ∧ DirichletCharacter.LFunction χ ρ₂ = 0) ∨
      (ρ₂ = ρ₁ ∧ deriv (DirichletCharacter.LFunction χ) ρ₁ = 0)) :
    False := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  set ℒ_r : ℝ := 1 + Real.log ((12 * r : ℕ) : ℝ)
  have h12r : 12 ≤ 12 * r := by omega
  have hℒr_ge2 : 2 ≤ ℒ_r := by
    have he : Real.exp 1 ≤ ((12 * r : ℕ) : ℝ) := by
      have h12 : (12 : ℝ) ≤ ((12 * r : ℕ) : ℝ) := Nat.cast_le.mpr h12r
      linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hl; dsimp [ℒ_r]; linarith
  have hℒr_pos : 0 < ℒ_r := by linarith
  set δ : ℝ := (1 / (10 ^ 6 : ℝ)) / ℒ_r ^ 3
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set R : ℝ := 1 / (2 * ℒ_r)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set s₀ : ℂ := 1 + (δ : ℂ)
  let G : ℂ → ℂ := fun z => riemannZeta₁ z * DirichletCharacter.LFunction χ z
  have hG_diff : Differentiable ℂ G :=
    differentiable_riemannZeta₁.mul (DirichletCharacter.differentiable_LFunction hχ)
  obtain ⟨hG0₁, hdslope0⟩ := dslope_zero_of_right_factor_two_zeros
    differentiable_riemannZeta₁ (DirichletCharacter.differentiable_LFunction hχ) hz₁ h₂
  have h2δ_le_R4 : 2 * δ ≤ R / 4 := by
    have h1 : 2 * δ = (2 / (10 ^ 6 : ℝ)) / ℒ_r ^ 3 := by dsimp [δ]; ring
    have h2 : R / 4 = 1 / (8 * ℒ_r) := by dsimp [R]; field_simp [hℒr_pos.ne']; ring
    rw [h1, h2, div_le_div_iff₀ (pow_pos hℒr_pos 3) (by positivity)]
    have hsq : 4 ≤ ℒ_r ^ 2 := by nlinarith
    have hcube : ℒ_r ^ 3 = ℒ_r * ℒ_r ^ 2 := by ring
    rw [hcube]; nlinarith
  have hdist_s₀ : ∀ ρ : ℂ, ρ ∈ closedBall (1 : ℂ) δ → ‖ρ - s₀‖ ≤ 2 * δ := by
    intro ρ hρ
    rw [mem_closedBall, dist_eq_norm] at hρ
    have hsub : ρ - s₀ = (ρ - 1) - (δ : ℂ) := by dsimp [s₀]; ring
    rw [hsub]
    calc
      ‖(ρ - 1) - (δ : ℂ)‖ ≤ ‖ρ - 1‖ + ‖(δ : ℂ)‖ := norm_sub_le _ _
      _ ≤ δ + δ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; linarith
      _ = 2 * δ := by ring
  have hd₁ : ‖ρ₁ - s₀‖ ≤ 2 * δ := hdist_s₀ ρ₁ hρ₁
  have hd₂ : ‖ρ₂ - s₀‖ ≤ 2 * δ := hdist_s₀ ρ₂ hρ₂
  have hρ₁_in : ρ₁ ∈ closedBall s₀ (R / 4) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hρ₂_in : ρ₂ ∈ closedBall s₀ (R / 4) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hG_bound : ∀ z ∈ closedBall s₀ R, ‖G z‖ ≤ 210 * ℒ_r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hR_le4 : R ≤ 1 / 4 := by
      dsimp [R]
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith)).trans_eq (by norm_num)
    have hδ_le8 : δ ≤ 1 / 8 := by
      dsimp [δ]; rw [div_le_iff₀ (pow_pos hℒr_pos 3)]
      have : (8 : ℝ) ≤ ℒ_r ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ ℒ_r ^ 3 := pow_le_pow_left₀ (by norm_num) hℒr_ge2 3
      linarith
    have hz_re_diff : |z.re - (1 + δ)| ≤ R := by
      have h := (Complex.abs_re_le_norm (z - s₀)).trans hz
      simpa [s₀] using h
    have hz_half : (1 / 2 : ℝ) ≤ z.re := by linarith [(abs_le.mp hz_re_diff).1]
    have hz_norm2 : ‖z‖ ≤ 2 := by
      have h1 : ‖z‖ ≤ ‖s₀‖ + ‖z - s₀‖ := by
        simpa only [add_sub_cancel] using norm_add_le s₀ (z - s₀)
      have hs₀_norm : ‖s₀‖ = 1 + δ := by
        have : s₀ = ((1 + δ : ℝ) : ℂ) := by dsimp [s₀]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hz1_norm : ‖1 - z‖ ≤ 3 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 3 := by rw [norm_one]; linarith
    have hzeta1 : ‖riemannZeta₁ z‖ ≤ 14 := by
      have hb := riemannZeta₁_bounds_near_one hz_half
      nlinarith [norm_nonneg z, norm_nonneg (1 - z)]
    set U_z : ℕ := r * (Nat.ceil ‖z‖ + 4)
    have hUz_le : U_z ≤ 12 * r := by
      dsimp [U_z]
      have hc : Nat.ceil ‖z‖ ≤ 2 := Nat.ceil_le.mpr (by push_cast; exact hz_norm2)
      nlinarith
    have hUz1 : 1 ≤ U_z := Nat.mul_pos hr1 (by omega)
    have hLU_pos : 0 < 1 + Real.log (U_z : ℝ) := by
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr hUz1)]
    have hLU_le : 1 + Real.log (U_z : ℝ) ≤ ℒ_r := by
      dsimp [ℒ_r]; linarith [Real.log_le_log (Nat.cast_pos.mpr hUz1) (Nat.cast_le.mpr hUz_le)]
    have hz_strip : 1 - 1 / (1 + Real.log (U_z : ℝ)) ≤ z.re := by
      have h1 : R ≤ 1 / (1 + Real.log (U_z : ℝ)) := by
        dsimp [R]; exact one_div_le_one_div_of_le hLU_pos (by linarith)
      linarith [(abs_le.mp hz_re_diff).1]
    have hL : ‖DirichletCharacter.LFunction χ z‖ ≤ 15 * ℒ_r :=
      (norm_LFunction_le_log_of_nontriv hχ hz_half hz_strip).trans
        (mul_le_mul_of_nonneg_left hLU_le (by norm_num))
    dsimp [G]; rw [norm_mul]
    calc
      ‖riemannZeta₁ z‖ * ‖DirichletCharacter.LFunction χ z‖
          ≤ 14 * (15 * ℒ_r) := mul_le_mul hzeta1 hL (norm_nonneg _) (by norm_num)
      _ = 210 * ℒ_r := by ring
  have hrep := two_zeros_repulsion_on_ball hG_diff hR_pos (by positivity)
    hG_bound hρ₁_in hρ₂_in hG0₁ hdslope0
  have hs₀_lo : δ ≤ ‖G s₀‖ := by
    have hs₀_ne1 : s₀ ≠ 1 := by
      intro h1; have hre := congrArg Complex.re h1; simp [s₀] at hre; linarith
    have hz1_eq : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
      have h := riemannZeta_eq_inv_sub_mul hs₀_ne1
      have hsub : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀_ne1
      calc
        riemannZeta₁ s₀ = (s₀ - 1) * ((s₀ - 1)⁻¹ * riemannZeta₁ s₀) := by field_simp [hsub]
        _ = (s₀ - 1) * riemannZeta s₀ := by rw [← h]
    have hmul : G s₀ = (s₀ - 1) * (riemannZeta s₀ * DirichletCharacter.LFunction χ s₀) := by
      dsimp [G]; rw [hz1_eq]; ring
    rw [hmul, norm_mul]
    have hsub_s₀ : ‖s₀ - 1‖ = δ := by
      have : s₀ - 1 = (δ : ℂ) := by dsimp [s₀]; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    rw [hsub_s₀]
    exact le_mul_of_one_le_right hδ_pos.le
      (one_le_norm_riemannZeta_mul_LFunction_of_quadratic hquad hδ_pos)
  have hd₁' : ‖s₀ - ρ₁‖ ≤ 2 * δ := by rw [norm_sub_rev]; exact hd₁
  have hd₂' : ‖s₀ - ρ₂‖ ≤ 2 * δ := by rw [norm_sub_rev]; exact hd₂
  have hup : ‖s₀ - ρ₁‖ * ‖s₀ - ρ₂‖ * (8 * (210 * ℒ_r) / R ^ 2) ≤ 26880 * δ ^ 2 * ℒ_r ^ 3 := by
    have hm : ‖s₀ - ρ₁‖ * ‖s₀ - ρ₂‖ ≤ (2 * δ) * (2 * δ) :=
      mul_le_mul hd₁' hd₂' (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 8 * (210 * ℒ_r) / R ^ 2)
    refine hm2.trans_eq ?_
    dsimp [R]; field_simp [hℒr_pos.ne']; ring
  have hcomb : δ ≤ 26880 * δ ^ 2 * ℒ_r ^ 3 := hs₀_lo.trans (hrep.trans hup)
  have heval : 26880 * δ ^ 2 * ℒ_r ^ 3 = (26880 / (10 ^ 6 : ℝ)) * δ := by
    dsimp [δ]; field_simp [(pow_pos hℒr_pos 3).ne']
  rw [heval] at hcomb
  nlinarith

/-- **Uniqueness, Strict Realness, and Simplicity of Any Siegel Zero of a Quadratic `L(s, χ)`**:
for any nontrivial quadratic character `χ : DirichletCharacter ℂ r` (`[NeZero r]`, `χ ≠ 1`,
`χ ^ 2 = 1`), inside `closedBall (1 : ℂ) ((1 / 10^6) / (1 + log(12 r))^3)`:
1. at most one zero of `L(s, χ)` exists,
2. any such zero `ρ` is strictly real (`ρ.im = 0`) with `ρ.re < 1`, and
3. any such zero `ρ` is simple (`deriv (DirichletCharacter.LFunction χ) ρ ≠ 0`). -/
theorem siegelZero_unique_real_and_simple_of_quadratic {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) (hquad : χ ^ 2 = 1) :
    let δ : ℝ := (1 / (10 ^ 6 : ℝ)) / (1 + Real.log ((12 * r : ℕ) : ℝ)) ^ 3
    (∀ ρ₁ ∈ closedBall (1 : ℂ) δ, ∀ ρ₂ ∈ closedBall (1 : ℂ) δ,
      DirichletCharacter.LFunction χ ρ₁ = 0 →
      DirichletCharacter.LFunction χ ρ₂ = 0 → ρ₁ = ρ₂) ∧
    (∀ ρ ∈ closedBall (1 : ℂ) δ,
      DirichletCharacter.LFunction χ ρ = 0 →
      ρ.im = 0 ∧ ρ.re < 1 ∧ deriv (DirichletCharacter.LFunction χ) ρ ≠ 0) := by
  intro δ
  have huniq : ∀ ρ₁ ∈ closedBall (1 : ℂ) δ, ∀ ρ₂ ∈ closedBall (1 : ℂ) δ,
      DirichletCharacter.LFunction χ ρ₁ = 0 →
      DirichletCharacter.LFunction χ ρ₂ = 0 → ρ₁ = ρ₂ := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hz₁ hz₂
    by_contra hne
    exact not_two_or_double_zero_in_siegel_disk hχ hquad hρ₁ hρ₂ hz₁ (Or.inl ⟨Ne.symm hne, hz₂⟩)
  refine ⟨huniq, fun ρ hρ hz => ?_⟩
  have hρ_re_pos : 0 < ρ.re := by
    rw [mem_closedBall, dist_eq_norm] at hρ
    have hδ_lt1 : δ < 1 := by
      dsimp [δ]
      have h1 : (1 : ℝ) ≤ (1 + Real.log ((12 * r : ℕ) : ℝ)) ^ 3 :=
        one_le_pow₀ (by
          have : (1 : ℝ) ≤ ((12 * r : ℕ) : ℝ) :=
            Nat.one_le_cast.mpr (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)))
          linarith [Real.log_nonneg this])
      exact lt_of_le_of_lt (div_le_self (by norm_num) h1) (by norm_num)
    have h0 : |ρ.re - 1| ≤ ‖ρ - 1‖ := by simpa using Complex.abs_re_le_norm (ρ - 1)
    have hre_diff : |ρ.re - 1| ≤ δ := h0.trans hρ
    linarith [(abs_le.mp hre_diff).1]
  have hconj_mem : starRingEnd ℂ ρ ∈ closedBall (1 : ℂ) δ := by
    rw [mem_closedBall, dist_eq_norm] at hρ ⊢
    have h1 : starRingEnd ℂ ρ - 1 = starRingEnd ℂ (ρ - 1) := by simp
    rw [h1, Complex.norm_conj]; exact hρ
  have hconj_zero : DirichletCharacter.LFunction χ (starRingEnd ℂ ρ) = 0 := by
    rw [LFunction_conj_of_quadratic hχ hquad hρ_re_pos, hz, map_zero]
  have heq_conj : starRingEnd ℂ ρ = ρ := huniq _ hconj_mem _ hρ hconj_zero hz
  have him0 : ρ.im = 0 := by
    have h := congrArg Complex.im heq_conj
    simp only [Complex.conj_im] at h; linarith
  have hre_lt1 : ρ.re < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hge hz
  have hsimple : deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := fun hd0 =>
    not_two_or_double_zero_in_siegel_disk hχ hquad hρ hρ hz (Or.inr ⟨rfl, hd0⟩)
  exact ⟨him0, hre_lt1, hsimple⟩

/-! ## 2. Log-Free Residue-Shifted Siegel Power Wave `betaExpSum` and Grouped Beta-Kernel Margin -/

/-- Discrete Siegel-residue power exponential sum
`V_{M, X, β}(h) = ∑_{n = 1}^{X - 1} n^{β - 1} e_M(h n)` on `ℤ / Mℤ`. -/
def betaExpSum (M X : ℕ) (β : ℝ) (h : ℤ) : ℂ :=
  ∑ n ∈ Icc 1 (X - 1), (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) * eChar M (h * (n : ℤ))

/-- Truncated Archimedean self-correlation kernel of the Siegel-residue wave `betaExpSum` over
`|h| ≤ H`. -/
def betaArchimedeanKernel (M X H N : ℕ) (β : ℝ) : ℝ :=
  ((1 / (M : ℂ)) *
    ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
      (betaExpSum M X β h) ^ 2 * eChar M (-(h * (N : ℤ)))).re

/-- Exact Abel summation-by-parts identity on the unit circle:
`(z - 1) * ∑_{m < K + 1} c_m z^{m + 1} =
  c_K z^{K + 2} - c_0 z + ∑_{m < K} (c_m - c_{m + 1}) z^{m + 2}`. -/
private lemma mul_sub_one_sum_geom_weighted (z : ℂ) (c : ℕ → ℝ) :
    ∀ K : ℕ,
      (z - 1) * ∑ m ∈ range (K + 1), (c m : ℂ) * z ^ (m + 1) =
        (c K : ℂ) * z ^ (K + 2) - (c 0 : ℂ) * z +
          ∑ m ∈ range K, ((c m - c (m + 1) : ℝ) : ℂ) * z ^ (m + 2)
  | 0 => by
      simp only [range_one, sum_singleton, range_zero, sum_empty, add_zero, zero_add]
      ring
  | K + 1 => by
      rw [sum_range_succ, mul_add, mul_sub_one_sum_geom_weighted z c K, sum_range_succ]
      push_cast
      ring

/-- Telescoping bound `‖(z - 1) * ∑_{m < L} c_m z^{m + 1}‖ ≤ 2 * c_0` for any nonnegative
antitone sequence `c : ℕ → ℝ` (`0 ≤ c m`, `c (m + 1) ≤ c m`) and unit-modulus `z : ℂ` (`‖z‖ = 1`). -/
private lemma norm_mul_sub_one_sum_le_two_mul_head {z : ℂ} (hz : ‖z‖ = 1)
    {c : ℕ → ℝ} (hnn : ∀ m : ℕ, 0 ≤ c m) (hanti : ∀ m : ℕ, c (m + 1) ≤ c m) (L : ℕ) :
    ‖(z - 1) * ∑ m ∈ range L, (c m : ℂ) * z ^ (m + 1)‖ ≤ 2 * c 0 := by
  have hc0 : 0 ≤ c 0 := hnn 0
  cases L with
  | zero =>
      simp only [range_zero, sum_empty, mul_zero, norm_zero]
      linarith
  | succ K =>
      rw [mul_sub_one_sum_geom_weighted z c K]
      have h1 : ‖(c K : ℂ) * z ^ (K + 2) - (c 0 : ℂ) * z‖ ≤ c K + c 0 := by
        calc
          ‖(c K : ℂ) * z ^ (K + 2) - (c 0 : ℂ) * z‖
              ≤ ‖(c K : ℂ) * z ^ (K + 2)‖ + ‖(c 0 : ℂ) * z‖ := norm_sub_le _ _
          _ = c K + c 0 := by
                rw [norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, mul_one,
                  Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (hnn K), Real.norm_of_nonneg hc0]
      have h2 : ‖∑ m ∈ range K, ((c m - c (m + 1) : ℝ) : ℂ) * z ^ (m + 2)‖ ≤ c 0 - c K := by
        calc
          ‖∑ m ∈ range K, ((c m - c (m + 1) : ℝ) : ℂ) * z ^ (m + 2)‖
              ≤ ∑ m ∈ range K, ‖((c m - c (m + 1) : ℝ) : ℂ) * z ^ (m + 2)‖ := norm_sum_le _ _
          _ = ∑ m ∈ range K, (c m - c (m + 1)) := by
                refine sum_congr rfl fun m _ => ?_
                rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real,
                  Real.norm_of_nonneg (sub_nonneg.mpr (hanti m))]
          _ = -(∑ m ∈ range K, (c (m + 1) - c m)) := by
                rw [← sum_neg_distrib]; refine sum_congr rfl fun _ _ => by ring
          _ = c 0 - c K := by
                rw [sum_range_sub c K]; ring
      calc
        ‖(c K : ℂ) * z ^ (K + 2) - (c 0 : ℂ) * z +
            ∑ m ∈ range K, ((c m - c (m + 1) : ℝ) : ℂ) * z ^ (m + 2)‖
            ≤ ‖(c K : ℂ) * z ^ (K + 2) - (c 0 : ℂ) * z‖ +
                ‖∑ m ∈ range K, ((c m - c (m + 1) : ℝ) : ℂ) * z ^ (m + 2)‖ := norm_add_le _ _
        _ ≤ (c K + c 0) + (c 0 - c K) := add_le_add h1 h2
        _ = 2 * c 0 := by ring

/-- **Log-Free Geometric Decay of the Siegel-Residue Exponential Sum `betaExpSum`**:
for every `0 < M`, `X : ℕ`, `β ≤ 1`, and `1 ≤ |k|` with `2 * |k| ≤ M`,
`‖betaExpSum M X β k‖ ≤ M / (2 * |k|)` — **completely free of `log X`**. -/
theorem norm_betaExpSum_le {M : ℕ} (hM : 0 < M) (X : ℕ) {β : ℝ} (hβ1 : β ≤ 1)
    {k : ℤ} (hk1 : 1 ≤ |k|) (hkM : 2 * |k| ≤ (M : ℤ)) :
    ‖betaExpSum M X β k‖ ≤ (M : ℝ) / (2 * ((|k| : ℤ) : ℝ)) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hkR_pos : (0 : ℝ) < ((|k| : ℤ) : ℝ) := Int.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk1)
  by_cases hX1 : X ≤ 1
  · have hemp : Icc 1 (X - 1) = ∅ := Icc_eq_empty_iff.mpr (by omega)
    unfold betaExpSum; rw [hemp, sum_empty, norm_zero]; positivity
  · set L : ℕ := X - 1
    set z : ℂ := eChar M k
    let c : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ) ^ (β - 1)
    have hc_nn : ∀ m : ℕ, 0 ≤ c m := fun m => Real.rpow_nonneg (by positivity) _
    have hc_anti : ∀ m : ℕ, c (m + 1) ≤ c m := by
      intro m
      dsimp [c]
      exact Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
        (Nat.cast_le.mpr (Nat.le_succ (m + 1))) (by linarith)
    have hc0 : c 0 = 1 := by dsimp [c]; norm_num
    have hrew_Icc : betaExpSum M X β k = ∑ m ∈ range L, (c m : ℂ) * z ^ (m + 1) := by
      unfold betaExpSum
      change ∑ n ∈ Icc 1 L, (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) * eChar M (k * (n : ℤ)) = _
      refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; rcases mem_Icc.mp hn with ⟨_, hnL⟩; exact mem_range.mpr (by omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        have := (mem_Icc.mp hn₁).1; have := (mem_Icc.mp hn₂).1; omega
      · intro m hm; rw [mem_range] at hm
        exact ⟨m + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have hn1 := (mem_Icc.mp hn).1
        have hsub : n - 1 + 1 = n := by omega
        dsimp [c, z]
        rw [hsub, mul_comm k (n : ℤ), eChar_nat_mul]
    have hprod_le : ‖z - 1‖ * ‖betaExpSum M X β k‖ ≤ 2 := by
      rw [← norm_mul, hrew_Icc]
      exact (norm_mul_sub_one_sum_le_two_mul_head (norm_eChar M k) hc_nn hc_anti L).trans_eq
        (by rw [hc0, mul_one])
    have hge := norm_eChar_sub_one_ge hM hk1 hkM
    have hmul_le : (4 * ((|k| : ℤ) : ℝ) / (M : ℝ)) * ‖betaExpSum M X β k‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hprod_le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((|k| : ℤ) : ℝ))]
    have hrew : (4 * ((|k| : ℤ) : ℝ) / (M : ℝ)) * ‖betaExpSum M X β k‖ * (M : ℝ) =
        2 * (‖betaExpSum M X β k‖ * (2 * ((|k| : ℤ) : ℝ))) := by
      field_simp [hMR_pos.ne']; ring
    nlinarith [hmul_le, hMR_pos, hrew]

/-- **Physical-Space Beta-Convolution Dominance**:
for every `2 ≤ N` and `β ∈ (0, 1)`,
`0 ≤ ∑_{n = 1}^{N - 1} n^{β - 1} (N - n)^{β - 1} ≤ (N - 1)^β < N - 1`. -/
theorem sum_rpow_beta_sub_one_conv_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (_hβ0 : 0 < β) (hβ1 : β < 1) :
    (0 ≤ ∑ n ∈ Icc 1 (N - 1),
      (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1)) ∧
    (∑ n ∈ Icc 1 (N - 1),
      (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1) ≤ ((N - 1 : ℕ) : ℝ) ^ β) ∧
    (2 < N → ((N - 1 : ℕ) : ℝ) ^ β < ((N - 1 : ℕ) : ℝ)) := by
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨sum_nonneg fun n _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _), ?_, fun hN3 => ?_⟩
  · have hterm : ∀ n ∈ Icc 1 (N - 1),
        (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1) ≤ ((N - 1 : ℕ) : ℝ) ^ (β - 1) := by
      intro n hn
      rcases mem_Icc.mp hn with ⟨hn1, hn_ub⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hNn_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.mul_rpow hn_pos.le hNn_pos.le]
      have hprod_ge : ((N - 1 : ℕ) : ℝ) ≤ (n : ℝ) * ((N - n : ℕ) : ℝ) := by
        have hnat : N - 1 ≤ n * (N - n) := by
          have h1 : 0 ≤ (n - 1) * (N - 1 - n) := Nat.zero_le _
          zify [hn1, hn_ub, show 1 ≤ N by omega, show n ≤ N by omega] at h1 ⊢
          nlinarith
        exact_mod_cast hnat
      exact Real.rpow_le_rpow_of_nonpos hN1_pos hprod_ge (by linarith)
    calc
      ∑ n ∈ Icc 1 (N - 1), (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1)
          ≤ ∑ _n ∈ Icc 1 (N - 1), ((N - 1 : ℕ) : ℝ) ^ (β - 1) := sum_le_sum hterm
      _ = ((N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) ^ (β - 1) := by
            rw [sum_const, Nat.card_Icc, show N - 1 + 1 - 1 = N - 1 by omega, nsmul_eq_mul]
      _ = ((N - 1 : ℕ) : ℝ) ^ β := by
            nth_rw 1 [← Real.rpow_one ((N - 1 : ℕ) : ℝ)]
            rw [← Real.rpow_add hN1_pos, show 1 + (β - 1) = β by ring]
  · nth_rw 2 [← Real.rpow_one ((N - 1 : ℕ) : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N - 1)) hβ1

/-- **Explicit Upper Bound on `|betaArchimedeanKernel M X H N β|`**:
for every `1 ≤ X`, `2 * X ≤ M`, `1 ≤ H`, `2 * H + 1 ≤ M`, `N ∈ Icc 2 X`, and `β ∈ (0, 1)`,
`|betaArchimedeanKernel M X H N β| ≤ ((N - 1 : ℕ) : ℝ) ^ β + (M : ℝ) / (2 * (H : ℝ))` —
eliminating `log X` from both the physical-space sum and the high-frequency tail. -/
theorem abs_betaArchimedeanKernel_le {M X H N : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (hH : 1 ≤ H) (hHM : 2 * H + 1 ≤ M)
    (hN : N ∈ Icc 2 X) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    |betaArchimedeanKernel M X H N β| ≤
      ((N - 1 : ℕ) : ℝ) ^ β + (M : ℝ) / (2 * (H : ℝ)) := by
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  rcases mem_Icc.mp hN with ⟨hN2, hN_le_X⟩
  let w_β : ℕ → ℝ := fun n => if 1 ≤ n then (n : ℝ) ^ (β - 1) else 0
  have hfull := simultaneous_weightedGoldbachConv_eq_arcMainTerm hX hMX w_β (mem_Icc.mpr ⟨by omega, hN_le_X⟩)
  have hconv_eq :
      weightedGoldbachConv w_β N =
        ∑ n ∈ Icc 1 (N - 1), (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1) := by
    unfold weightedGoldbachConv
    refine sum_congr rfl fun n hn => ?_
    rcases mem_Icc.mp hn with ⟨hn1, hn_ub⟩
    have hNn1 : 1 ≤ N - n := by omega
    dsimp [w_β]; simp only [hn1, hNn1, ↓reduceIte]
  rw [hconv_eq] at hfull
  let 𝒜_H : Finset ℕ := (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M)
  have h𝒜_sub : 𝒜_H ⊆ range M := by
    intro freq hfreq; rcases mem_image.mp hfreq with ⟨h, _, rfl⟩; exact modNat_mem_range hM_pos h
  have hinj : Set.InjOn (modNat M) (Icc (-(H : ℤ)) (H : ℤ) : Set ℤ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    rcases mem_Icc.mp hh₁ with ⟨_, _⟩; rcases mem_Icc.mp hh₂ with ⟨_, _⟩
    have hc := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [cast_modNat hM_pos, cast_modNat hM_pos] at hc
    have hdvd : (M : ℤ) ∣ (h₁ - h₂) :=
      ⟨h₁ / (M : ℤ) - h₂ / (M : ℤ),
        by linarith [Int.emod_add_mul_ediv h₁ (M : ℤ), Int.emod_add_mul_ediv h₂ (M : ℤ)]⟩
    rcases hdvd with ⟨c, hc_mul⟩
    have hc0 : c = 0 := by
      by_contra hne
      have hc1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
      have hMZ_pos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM_pos
      have hge : (M : ℤ) ≤ |h₁ - h₂| := by rw [hc_mul, abs_mul, abs_of_pos hMZ_pos]; nlinarith
      have hlt : |h₁ - h₂| < (M : ℤ) := by rw [abs_lt]; omega
      omega
    rw [hc0, mul_zero] at hc_mul; omega
  have hexp_eq : ∀ freq : ℕ, expSum M X w_β freq = betaExpSum M X β (freq : ℤ) := by
    intro freq; unfold expSum betaExpSum
    refine sum_congr rfl fun n hn => ?_
    have hn1 := (mem_Icc.mp hn).1
    dsimp [w_β]; simp only [hn1, ↓reduceIte]
  have hbeta_mod : ∀ h : ℤ, betaExpSum M X β h = betaExpSum M X β ((modNat M h : ℕ) : ℤ) := by
    intro h; unfold betaExpSum
    refine sum_congr rfl fun n _ => ?_
    rw [eChar_modNat_mul hM_pos h (n : ℤ)]
  have hkern_eq : betaArchimedeanKernel M X H N β = arcMainTerm M X w_β 𝒜_H N := by
    unfold betaArchimedeanKernel arcMainTerm arcComplexSum
    congr 2; dsimp only [𝒜_H]
    rw [sum_image hinj]
    refine sum_congr rfl fun h _ => ?_
    rw [hexp_eq, ← hbeta_mod h, eChar_neg_modNat_mul hM_pos h (N : ℤ)]
  have hsplit : arcMainTerm M X w_β (range M) N =
      arcMainTerm M X w_β 𝒜_H N + arcMainTerm M X w_β (range M \ 𝒜_H) N := by
    unfold arcMainTerm arcComplexSum
    rw [← Complex.add_re, ← mul_add, ← sum_union disjoint_sdiff_self_right,
      union_sdiff_of_subset h𝒜_sub]
  -- Bound the high-frequency complement `range M \ 𝒜_H` by `M / (2 * H)`.
  have htail_le : |arcMainTerm M X w_β (range M \ 𝒜_H) N| ≤ (M : ℝ) / (2 * (H : ℝ)) := by
    unfold arcMainTerm arcComplexSum
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    let K : ℕ := M / 2
    let f : ℤ → ℕ := modNat M
    let J_pos : Finset ℤ := Icc ((H : ℤ) + 1) (K : ℤ)
    let J_neg : Finset ℤ := Icc (-(K : ℤ)) (-((H : ℤ) + 1))
    have hsub_union : range M \ 𝒜_H ⊆ J_pos.image f ∪ J_neg.image f := by
      intro r hr
      rcases mem_sdiff.mp hr with ⟨hrM, hr_not_H⟩
      rw [mem_range] at hrM
      by_cases hrK : r ≤ K
      · have hr_gt_H : H < r := by
          by_contra hle; push Not at hle
          apply hr_not_H
          refine mem_image.mpr ⟨(r : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          unfold modNat; rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
        refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(r : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩))
        unfold f modNat; rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      · push Not at hrK
        set k : ℤ := (r : ℤ) - (M : ℤ)
        have hk_not_H : k < -(H : ℤ) := by
          by_contra hge; push Not at hge
          apply hr_not_H
          refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨hge, by dsimp [k]; omega⟩, ?_⟩
          unfold modNat
          have hmod_k : k % (M : ℤ) = (r : ℤ) := by
            have h1 : k = (r : ℤ) + (-1) * (M : ℤ) := by dsimp [k]; ring
            rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod_k, Int.toNat_natCast]
        refine mem_union.mpr (Or.inr (mem_image.mpr ⟨k, mem_Icc.mpr ⟨by dsimp [k, K]; omega, by omega⟩, ?_⟩))
        unfold f modNat
        have hmod_k : k % (M : ℤ) = (r : ℤ) := by
          have h1 : k = (r : ℤ) + (-1) * (M : ℤ) := by dsimp [k]; ring
          rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod_k, Int.toNat_natCast]
    have hterm_r : ∀ r : ℕ,
        ‖(expSum M X w_β r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))‖ =
          ‖betaExpSum M X β (r : ℤ)‖ ^ 2 := by
      intro r; rw [norm_mul, norm_eChar, mul_one, norm_pow, hexp_eq]
    have hsum_inv_sq : ∑ u ∈ Icc (H + 1) K, (1 / ((u : ℝ) ^ 2)) ≤ 1 / (H : ℝ) := by
      by_cases hHK : K < H + 1
      · rw [Icc_eq_empty_iff.mpr (by omega), sum_empty]; positivity
      · set L_t : ℕ := K - H
        have hrew : ∑ u ∈ Icc (H + 1) K, (1 / ((u : ℝ) ^ 2)) =
            ∑ j ∈ range L_t, (1 / (((H + 1 + j : ℕ) : ℝ) ^ 2)) := by
          refine sum_bij (fun u _ => u - (H + 1)) ?_ ?_ ?_ ?_
          · intro u hu; rcases mem_Icc.mp hu with ⟨_, _⟩; exact mem_range.mpr (by omega)
          · intro u₁ hu₁ u₂ hu₂ heq
            have := (mem_Icc.mp hu₁).1; have := (mem_Icc.mp hu₂).1; omega
          · intro j hj; rw [mem_range] at hj; exact ⟨H + 1 + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; have := (mem_Icc.mp hu).1; rw [show H + 1 + (u - (H + 1)) = u by omega]
        rw [hrew]
        have hstep : ∀ j ∈ range L_t,
            1 / (((H + 1 + j : ℕ) : ℝ) ^ 2) ≤
              1 / ((H + j : ℕ) : ℝ) - 1 / ((H + (j + 1) : ℕ) : ℝ) := by
          intro j _
          have ha : (0 : ℝ) < ((H + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hbe : ((H + (j + 1) : ℕ) : ℝ) = ((H + j : ℕ) : ℝ) + 1 := by push_cast; ring
          have hb1 : ((H + 1 + j : ℕ) : ℝ) = ((H + j : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hbe, hb1]
          have hdiff : 1 / ((H + j : ℕ) : ℝ) - 1 / (((H + j : ℕ) : ℝ) + 1) =
              1 / (((H + j : ℕ) : ℝ) * (((H + j : ℕ) : ℝ) + 1)) := by
            field_simp [ha.ne', (by linarith : ((H + j : ℕ) : ℝ) + 1 ≠ 0)]; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        calc
          ∑ j ∈ range L_t, (1 / (((H + 1 + j : ℕ) : ℝ) ^ 2))
              ≤ ∑ j ∈ range L_t, (1 / ((H + j : ℕ) : ℝ) - 1 / ((H + (j + 1) : ℕ) : ℝ)) :=
                sum_le_sum hstep
          _ = -(∑ j ∈ range L_t, (1 / ((H + (j + 1) : ℕ) : ℝ) - 1 / ((H + j : ℕ) : ℝ))) := by
                rw [← sum_neg_distrib]; refine sum_congr rfl fun _ _ => by ring
          _ = 1 / (H : ℝ) - 1 / ((H + L_t : ℕ) : ℝ) := by
                rw [sum_range_sub (fun j : ℕ => 1 / ((H + j : ℕ) : ℝ)) L_t]; simp
          _ ≤ 1 / (H : ℝ) := by
                have : (0 : ℝ) ≤ 1 / ((H + L_t : ℕ) : ℝ) := by positivity
                linarith
    have hpos_sum : ∑ r ∈ J_pos.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2 ≤
        ((M : ℝ) ^ 2 / 4) * (1 / (H : ℝ)) := by
      calc
        ∑ r ∈ J_pos.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2
            ≤ ∑ k ∈ J_pos, ‖betaExpSum M X β ((f k : ℕ) : ℤ)‖ ^ 2 :=
              sum_image_le_of_nonneg fun _ _ => sq_nonneg _
        _ ≤ ∑ k ∈ J_pos, ((M : ℝ) / (2 * ((|k| : ℤ) : ℝ))) ^ 2 := by
              refine sum_le_sum fun k hk => ?_
              rcases mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
              rw [← hbeta_mod k]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (norm_betaExpSum_le hM_pos X hβ1.le
                  (by rw [abs_of_nonneg (by omega)]; omega)
                  (by rw [abs_of_nonneg (by omega)]; dsimp [K] at hk_hi; omega)) 2
        _ = ((M : ℝ) ^ 2 / 4) * ∑ u ∈ Icc (H + 1) K, (1 / ((u : ℝ) ^ 2)) := by
              rw [mul_sum]
              refine sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
              · intro k hk; rcases mem_Icc.mp hk with ⟨_, _⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
              · intro k₁ hk₁ k₂ hk₂ heq
                have := (mem_Icc.mp hk₁).1; have := (mem_Icc.mp hk₂).1; omega
              · intro u hu; rcases mem_Icc.mp hu with ⟨_, _⟩
                exact ⟨(u : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast u⟩
              · intro k hk
                have hk_nn : 0 ≤ k := by have := (mem_Icc.mp hk).1; omega
                have hcast : ((k.toNat : ℕ) : ℝ) = ((|k| : ℤ) : ℝ) := by
                  rw [abs_of_nonneg hk_nn]
                  exact_mod_cast Int.toNat_of_nonneg hk_nn
                rw [hcast]; ring
        _ ≤ ((M : ℝ) ^ 2 / 4) * (1 / (H : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
    have hneg_sum : ∑ r ∈ J_neg.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2 ≤
        ((M : ℝ) ^ 2 / 4) * (1 / (H : ℝ)) := by
      calc
        ∑ r ∈ J_neg.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2
            ≤ ∑ k ∈ J_neg, ‖betaExpSum M X β ((f k : ℕ) : ℤ)‖ ^ 2 :=
              sum_image_le_of_nonneg fun _ _ => sq_nonneg _
        _ ≤ ∑ k ∈ J_neg, ((M : ℝ) / (2 * ((|k| : ℤ) : ℝ))) ^ 2 := by
              refine sum_le_sum fun k hk => ?_
              rcases mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
              rw [← hbeta_mod k]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (norm_betaExpSum_le hM_pos X hβ1.le
                  (by rw [abs_of_nonpos (by omega)]; omega)
                  (by rw [abs_of_nonpos (by omega)]; dsimp [K] at hk_lo; omega)) 2
        _ = ((M : ℝ) ^ 2 / 4) * ∑ u ∈ Icc (H + 1) K, (1 / ((u : ℝ) ^ 2)) := by
              rw [mul_sum]
              refine sum_bij (fun k _ => (-k).toNat) ?_ ?_ ?_ ?_
              · intro k hk; rcases mem_Icc.mp hk with ⟨_, _⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
              · intro k₁ hk₁ k₂ hk₂ heq
                have := (mem_Icc.mp hk₁).2; have := (mem_Icc.mp hk₂).2; omega
              · intro u hu; rcases mem_Icc.mp hu with ⟨_, _⟩
                exact ⟨-(u : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
              · intro k hk
                have hk_np : k ≤ 0 := by have := (mem_Icc.mp hk).2; omega
                have hcast : (((-k).toNat : ℕ) : ℝ) = ((|k| : ℤ) : ℝ) := by
                  rw [abs_of_nonpos hk_np]
                  exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k)
                rw [hcast]; ring
        _ ≤ ((M : ℝ) ^ 2 / 4) * (1 / (H : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
    have htail_sum :
        ‖∑ r ∈ range M \ 𝒜_H, (expSum M X w_β r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))‖ ≤
          ((M : ℝ) ^ 2 / 2) * (1 / (H : ℝ)) := by
      calc
        ‖∑ r ∈ range M \ 𝒜_H, (expSum M X w_β r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))‖
            ≤ ∑ r ∈ range M \ 𝒜_H, ‖(expSum M X w_β r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))‖ :=
              norm_sum_le _ _
        _ = ∑ r ∈ range M \ 𝒜_H, ‖betaExpSum M X β (r : ℤ)‖ ^ 2 :=
              sum_congr rfl fun r _ => hterm_r r
        _ ≤ ∑ r ∈ J_pos.image f ∪ J_neg.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ => sq_nonneg _
        _ ≤ (∑ r ∈ J_pos.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2) +
              (∑ r ∈ J_neg.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2) := by
              rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
              have hsd :
                  ∑ r ∈ J_neg.image f \ J_pos.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2 ≤
                    ∑ r ∈ J_neg.image f, ‖betaExpSum M X β (r : ℤ)‖ ^ 2 :=
                sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
              linarith
        _ ≤ ((M : ℝ) ^ 2 / 2) * (1 / (H : ℝ)) := by linarith
    have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    calc
      (1 / (M : ℝ)) * ‖∑ r ∈ range M \ 𝒜_H, (expSum M X w_β r) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ)))‖
          ≤ (1 / (M : ℝ)) * (((M : ℝ) ^ 2 / 2) * (1 / (H : ℝ))) :=
            mul_le_mul_of_nonneg_left htail_sum (by positivity)
      _ = (M : ℝ) / (2 * (H : ℝ)) := by field_simp [hMR_pos.ne', hHR_pos.ne']
  obtain ⟨hconv_nn, hconv_ub, _⟩ := sum_rpow_beta_sub_one_conv_le hN2 hβ0 hβ1
  rw [hkern_eq]
  have hrel : arcMainTerm M X w_β 𝒜_H N =
      (∑ n ∈ Icc 1 (N - 1), (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1)) -
        arcMainTerm M X w_β (range M \ 𝒜_H) N := by linarith
  rw [hrel]
  calc
    |(∑ n ∈ Icc 1 (N - 1), (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1)) -
        arcMainTerm M X w_β (range M \ 𝒜_H) N|
        ≤ |∑ n ∈ Icc 1 (N - 1), (n : ℝ) ^ (β - 1) * ((N - n : ℕ) : ℝ) ^ (β - 1)| +
            |arcMainTerm M X w_β (range M \ 𝒜_H) N| := abs_sub _ _
    _ ≤ ((N - 1 : ℕ) : ℝ) ^ β + (M : ℝ) / (2 * (H : ℝ)) := by
          rw [abs_of_nonneg hconv_nn]; exact add_le_add hconv_ub htail_le

/-- **Grouped Principal-vs-Siegel Beta-Kernel Positivity Across All Even Targets**:
for every squarefree odd conductor `r ≠ 0`, quadratic character `χ_exc` (`χ_exc ^ 2 = 1`),
`5 * Q_* ^ 3 ≤ X` (`2 ≤ Q_*`), `2 * m ∈ Icc 2 X`, and `β ∈ (0, 1)`, on the factorial grid
`Q₀ = Q_*!, M = 2 Q₀ X, H = 4 Q_* Q₀`:
`truncatedSingularSeries r (2 * m) *
  (((2 * m - 1 : ℕ) : ℝ) - ((2 * m - 1 : ℕ) : ℝ) ^ β - (X : ℝ) / (2 * (Q_star : ℝ))) ≤
    truncatedSingularSeries r (2 * m) * archimedeanKernelIntegral M X H (2 * m) -
      |exceptionalDiagLocalFactor χ_exc (2 * m)| * |betaArchimedeanKernel M X H (2 * m) β|`
— holding uniformly whether `r ∣ 2 * m` (e.g. `r = 7, 14 ∣ 2 * m`) or `¬ r ∣ 2 * m`. -/
theorem grouped_principal_beta_margin_ge {X Q_star m r : ℕ}
    (hQs : 2 ≤ Q_star) (hQs_cube : 5 * Q_star ^ 3 ≤ X)
    (hm : 2 * m ∈ Icc 2 X) (hr_ne : r ≠ 0) (hsq : Squarefree r) (hodd : ¬ 2 ∣ r)
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let Q₀ : ℕ := Nat.factorial Q_star
    let M : ℕ := 2 * Q₀ * X
    let H : ℕ := 4 * Q_star * Q₀
    truncatedSingularSeries r (2 * m) *
      (((2 * m - 1 : ℕ) : ℝ) - ((2 * m - 1 : ℕ) : ℝ) ^ β - (X : ℝ) / (2 * (Q_star : ℝ))) ≤
    truncatedSingularSeries r (2 * m) * archimedeanKernelIntegral M X H (2 * m) -
      |exceptionalDiagLocalFactor χ_exc (2 * m)| * |betaArchimedeanKernel M X H (2 * m) β| := by
  intro Q₀ M H
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have hQs3_ge8 : 8 ≤ Q_star ^ 3 :=
    (show 8 = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_left hQs 3
  have hX1 : 1 ≤ X := by omega
  have h2X_le_M : 2 * X ≤ M := by dsimp [M]; nlinarith
  have hH1 : 1 ≤ H := by dsimp [H]; nlinarith
  have h2H1_le_M : 2 * H + 1 ≤ M := by
    have h1 : 8 * Q_star + 1 ≤ 2 * (5 * Q_star ^ 3) := by
      have hcube : Q_star ^ 3 = Q_star * Q_star ^ 2 := by ring
      have hsq4 : 4 ≤ Q_star ^ 2 := by nlinarith
      nlinarith
    have h2 : (8 * Q_star + 1) * Q₀ ≤ (2 * (5 * Q_star ^ 3)) * Q₀ := Nat.mul_le_mul_right Q₀ h1
    have h3 : (2 * (5 * Q_star ^ 3)) * Q₀ ≤ 2 * Q₀ * X := by nlinarith
    dsimp [H, M]; nlinarith
  have hN1 : 2 * m ∈ Icc 1 X := mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega, (mem_Icc.mp hm).2⟩
  have harch := archimedeanKernelIntegral_ge hX1 h2X_le_M hH1 h2H1_le_M hN1
  have hbeta := abs_betaArchimedeanKernel_le hX1 h2X_le_M hH1 h2H1_le_M hm hβ0 hβ1
  have hMH : (M : ℝ) / (2 * (H : ℝ)) = (X : ℝ) / (4 * (Q_star : ℝ)) := by
    have hQ₀R : (Q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQsR : (Q_star : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [M, H]; push_cast; field_simp [hQ₀R, hQsR]
  rw [hMH] at harch hbeta
  have hdom := abs_exceptionalDiagLocalFactor_two_mul_le_of_squarefree hr_ne hsq hodd hquad m
  have hSr_nn := truncatedSingularSeries_two_mul_nonneg hr_ne m
  have hprod_le :
      |exceptionalDiagLocalFactor χ_exc (2 * m)| * |betaArchimedeanKernel M X H (2 * m) β| ≤
        truncatedSingularSeries r (2 * m) *
          (((2 * m - 1 : ℕ) : ℝ) ^ β + (X : ℝ) / (4 * (Q_star : ℝ))) :=
    mul_le_mul hdom hbeta (abs_nonneg _) hSr_nn
  have harch_mul :
      truncatedSingularSeries r (2 * m) *
          (((2 * m - 1 : ℕ) : ℝ) - (X : ℝ) / (4 * (Q_star : ℝ))) ≤
        truncatedSingularSeries r (2 * m) * archimedeanKernelIntegral M X H (2 * m) :=
    mul_le_mul_of_nonneg_left harch hSr_nn
  linarith [show truncatedSingularSeries r (2 * m) *
      (((2 * m - 1 : ℕ) : ℝ) - (X : ℝ) / (4 * (Q_star : ℝ))) -
    truncatedSingularSeries r (2 * m) *
      (((2 * m - 1 : ℕ) : ℝ) ^ β + (X : ℝ) / (4 * (Q_star : ℝ))) =
    truncatedSingularSeries r (2 * m) *
      (((2 * m - 1 : ℕ) : ℝ) - ((2 * m - 1 : ℕ) : ℝ) ^ β - (X : ℝ) / (2 * (Q_star : ℝ))) by ring]

/-! ## 3. Sharp Universal Totient Bound `(2 / 27) * r^3 ≤ φ(r)^4` & Cutoff-Dominated Failure Bound -/

/-- **Sharp Universal Totient Fourth-Power Lower Bound**:
for **every** positive integer `r ≥ 1` (squarefree or not),
`(2 / 27 : ℝ) * (r : ℝ) ^ 3 ≤ (r.totient : ℝ) ^ 4` (with exact equality at `r = 6`). -/
theorem two_div_twenty_seven_mul_cube_le_totient_pow_four {r : ℕ} (hr : 1 ≤ r) :
    (2 / 27 : ℝ) * (r : ℝ) ^ 3 ≤ (r.totient : ℝ) ^ 4 := by
  let P : ℕ := ∏ p ∈ r.primeFactors, p
  have hP_dvd : P ∣ r := Nat.prod_primeFactors_dvd r
  have hP_pos : 1 ≤ P := Nat.pos_of_dvd_of_pos hP_dvd hr
  set Q : ℕ := r / P
  have hQP : Q * P = r := Nat.div_mul_cancel hP_dvd
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero fun hQ0 => by
    rw [hQ0, zero_mul] at hQP; omega
  have htot_eq : r.totient = Q * ∏ p ∈ r.primeFactors, (p - 1) :=
    Nat.totient_eq_div_primeFactors_mul r
  -- Prove `(2 / 27) * P^3 ≤ (∏_{p ∈ r.primeFactors} (p - 1))^4`.
  have hP_bound :
      (2 / 27 : ℝ) * (P : ℝ) ^ 3 ≤
        ((∏ p ∈ r.primeFactors, (p - 1) : ℕ) : ℝ) ^ 4 := by
    have hP_cast : (P : ℝ) ^ 3 = ∏ p ∈ r.primeFactors, (p : ℝ) ^ 3 := by
      dsimp [P]; rw [Nat.cast_prod, prod_pow]
    have htotP_cast :
        ((∏ p ∈ r.primeFactors, (p - 1) : ℕ) : ℝ) ^ 4 =
          ∏ p ∈ r.primeFactors, ((p - 1 : ℕ) : ℝ) ^ 4 := by
      rw [Nat.cast_prod, prod_pow]
    rw [hP_cast, htotP_cast]
    let S₅ : Finset ℕ := r.primeFactors.filter (fun p => 5 ≤ p)
    have hS₅_term : ∀ p ∈ S₅, (p : ℝ) ^ 3 ≤ ((p - 1 : ℕ) : ℝ) ^ 4 := by
      intro p hp
      have hp5 : 5 ≤ p := (mem_filter.mp hp).2
      have hpR5 : (5 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp5
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hpoly : ((p : ℝ) - 1) ^ 4 - (p : ℝ) ^ 3 =
          ((p : ℝ) - 5) * (p : ℝ) ^ 3 + 2 * (p : ℝ) * (3 * (p : ℝ) - 2) + 1 := by ring
      nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ 3 by positivity]
    have hS₅_prod :
        ∏ p ∈ S₅, (p : ℝ) ^ 3 ≤ ∏ p ∈ S₅, ((p - 1 : ℕ) : ℝ) ^ 4 := by
      have hnat_prod : ∏ p ∈ S₅, p ^ 3 ≤ ∏ p ∈ S₅, (p - 1) ^ 4 := by
        refine prod_le_prod fun p hp => ?_
        have h := hS₅_term p hp
        exact_mod_cast h
      have hc := Nat.cast_le (α := ℝ).mpr hnat_prod
      simpa only [Nat.cast_prod, Nat.cast_pow] using hc
    -- Partition `r.primeFactors` into `r.primeFactors.filter (< 5)` (a subset of `{2, 3}`) and `S₅`.
    let S_low : Finset ℕ := r.primeFactors.filter (fun p => ¬ 5 ≤ p)
    have hpart_lhs : ∏ p ∈ r.primeFactors, (p : ℝ) ^ 3 =
        (∏ p ∈ S_low, (p : ℝ) ^ 3) * (∏ p ∈ S₅, (p : ℝ) ^ 3) := by
      rw [mul_comm]
      exact (prod_filter_mul_prod_filter_not r.primeFactors (fun p => 5 ≤ p) _).symm
    have hpart_rhs : ∏ p ∈ r.primeFactors, ((p - 1 : ℕ) : ℝ) ^ 4 =
        (∏ p ∈ S_low, ((p - 1 : ℕ) : ℝ) ^ 4) * (∏ p ∈ S₅, ((p - 1 : ℕ) : ℝ) ^ 4) := by
      rw [mul_comm]
      exact (prod_filter_mul_prod_filter_not r.primeFactors (fun p => 5 ≤ p) _).symm
    have hsub23 : S_low ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpf, hlt5⟩
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hpf
      have hp2 : 2 ≤ p := hpr.two_le
      have hp_ne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hpr (by decide)
      rw [mem_insert, mem_singleton]; omega
    have hlow_bound :
        (2 / 27 : ℝ) * (∏ p ∈ S_low, (p : ℝ) ^ 3) ≤
          ∏ p ∈ S_low, ((p - 1 : ℕ) : ℝ) ^ 4 := by
      by_cases h2 : 2 ∈ S_low <;> by_cases h3 : 3 ∈ S_low
      · have heq : S_low = {2, 3} := by
          ext p; simp only [mem_insert, mem_singleton]
          exact ⟨fun hp => mem_insert.mp (hsub23 hp) |>.imp id mem_singleton.mp,
            fun hp => hp.elim (fun e => e ▸ h2) (fun e => e ▸ h3)⟩
        rw [heq]; norm_num
      · have heq : S_low = {2} := by
          ext p; simp only [mem_singleton]
          refine ⟨fun hp => ?_, fun e => e ▸ h2⟩
          rcases mem_insert.mp (hsub23 hp) with rfl | hp3
          · rfl
          · exact False.elim (h3 (mem_singleton.mp hp3 ▸ hp))
        rw [heq]; norm_num
      · have heq : S_low = {3} := by
          ext p; simp only [mem_singleton]
          refine ⟨fun hp => ?_, fun e => e ▸ h3⟩
          rcases mem_insert.mp (hsub23 hp) with rfl | hp3
          · exact False.elim (h2 hp)
          · exact mem_singleton.mp hp3
        rw [heq]; norm_num
      · have heq : S_low = ∅ := by
          ext p; simp only [notMem_empty, iff_false]
          intro hp
          rcases mem_insert.mp (hsub23 hp) with rfl | hp3
          · exact h2 hp
          · exact h3 (mem_singleton.mp hp3 ▸ hp)
        rw [heq]; norm_num
    rw [hpart_lhs, hpart_rhs, ← mul_assoc]
    exact mul_le_mul hlow_bound hS₅_prod (prod_nonneg fun _ _ => by positivity)
      (prod_nonneg fun _ _ => by positivity)
  have hQ_pow : (Q : ℝ) ^ 3 ≤ (Q : ℝ) ^ 4 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ_pos
    nlinarith [show (0 : ℝ) ≤ (Q : ℝ) ^ 3 by positivity]
  calc
    (2 / 27 : ℝ) * (r : ℝ) ^ 3
        = (Q : ℝ) ^ 3 * ((2 / 27 : ℝ) * (P : ℝ) ^ 3) := by
            rw [← hQP, Nat.cast_mul]; ring
    _ ≤ (Q : ℝ) ^ 4 * ((∏ p ∈ r.primeFactors, (p - 1) : ℕ) : ℝ) ^ 4 :=
          mul_le_mul hQ_pow hP_bound (by positivity) (by positivity)
    _ = (r.totient : ℝ) ^ 4 := by
          rw [htot_eq, Nat.cast_mul]; ring

/-- **Universal Large-Conductor Decay of `exceptionalCrossLocalFactor`**:
for **every** `r ≥ 1` (`[NeZero r]`), quadratic `χ_exc` (`χ_exc ^ 2 = 1`), and `N : ℕ`,
`|exceptionalCrossLocalFactor χ_exc N| ≤ 4 / √r`. -/
theorem abs_exceptionalCrossLocalFactor_le_four_div_sqrt {r : ℕ} [NeZero r]
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) (N : ℕ) :
    |exceptionalCrossLocalFactor χ_exc N| ≤ 4 / Real.sqrt (r : ℝ) := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrR_pos
  by_cases hsq : Squarefree r
  · have hc1 : |ramanujanSum r 1| = 1 := by
      have h1 := ramanujanSum_one_sq_of_squarefree hsq
      have h2 : |ramanujanSum r 1| ^ 2 = 1 := by rw [sq_abs, h1]
      nlinarith [abs_nonneg (ramanujanSum r 1)]
    have hchi : |(χ_exc (N : ZMod r)).re| ≤ 1 := (ofReal_re_apply_of_quadratic hquad _).2
    have htot4 := two_div_twenty_seven_mul_cube_le_totient_pow_four hr1
    have htot2_ge : (1 / 4 : ℝ) * (r : ℝ) * Real.sqrt (r : ℝ) ≤ (r.totient : ℝ) ^ 2 := by
      have hsq_lhs : ((1 / 4 : ℝ) * (r : ℝ) * Real.sqrt (r : ℝ)) ^ 2 =
          (1 / 16 : ℝ) * (r : ℝ) ^ 3 := by
        have : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt hrR_pos.le
        nlinarith [this]
      have h16_27 : (1 / 16 : ℝ) * (r : ℝ) ^ 3 ≤ (2 / 27 : ℝ) * (r : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hsq_le : ((1 / 4 : ℝ) * (r : ℝ) * Real.sqrt (r : ℝ)) ^ 2 ≤ ((r.totient : ℝ) ^ 2) ^ 2 := by
        calc
          ((1 / 4 : ℝ) * (r : ℝ) * Real.sqrt (r : ℝ)) ^ 2
              ≤ (2 / 27 : ℝ) * (r : ℝ) ^ 3 := hsq_lhs.trans_le h16_27
          _ ≤ ((r.totient : ℝ) ^ 2) ^ 2 := htot4.trans_eq (by ring)
      nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (r : ℝ) * Real.sqrt (r : ℝ) by positivity,
        sq_nonneg (r.totient : ℝ)]
    unfold exceptionalCrossLocalFactor
    rw [abs_mul, abs_div, abs_mul, hc1, mul_one,
      abs_of_nonneg hrR_pos.le, abs_of_nonneg (sq_nonneg (r.totient : ℝ))]
    calc
      |(χ_exc (N : ZMod r)).re| * ((r : ℝ) / (r.totient : ℝ) ^ 2)
          ≤ 1 * ((r : ℝ) / (r.totient : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hchi (by positivity)
      _ ≤ (r : ℝ) / ((1 / 4 : ℝ) * (r : ℝ) * Real.sqrt (r : ℝ)) := by
            rw [one_mul]
            exact div_le_div_of_nonneg_left hrR_pos.le (by positivity) htot2_ge
      _ = 4 / Real.sqrt (r : ℝ) := by field_simp [hrR_pos.ne', hsqrt_pos.ne']
  · rw [exceptionalCrossLocalFactor_eq_zero_of_not_squarefree_or_not_coprime χ_exc (Or.inl hsq),
      abs_zero]
    positivity

/-- Universal triangle-inequality bound `|ramanujanSum k N| ≤ φ(k)` for every `k, N : ℕ`. -/
theorem abs_ramanujanSum_le_totient (k N : ℕ) :
    |ramanujanSum k N| ≤ (k.totient : ℝ) := by
  unfold ramanujanSum
  calc
    |∑ a ∈ (range k).filter k.Coprime, Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (k : ℝ))|
        ≤ ∑ a ∈ (range k).filter k.Coprime,
            |Real.cos (2 * Real.pi * (a : ℝ) * (N : ℝ) / (k : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ (range k).filter k.Coprime, (1 : ℝ) := sum_le_sum fun _ _ => Real.abs_cos_le_one _
    _ = (k.totient : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, Nat.totient_eq_card_coprime]

private lemma sum_Icc_one_div_sqrt_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero =>
      have hemp : Icc 1 0 = ∅ := Icc_eq_empty_iff.mpr (by omega)
      rw [hemp, sum_empty]; simp
  | succ m ih =>
      have hsp : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp)]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hs1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
      have hs_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ m))
      have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
        rw [div_le_iff₀ hs1_pos]
        have hprod :
            (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 2 := by
          have h1 : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = (m : ℝ) + 1 := by
            rw [Real.sq_sqrt hm1_pos.le]; push_cast; ring
          have h2 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          nlinarith
        have hsum_le :
            Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
              2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
        have hdiff_nn : 0 ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by linarith
        have hm := mul_le_mul_of_nonneg_left hsum_le hdiff_nn
        nlinarith
      linarith

/-- **Universal Conductor-Quotient Bound on `coprimeCutoffSingularSeries`**:
for **every** `Q_star, r, N : ℕ`,
`|coprimeCutoffSingularSeries Q_star r N| ≤ 4 * Real.sqrt ((Q_star / r : ℕ) : ℝ)`
(and `≤ 4 * Real.sqrt (Q_star : ℝ) / Real.sqrt (r : ℝ)` whenever `1 ≤ r`). -/
theorem abs_coprimeCutoffSingularSeries_le_four_mul_sqrt_div (Q_star r N : ℕ) :
    |coprimeCutoffSingularSeries Q_star r N| ≤
      4 * Real.sqrt ((Q_star / r : ℕ) : ℝ) ∧
    (1 ≤ r → |coprimeCutoffSingularSeries Q_star r N| ≤
      4 * Real.sqrt (Q_star : ℝ) / Real.sqrt (r : ℝ)) := by
  have hmain :
      |coprimeCutoffSingularSeries Q_star r N| ≤
        4 * Real.sqrt ((Q_star / r : ℕ) : ℝ) := by
    unfold coprimeCutoffSingularSeries
    have hsub :
        (((Icc 1 (Q_star / r)).filter Squarefree).filter r.Coprime) ⊆ Icc 1 (Q_star / r) :=
      (filter_subset _ _).trans (filter_subset _ _)
    calc
      |∑ k ∈ ((Icc 1 (Q_star / r)).filter Squarefree).filter r.Coprime,
          ramanujanSum k N / ((k.totient : ℝ) ^ 2)|
          ≤ ∑ k ∈ ((Icc 1 (Q_star / r)).filter Squarefree).filter r.Coprime,
              |ramanujanSum k N / ((k.totient : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 (Q_star / r), |ramanujanSum k N / ((k.totient : ℝ) ^ 2)| :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
      _ ≤ ∑ k ∈ Icc 1 (Q_star / r), (2 / Real.sqrt (k : ℝ)) := by
            refine sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
            have hkR1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
            have htot_pos : (0 : ℝ) < (k.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk1)
            have htot4 := two_div_twenty_seven_mul_cube_le_totient_pow_four hk1
            have htot_ge : (1 / 2 : ℝ) * Real.sqrt (k : ℝ) ≤ (k.totient : ℝ) := by
              have h4 : ((1 / 2 : ℝ) * Real.sqrt (k : ℝ)) ^ 4 = (1 / 16 : ℝ) * (k : ℝ) ^ 2 := by
                have hs : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
                calc
                  ((1 / 2 : ℝ) * Real.sqrt (k : ℝ)) ^ 4
                      = (1 / 16 : ℝ) * ((Real.sqrt (k : ℝ)) ^ 2) ^ 2 := by ring
                  _ = (1 / 16 : ℝ) * (k : ℝ) ^ 2 := by rw [hs]
              have hk2_le_k3 : (1 / 16 : ℝ) * (k : ℝ) ^ 2 ≤ (2 / 27 : ℝ) * (k : ℝ) ^ 3 := by
                nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 by positivity]
              have hp4 : ((1 / 2 : ℝ) * Real.sqrt (k : ℝ)) ^ 4 ≤ (k.totient : ℝ) ^ 4 :=
                (h4.trans_le hk2_le_k3).trans htot4
              by_contra hlt; push Not at hlt
              have hlt4 : (k.totient : ℝ) ^ 4 < ((1 / 2 : ℝ) * Real.sqrt (k : ℝ)) ^ 4 :=
                pow_lt_pow_left₀ hlt htot_pos.le (by decide)
              linarith
            rw [abs_div, abs_of_nonneg (sq_nonneg (k.totient : ℝ))]
            calc
              |ramanujanSum k N| / (k.totient : ℝ) ^ 2
                  ≤ (k.totient : ℝ) / (k.totient : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right (abs_ramanujanSum_le_totient k N) (sq_nonneg _)
              _ = 1 / (k.totient : ℝ) := by field_simp [htot_pos.ne']
              _ ≤ 1 / ((1 / 2 : ℝ) * Real.sqrt (k : ℝ)) :=
                    one_div_le_one_div_of_le (by positivity) htot_ge
              _ = 2 / Real.sqrt (k : ℝ) := by
                    field_simp [(Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hkR1)).ne']
      _ = 2 * ∑ k ∈ Icc 1 (Q_star / r), (1 / Real.sqrt (k : ℝ)) := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 * Real.sqrt ((Q_star / r : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_div_sqrt_le _) (by norm_num)
      _ = 4 * Real.sqrt ((Q_star / r : ℕ) : ℝ) := by ring
  refine ⟨hmain, fun hr1 => hmain.trans ?_⟩
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hdiv_le : ((Q_star / r : ℕ) : ℝ) ≤ (Q_star : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hrR_pos]
    exact_mod_cast Nat.div_mul_le_self Q_star r
  calc
    4 * Real.sqrt ((Q_star / r : ℕ) : ℝ)
        ≤ 4 * Real.sqrt ((Q_star : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (by norm_num)
    _ = 4 * Real.sqrt (Q_star : ℝ) / Real.sqrt (r : ℝ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg Q_star), mul_div_assoc]

/-- **Total Cross Singular-Series Weight Decay `|2 * w_cross(N) * S_cop(Q_*, r, N)| ≤ 32 * √Q_* / r`**:
combining `abs_exceptionalCrossLocalFactor_le_four_div_sqrt` (`≤ 4 / √r`) with
`abs_coprimeCutoffSingularSeries_le_four_mul_sqrt_div` (`≤ 4 * √Q_* / √r`) yields `1 / r` decay in
the exceptional conductor `r` across **all** `N : ℕ`. -/
theorem abs_cross_total_weight_le_thirty_two_mul_sqrt_div {Q_star r : ℕ} [NeZero r]
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1) (N : ℕ) :
    |2 * exceptionalCrossLocalFactor χ_exc N * coprimeCutoffSingularSeries Q_star r N| ≤
      32 * Real.sqrt (Q_star : ℝ) / (r : ℝ) := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrR_pos
  have hc := abs_exceptionalCrossLocalFactor_le_four_div_sqrt hquad N
  have hs := (abs_coprimeCutoffSingularSeries_le_four_mul_sqrt_div Q_star r N).2 hr1
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |exceptionalCrossLocalFactor χ_exc N| * |coprimeCutoffSingularSeries Q_star r N|
        ≤ 2 * (4 / Real.sqrt (r : ℝ)) * (4 * Real.sqrt (Q_star : ℝ) / Real.sqrt (r : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hs (abs_nonneg _) (by positivity)
    _ = 32 * Real.sqrt (Q_star : ℝ) / (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by
          field_simp [hsqrt_pos.ne']; ring
    _ = 32 * Real.sqrt (Q_star : ℝ) / (r : ℝ) := by rw [Real.mul_self_sqrt hrR_pos.le]

/-- **Grouped Three-Term Major-Arc Lower Bound `(X : ℝ) / 3` Whenever `Q_* < r`**:
for every `2048 ≤ X`, `2 ≤ Q_star`, `5 * Q_star ^ 3 ≤ X`, `Q_star < r`, and candidate failure
`N ∈ dyadicGoldbachFailures X`, both exceptional terms vanish identically and the grouped
three-term major-arc model is at least `(X : ℝ) / 3`. -/
theorem groupedThreeTerms_ge_third_X_of_lt_conductor {X Q_star r : ℕ}
    (hX : 2048 ≤ X) (hQs : 2 ≤ Q_star) (hQs_cube : 5 * Q_star ^ 3 ≤ X)
    (hlt : Q_star < r) (χ_exc : DirichletCharacter ℂ r) :
    let Q₀ : ℕ := Nat.factorial Q_star
    let M : ℕ := 2 * Q₀ * X
    let H : ℕ := 4 * Q_star * Q₀
    ∀ N ∈ dyadicGoldbachFailures X,
      (X : ℝ) / 3 ≤
        coprimeCutoffSingularSeries Q_star r N *
          (truncatedSingularSeries r N * archimedeanKernelIntegral M X H N +
            2 * exceptionalCrossLocalFactor χ_exc N * crossArchimedeanKernel M X H N χ_exc +
            exceptionalDiagLocalFactor χ_exc N * twistedArchimedeanKernel M X H N χ_exc) +
        cutoffSingularSeriesRem Q_star r N * archimedeanKernelIntegral M X H N := by
  intro Q₀ M H N hN
  rw [← exceptionalThreeTerms_eq_grouped_local_add_rem,
    coprimeCutoffSingularSeries_eq_zero_of_lt hlt N]
  simp only [mul_zero, zero_mul, add_zero]
  unfold dyadicGoldbachFailures at hN
  rcases mem_filter.mp hN with ⟨hNIoc, hgt2, hEven, _⟩
  rcases mem_Ioc.mp hNIoc with ⟨hN_gt_half, hN_le_X⟩
  rcases hEven with ⟨m, hN_mm⟩
  have hN_2m : N = 2 * m := by omega
  have hS_ge1 : (1 : ℝ) ≤ cutoffSingularSeries Q_star N := by
    rw [hN_2m]; exact one_le_cutoffSingularSeries_two_mul hQs m
  have hQ₀_pos : 1 ≤ Q₀ := Nat.factorial_pos Q_star
  have h2X_le_M : 2 * X ≤ M := by dsimp [M]; nlinarith
  have hH1 : 1 ≤ H := by dsimp [H]; nlinarith
  have h2H1_le_M : 2 * H + 1 ≤ M := by
    have h1 : 8 * Q_star + 1 ≤ 2 * (5 * Q_star ^ 3) := by
      have hcube : Q_star ^ 3 = Q_star * Q_star ^ 2 := by ring
      have hsq4 : 4 ≤ Q_star ^ 2 := by nlinarith
      nlinarith
    have h2 : (8 * Q_star + 1) * Q₀ ≤ (2 * (5 * Q_star ^ 3)) * Q₀ := Nat.mul_le_mul_right Q₀ h1
    dsimp [H, M]; nlinarith
  have harch := archimedeanKernelIntegral_ge (by omega : 1 ≤ X) h2X_le_M hH1 h2H1_le_M
    (mem_Icc.mpr ⟨by omega, hN_le_X⟩)
  have hMH : (M : ℝ) / (2 * (H : ℝ)) = (X : ℝ) / (4 * (Q_star : ℝ)) := by
    have hQ₀R : (Q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hQsR : (Q_star : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [M, H]; push_cast; field_simp [hQ₀R, hQsR]
  rw [hMH] at harch
  have hdiv_le : (X : ℝ) / (4 * (Q_star : ℝ)) ≤ (X : ℝ) / 8 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by norm_num)
      (by have : (2 : ℝ) ≤ (Q_star : ℝ) := Nat.cast_le.mpr hQs; linarith)
  have hN1_ge : (X : ℝ) / 2 - 1 ≤ ((N - 1 : ℕ) : ℝ) := by
    have h2N : X + 1 ≤ 2 * N := by omega
    have h2NR : (X : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast h2N
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    linarith
  have hX2048 : (2048 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have harch_ge : (X : ℝ) / 3 ≤ archimedeanKernelIntegral M X H N := by linarith
  calc
    (X : ℝ) / 3 = 1 * ((X : ℝ) / 3) := (one_mul _).symm
    _ ≤ cutoffSingularSeries Q_star N * archimedeanKernelIntegral M X H N :=
          mul_le_mul hS_ge1 harch_ge (by positivity) (by linarith)

end TruthMines.GoldbachConjecture

end
