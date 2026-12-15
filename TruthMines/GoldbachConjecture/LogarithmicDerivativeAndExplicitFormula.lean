/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import TruthMines.GoldbachConjecture.QuantitativeZeroFreeRegionAndLargeSieve

/-!
# Landau–Borel–Carathéodory Logarithmic-Derivative Bounds in the Critical Strip and Twisted Chebyshev Mellin–Cesàro Reduction

This module advances Phase 11 of the binary strong Goldbach campaign (`GoldbachStatement`) by
bridging our unconditional critical-strip polynomial-log zero-free region
(`LFunction_ne_zero_of_polylog_strip` in Module 13) to quantitative polynomial-log reciprocal and
logarithmic-derivative bounds for `DirichletCharacter.LFunction χ` and Cesàro-smoothed explicit-formula
unsmoothing toward `PolylogOddAPBound 10 36`:

1. **Landau's General Borel–Carathéodory Holomorphic Logarithmic-Derivative & Lower-Bound Lemma on Disks (`Section 1`)**:
   - `exists_holomorphic_log_on_ball`: combines Morera's disk primitive theorem
     (`DifferentiableOn.isExactOn_ball`) with the convex Mean-Value Theorem
     (`Convex.norm_image_sub_le_of_norm_deriv_le`) to construct an analytic logarithm `H` on any
     open disk `Metric.ball s₀ R` where `g : ℂ → ℂ` is holomorphic and nonvanishing (`H s₀ = 0`,
     `HasDerivAt H (deriv g w / g w) w`, `g w = g s₀ * Complex.exp (H w)`).
   - `norm_deriv_le_of_closedBall_bound`: Cauchy's first-derivative inequality
     `‖deriv f w‖ ≤ B / r` on any closed sub-disk `Metric.closedBall w r` via
     `DifferentiableOn.deriv_eq_smul_circleIntegral`.
   - `landau_logDeriv_and_inv_bound_on_ball`: combines `exists_holomorphic_log_on_ball`,
     `Complex.borelCaratheodory_zero`, and `norm_deriv_le_of_closedBall_bound` to prove that if
     `g` is holomorphic and nonvanishing on `Metric.ball s₀ R` (`0 < R`) with
     `‖g w / g s₀‖ ≤ Real.exp M` (`0 < M`), then for every `w ∈ Metric.closedBall s₀ ((3 / 4) * R)`,
     `‖(g w)⁻¹‖ ≤ ‖(g s₀)⁻¹‖ * Real.exp (6 * M)` and `‖deriv g w / g w‖ ≤ 112 * M / R`.
2. **Explicit Polynomial-Log Bounds for `‖(LFunction χ s)⁻¹‖` & `‖deriv (LFunction χ) s / LFunction χ s‖` Across the Critical-Strip Zero-Free Region (`Section 2`)**:
   - `norm_inv_LFunction_le_of_one_lt_re`: proves `‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)`
     uniformly in `q ≥ 1`, `χ`, and `s.im` on `1 < s.re` via `DirichletCharacter.LSeries.mul_mu_eq_one`
     and `norm_riemannZeta_one_add_le`.
   - `norm_logDeriv_LFunction_le_of_one_lt_re`: proves the first-order pole bound
     `‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ (15 / 8) * (1 + 1 / (s.re - 1))`
     uniformly on `1 < s.re` via `LSeries_eq_mul_integral_of_nonneg` and
     `chebyshev_psi_nat_le_fifteen_eighths`.
   - `norm_inv_and_logDeriv_LFunction_le_polylog_of_strip` &
     `norm_logDeriv_LFunction_le_polylog_of_strip`: establishes **unconditional polynomial-log bounds**
     both on `‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 5 * 10 ^ 12 * Real.exp 288 * ℒ ^ 69` and on
     `‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 9 * 10 ^ 15 * ℒ ^ 10`
     (`ℒ = 1 + log(q * (⌈|s.im|⌉ + 10))`) across the entire zero-free half-plane
     `1 - (1 / (4 * 10 ^ 12 : ℝ)) / ℒ ^ 9 ≤ s.re` (for all `χ^2 ≠ 1` at all heights, and all
     nontrivial `χ^2 = 1` with `|s.im| ≥ 3 / ℒ`).
3. **Twisted Chebyshev Mellin–Abel Continuation & Cesàro-Smoothed Unsmoothing to `PolylogOddAPBound 10 36` (`Section 3`)**:
   - `neg_logDeriv_LFunction_eq_mul_mellin_twistedPsi`: exact Mellin representation of
     `- deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s` on `1 < s.re`
     as `s * ∫ t in Set.Ioi 1, (∑_{1 ≤ k ≤ ⌊t⌋} χ(k) Λ(k)) t^{-(s+1)} dt`.
   - `cesaroOddPrimeCountAP_eq_weighted_sum`, `cesaroOddPrimeCountAP_sub_coprimeAvg_eq_nontriv_charSum`,
     `abs_oddPrimeCountAP_sub_div_le_of_cesaro`, & `polylogOddAPBound_of_cesaroPolylogOddAPBound`:
     exact Cesàro `(X - n)` weight identity, nontrivial character-sum error decomposition, monotone
     finite-difference unsmoothing inequality, and formal reduction of `PolylogOddAPBound 10 36`
     (hence `(goldbachFailuresUpTo X).card / X → 0`) to `CesaroPolylogOddAPBound 10 72`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Filter MeasureTheory Metric Real
open scoped BigOperators ArithmeticFunction Topology

/-! ### Section 1: Landau's Borel–Carathéodory Holomorphic Logarithmic-Derivative & Lower-Bound Lemma -/

/-- **Holomorphic Logarithm on an Open Disk**: if `g : ℂ → ℂ` is complex differentiable and
nonvanishing on `Metric.ball s₀ R` (`0 < R`), there exists `H : ℂ → ℂ` with `H s₀ = 0`,
`∀ w ∈ Metric.ball s₀ R, HasDerivAt H (deriv g w / g w) w`, and
`∀ w ∈ Metric.ball s₀ R, g w = g s₀ * Complex.exp (H w)`. -/
theorem exists_holomorphic_log_on_ball {g : ℂ → ℂ} {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball s₀ R))
    (hnz : ∀ w ∈ ball s₀ R, g w ≠ 0) :
    ∃ H : ℂ → ℂ, H s₀ = 0 ∧
      (∀ w ∈ ball s₀ R, HasDerivAt H (deriv g w / g w) w) ∧
      (∀ w ∈ ball s₀ R, g w = g s₀ * Complex.exp (H w)) := by
  have hq_diff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball s₀ R) :=
    (hd.deriv isOpen_ball).div hd hnz
  obtain ⟨H, hH0, hH_deriv⟩ :=
    Complex.IsExactOn.with_val_at (DifferentiableOn.isExactOn_ball hq_diff) s₀ 0
  refine ⟨H, hH0, hH_deriv, fun w hw => ?_⟩
  let Φ : ℂ → ℂ := fun z => g z * Complex.exp (-H z)
  have hΦ_deriv : ∀ z ∈ ball s₀ R, HasDerivAt Φ 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hexpz : HasDerivAt (fun u => Complex.exp (-H u))
        (Complex.exp (-H z) * (-(deriv g z / g z))) z := by
      simpa [mul_comm] using ((hH_deriv z hz).neg).cexp
    have hmul := hgz.mul hexpz
    have hzero :
        deriv g z * Complex.exp (-H z) +
          g z * (Complex.exp (-H z) * (-(deriv g z / g z))) = 0 := by
      have hne : g z ≠ 0 := hnz z hz
      field_simp [hne]
      ring
    rwa [hzero] at hmul
  have hs₀_mem : s₀ ∈ ball s₀ R := mem_ball_self hR
  have hseg_sub : segment ℝ s₀ w ⊆ ball s₀ R :=
    (convex_ball s₀ R).segment_subset hs₀_mem hw
  have hnorm_diff : ‖Φ w - Φ s₀‖ ≤ 0 * ‖w - s₀‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun z hz => (hΦ_deriv z (hseg_sub hz)).differentiableAt)
      (fun z hz => ?_) (convex_segment s₀ w) (left_mem_segment ℝ s₀ w) (right_mem_segment ℝ s₀ w)
    rw [(hΦ_deriv z (hseg_sub hz)).deriv, norm_zero]
  rw [zero_mul] at hnorm_diff
  have hΦ_eq : Φ w = Φ s₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_diff)
  have hΦ_s₀ : Φ s₀ = g s₀ := by dsimp [Φ]; rw [hH0, neg_zero, Complex.exp_zero, mul_one]
  calc
    g w = (g w * Complex.exp (-H w)) * Complex.exp (H w) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Φ s₀ * Complex.exp (H w) := by dsimp [Φ] at hΦ_eq; rw [hΦ_eq]
    _ = g s₀ * Complex.exp (H w) := by rw [hΦ_s₀]

/-- **Cauchy's First-Derivative Estimate on a Closed Disk**: if `f : ℂ → ℂ` is complex
differentiable on `Metric.closedBall w r` (`0 < r`) and satisfies `‖f u‖ ≤ B` on
`Metric.sphere w r`, then `‖deriv f w‖ ≤ B / r`. -/
theorem norm_deriv_le_of_closedBall_bound {f : ℂ → ℂ} {w : ℂ} {r B : ℝ}
    (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (closedBall w r))
    (hbd : ∀ u ∈ sphere w r, ‖f u‖ ≤ B) :
    ‖deriv f w‖ ≤ B / r := by
  have hcauchy := DifferentiableOn.deriv_eq_smul_circleIntegral hr hd
  have hnorm_int :
      ‖∮ u in C(w, r), (1 / (u - w) ^ 2) • f u‖ ≤
        2 * Real.pi * r * (B / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun u hu => ?_
    have hdist : ‖u - w‖ = r := by simpa [mem_sphere, dist_eq_norm] using hu
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hdist]
    calc
      1 / r ^ 2 * ‖f u‖ ≤ 1 / r ^ 2 * B :=
        mul_le_mul_of_nonneg_left (hbd u hu) (by positivity)
      _ = B / r ^ 2 := by ring
  rw [hcauchy] at hnorm_int
  have h2pi_lhs : ‖(2 * (Real.pi : ℂ) * Complex.I) • deriv f w‖ =
      (2 * Real.pi) * ‖deriv f w‖ := by
    rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [h2pi_lhs] at hnorm_int
  have h2pi_rhs : 2 * Real.pi * r * (B / r ^ 2) = (2 * Real.pi) * (B / r) := by
    field_simp [hr.ne']
  rw [h2pi_rhs] at hnorm_int
  exact le_of_mul_le_mul_left hnorm_int Real.two_pi_pos

/-- **Landau's Borel–Carathéodory Holomorphic Logarithmic-Derivative & Lower-Bound Theorem**:
if `g : ℂ → ℂ` is complex differentiable and nonvanishing on `Metric.ball s₀ R` (`0 < R`), and
satisfies `‖g w / g s₀‖ ≤ Real.exp M` (`0 < M`) on `Metric.ball s₀ R`, then for every
`w ∈ Metric.closedBall s₀ ((3 / 4) * R)`:
1. `‖(g w)⁻¹‖ ≤ ‖(g s₀)⁻¹‖ * Real.exp (6 * M)`, and
2. `‖deriv g w / g w‖ ≤ 112 * M / R`. -/
theorem landau_logDeriv_and_inv_bound_on_ball {g : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ g (ball s₀ R))
    (hnz : ∀ u ∈ ball s₀ R, g u ≠ 0)
    (hgrowth : ∀ u ∈ ball s₀ R, ‖g u / g s₀‖ ≤ Real.exp M) :
    ∀ w ∈ closedBall s₀ ((3 / 4) * R),
      ‖(g w)⁻¹‖ ≤ ‖(g s₀)⁻¹‖ * Real.exp (6 * M) ∧
        ‖deriv g w / g w‖ ≤ 112 * M / R := by
  obtain ⟨H, hH0, hH_deriv, hH_exp⟩ := exists_holomorphic_log_on_ball hR hd hnz
  have hgs₀_ne : g s₀ ≠ 0 := hnz s₀ (mem_ball_self hR)
  -- Upper bound `(H u).re ≤ M` on `ball s₀ R`.
  have hH_re : ∀ u ∈ ball s₀ R, (H u).re ≤ M := by
    intro u hu
    have hexp_eq : Complex.exp (H u) = g u / g s₀ := by
      rw [hH_exp u hu, mul_div_cancel_left₀ _ hgs₀_ne]
    have hnorm_exp : Real.exp (H u).re ≤ Real.exp M := by
      rw [← Complex.norm_exp, hexp_eq]
      exact hgrowth u hu
    exact Real.exp_le_exp.mp hnorm_exp
  -- Apply `Complex.borelCaratheodory_zero` to `z ↦ H (s₀ + z)` on `ball 0 R`.
  let f : ℂ → ℂ := fun z => H (s₀ + z)
  have hf_diff : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hmem : s₀ + z ∈ ball s₀ R := by
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hz
    exact ((hH_deriv (s₀ + z) hmem).comp z ((hasDerivAt_id z).const_add s₀)).differentiableAt.differentiableWithinAt
  have hf_maps : Set.MapsTo f (ball 0 R) {z : ℂ | z.re ≤ M} := by
    intro z hz
    have hmem : s₀ + z ∈ ball s₀ R := by
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hz
    exact hH_re (s₀ + z) hmem
  have hf0 : f 0 = 0 := by dsimp [f]; rw [add_zero, hH0]
  have hH_bc : ∀ u ∈ ball s₀ R, ‖H u‖ ≤ 2 * M * ‖u - s₀‖ / (R - ‖u - s₀‖) := by
    intro u hu
    have hz_mem : u - s₀ ∈ ball 0 R := by
      rw [mem_ball_zero_iff]
      simpa [mem_ball, dist_eq_norm] using hu
    have hbc := Complex.borelCaratheodory_zero hM hf_diff hf_maps hR hz_mem hf0
    have hfu : f (u - s₀) = H u := by dsimp [f]; rw [add_sub_cancel]
    rwa [hfu] at hbc
  -- Deduce `‖H u‖ ≤ 6 * M` on `closedBall s₀ ((3/4)*R)` and `‖H u‖ ≤ 14 * M` on `closedBall s₀ ((7/8)*R)`.
  have hH_le_6M : ∀ u ∈ closedBall s₀ ((3 / 4) * R), ‖H u‖ ≤ 6 * M := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have hu_ball : u ∈ ball s₀ R := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hdenom_pos : 0 < R - ‖u - s₀‖ := by linarith
    have hbc := hH_bc u hu_ball
    have hfrac : 2 * M * ‖u - s₀‖ / (R - ‖u - s₀‖) ≤ 6 * M := by
      rw [div_le_iff₀ hdenom_pos]
      nlinarith
    exact hbc.trans hfrac
  have hH_le_14M : ∀ u ∈ closedBall s₀ ((7 / 8) * R), ‖H u‖ ≤ 14 * M := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have hu_ball : u ∈ ball s₀ R := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hdenom_pos : 0 < R - ‖u - s₀‖ := by linarith
    have hbc := hH_bc u hu_ball
    have hfrac : 2 * M * ‖u - s₀‖ / (R - ‖u - s₀‖) ≤ 14 * M := by
      rw [div_le_iff₀ hdenom_pos]
      nlinarith
    exact hbc.trans hfrac
  intro w hw
  have hw_ball : w ∈ ball s₀ R := by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]; linarith
  constructor
  · -- 1. Quantitative reciprocal bound `‖(g w)⁻¹‖ ≤ ‖(g s₀)⁻¹‖ * exp (6 * M)`.
    have hgw_inv : (g w)⁻¹ = (g s₀)⁻¹ * Complex.exp (-H w) := by
      rw [hH_exp w hw_ball, mul_inv, ← Complex.exp_neg]
    rw [hgw_inv, norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : (-H w).re ≤ ‖H w‖ := by
      calc
        (-H w).re ≤ |(-H w).re| := le_abs_self _
        _ ≤ ‖-H w‖ := Complex.abs_re_le_norm (-H w)
        _ = ‖H w‖ := norm_neg _
    exact hre.trans (hH_le_6M w hw)
  · -- 2. Cauchy derivative bound on `closedBall w (R / 8) ⊆ closedBall s₀ ((7/8) * R)`.
    have hsub_78 : closedBall w (R / 8) ⊆ closedBall s₀ ((7 / 8) * R) := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm] at hu hw ⊢
      have htri : ‖u - s₀‖ ≤ ‖u - w‖ + ‖w - s₀‖ := by
        simpa using norm_add_le (u - w) (w - s₀)
      linarith
    have hH_diff_ball : DifferentiableOn ℂ H (ball s₀ R) :=
      fun u hu => (hH_deriv u hu).differentiableAt.differentiableWithinAt
    have hsub_open : closedBall w (R / 8) ⊆ ball s₀ R := by
      intro u hu
      have h78 := hsub_78 hu
      rw [mem_closedBall, dist_eq_norm] at h78
      rw [mem_ball, dist_eq_norm]; linarith
    have hcauchy := norm_deriv_le_of_closedBall_bound
      (by linarith : 0 < R / 8)
      (hH_diff_ball.mono hsub_open)
      (fun u hu => hH_le_14M u (hsub_78 (sphere_subset_closedBall hu)))
    rw [(hH_deriv w hw_ball).deriv] at hcauchy
    calc
      ‖deriv g w / g w‖ ≤ (14 * M) / (R / 8) := hcauchy
      _ = 112 * M / R := by ring

/-! ### Section 2: Explicit Polynomial-Log Reciprocal & Logarithmic-Derivative Bounds for `LFunction χ` -/

/-- **Uniform Right-Half-Plane Reciprocal Bound for `DirichletCharacter.LFunction χ`**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** `χ : DirichletCharacter ℂ q`, and **every**
`s : ℂ` with `1 < s.re`,
`‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1)`. -/
theorem norm_inv_LFunction_le_of_one_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  let f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))
  have hprod : DirichletCharacter.LFunction χ s * LSeries f s = 1 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hinv_eq : (DirichletCharacter.LFunction χ s)⁻¹ = LSeries f s := by
    have hne : DirichletCharacter.LFunction χ s ≠ 0 := fun h0 => by simp [h0] at hprod
    exact inv_eq_of_mul_eq_one_right hprod
  rw [hinv_eq]
  have hf_sum : LSeriesSummable f s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hre_gt : 1 < (s.re : ℂ).re := by simpa using hs
  have h1_sum : LSeriesSummable (1 : ℕ → ℂ) (s.re : ℂ) := LSeriesSummable_one_iff.mpr hre_gt
  have hpt : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [Complex.ofReal_re]
    split_ifs with hn0
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp [f]
      rw [norm_mul, norm_one]
      have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
      have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      nlinarith [norm_nonneg (χ (n : ZMod q)), norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
  have htsum_le : ∑' n : ℕ, ‖LSeries.term f s n‖ ≤
      ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ :=
    Summable.tsum_le_tsum hpt hf_sum.norm h1_sum.norm
  have hzeta_eq :
      ((∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ : ℝ) : ℂ) =
        riemannZeta (s.re : ℂ) := by
    rw [← LSeries_one_eq_riemannZeta hre_gt, LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [LSeries.norm_term_eq, LSeries.term_def]
    split_ifs with hn0
    · simp
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      simp only [Pi.one_apply, norm_one, Complex.ofReal_re, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast]
  have hzeta_norm :
      ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ = ‖riemannZeta (s.re : ℂ)‖ := by
    have hnn : 0 ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    have hn := congrArg norm hzeta_eq
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hn
  have hx_pos : 0 < s.re - 1 := sub_pos.mpr hs
  have hs_split : (s.re : ℂ) = 1 + ((s.re - 1 : ℝ) : ℂ) := by push_cast; ring
  calc
    ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hf_sum.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ := htsum_le
    _ = ‖riemannZeta (s.re : ℂ)‖ := hzeta_norm
    _ = ‖riemannZeta (1 + ((s.re - 1 : ℝ) : ℂ))‖ := by rw [hs_split]
    _ ≤ 1 + 1 / (s.re - 1) := norm_riemannZeta_one_add_le hx_pos

private lemma sum_Icc_vonMangoldt_isBigO :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, (Λ k : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨15 / 8, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n _
  have hnn : 0 ≤ ∑ k ∈ Icc 1 n, (Λ k : ℝ) :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hnn,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  have hpsi_eq : ∑ k ∈ Icc 1 n, (Λ k : ℝ) = Chebyshev.psi (n : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hsplit : Icc 0 n = insert 0 (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hpsi_eq]
  exact chebyshev_psi_nat_le_fifteen_eighths n

/-- **Uniform First-Order Pole Bound on `‖deriv (LFunction χ) s / LFunction χ s‖` for `1 < s.re`**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** `χ : DirichletCharacter ℂ q`, and **every**
`s : ℂ` with `1 < s.re`,
`‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
  (15 / 8) * (1 + 1 / (s.re - 1))`. -/
theorem norm_logDeriv_LFunction_le_of_one_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      (15 / 8 : ℝ) * (1 + 1 / (s.re - 1)) := by
  let f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (Λ n : ℂ))
  have hlogDeriv_eq :
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
        LSeries f s := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm
  have hnorm_eq :
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ =
        ‖LSeries f s‖ := by
    rw [← norm_neg, ← neg_div, hlogDeriv_eq]
  rw [hnorm_eq]
  have hf_sum : LSeriesSummable f s := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hre_gt : 1 < (s.re : ℂ).re := by simpa using hs
  have hΛ_sum : LSeriesSummable (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hre_gt
  have hpt : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [Complex.ofReal_re]
    split_ifs with hn0
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp [f]
      rw [norm_mul]
      calc
        ‖χ (n : ZMod q)‖ * ‖(Λ n : ℂ)‖ ≤ 1 * ‖(Λ n : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (norm_nonneg _)
        _ = ‖(Λ n : ℂ)‖ := one_mul _
  have htsum_le :
      ∑' n : ℕ, ‖LSeries.term f s n‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) n‖ :=
    Summable.tsum_le_tsum hpt hf_sum.norm hΛ_sum.norm
  have hΛ_eq :
      ((∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) n‖ : ℝ) : ℂ) =
        LSeries (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [LSeries.norm_term_eq, LSeries.term_def]
    split_ifs with hn0
    · simp
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hΛ_nn : 0 ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
      simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ_nn,
        Complex.ofReal_div, Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast]
  have hΛ_norm :
      ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) n‖ =
        ‖LSeries (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ)‖ := by
    have hnn : 0 ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    have hn := congrArg norm hΛ_eq
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hn
  -- Evaluate `LSeries Λ (s.re : ℂ)` via `LSeries_eq_mul_integral_of_nonneg` and bound via `ψ(⌊t⌋) ≤ (15/8) t`.
  have hmellin := LSeries_eq_mul_integral_of_nonneg (fun n => Λ n) zero_le_one hre_gt
    sum_Icc_vonMangoldt_isBigO (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hrpow_int : IntegrableOn (fun t : ℝ => (15 / 8 : ℝ) * t ^ (-s.re)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul (15 / 8)
  have hint_norm :
      ‖∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Icc 1 (Nat.floor t), (Λ k : ℂ)) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖ ≤
        (15 / 8 : ℝ) * (1 / (s.re - 1)) := by
    have hbound :
        ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (1 : ℝ)),
          ‖(∑ k ∈ Icc 1 (Nat.floor t), (Λ k : ℂ)) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖ ≤
            (15 / 8 : ℝ) * t ^ (-s.re) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre_exp : (-((s.re : ℂ) + 1)).re = -(s.re + 1) := by simp
      rw [hre_exp, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
      have hpsi_t : ∑ k ∈ Icc 1 (Nat.floor t), (Λ k : ℝ) ≤ (15 / 8 : ℝ) * t := by
        have h1 : ∑ k ∈ Icc 1 (Nat.floor t), (Λ k : ℝ) = Chebyshev.psi (Nat.floor t : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          have hsplit : Icc 0 (Nat.floor t) = insert 0 (Icc 1 (Nat.floor t)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hsplit, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
        rw [h1]
        calc
          Chebyshev.psi (Nat.floor t : ℝ) ≤ (15 / 8 : ℝ) * (Nat.floor t : ℝ) :=
            chebyshev_psi_nat_le_fifteen_eighths (Nat.floor t)
          _ ≤ (15 / 8 : ℝ) * t :=
            mul_le_mul_of_nonneg_left (Nat.floor_le ht_pos.le) (by norm_num)
      calc
        (∑ k ∈ Icc 1 (Nat.floor t), (Λ k : ℝ)) * t ^ (-(s.re + 1))
            ≤ ((15 / 8 : ℝ) * t) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right hpsi_t (Real.rpow_nonneg ht_pos.le _)
        _ = (15 / 8 : ℝ) * (t ^ (1 : ℝ) * t ^ (-(s.re + 1))) := by rw [Real.rpow_one]; ring
        _ = (15 / 8 : ℝ) * t ^ (-s.re) := by
              rw [← Real.rpow_add ht_pos]
              congr 2; ring
    calc
      ‖∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), (Λ k : ℂ)) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖
          ≤ ∫ t in Set.Ioi (1 : ℝ), (15 / 8 : ℝ) * t ^ (-s.re) :=
            norm_integral_le_of_norm_le hrpow_int hbound
      _ = (15 / 8 : ℝ) * ∫ t in Set.Ioi (1 : ℝ), t ^ (-s.re) := integral_const_mul _ _
      _ = (15 / 8 : ℝ) * (1 / (s.re - 1)) := by
            rw [integral_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one,
              Real.one_rpow]
            congr 1
            have h1 : -s.re + 1 ≠ 0 := by linarith
            have h2 : s.re - 1 ≠ 0 := by linarith
            field_simp [h1, h2]
            ring
  have hre_pos : 0 < s.re := lt_trans zero_lt_one hs
  have hsub_ne : s.re - 1 ≠ 0 := (sub_pos.mpr hs).ne'
  calc
    ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hf_sum.norm
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ) n‖ := htsum_le
    _ = ‖LSeries (fun n : ℕ => (Λ n : ℂ)) (s.re : ℂ)‖ := hΛ_norm
    _ = s.re * ‖∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 (Nat.floor t), (Λ k : ℂ)) * (t : ℂ) ^ (-((s.re : ℂ) + 1))‖ := by
          rw [hmellin, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos]
    _ ≤ s.re * ((15 / 8 : ℝ) * (1 / (s.re - 1))) :=
          mul_le_mul_of_nonneg_left hint_norm hre_pos.le
    _ = (15 / 8 : ℝ) * (1 + 1 / (s.re - 1)) := by field_simp [hsub_ne]; ring

/-- **Unconditional Polynomial-Log Bounds for `‖(LFunction χ s)⁻¹‖` and
`‖deriv (LFunction χ) s / LFunction χ s‖` Across the Critical-Strip Zero-Free Region**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** nontrivial `χ : DirichletCharacter ℂ q`
(`χ ≠ 1`), and **every** `s : ℂ`, setting
`ℒ := 1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)` and
`δ := (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9`, if
`χ ^ 2 ≠ 1 ∨ 3 / ℒ ≤ |s.im|` and `1 - (1 / 4 : ℝ) * δ ≤ s.re`, then:
1. `‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 5 * 10 ^ 12 * Real.exp 288 * ℒ ^ 69`, and
2. `‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      9 * 10 ^ 15 * ℒ ^ 10`. -/
theorem norm_inv_and_logDeriv_LFunction_le_polylog_of_strip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hquad_or_im :
      χ ^ 2 ≠ 1 ∨
        3 / (1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)) ≤ |s.im|)
    (hs_strip :
      1 - (1 / 4 : ℝ) *
          ((1 / (10 ^ 12 : ℝ)) /
            (1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)) ^ 9) ≤ s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤
        5 * (10 ^ 12 : ℝ) * Real.exp 288 *
          (1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)) ^ 69 ∧
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        9 * (10 ^ 15 : ℝ) *
          (1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)) ^ 10 := by
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨V, hV_eq⟩ : ∃ V₀ : ℕ, V₀ = q * (Nat.ceil |s.im| + 10) := ⟨_, rfl⟩
  rw [← hV_eq] at hquad_or_im hs_strip ⊢
  obtain ⟨ℒ, hℒ_eq⟩ : ∃ L : ℝ, L = 1 + Real.log (V : ℝ) := ⟨_, rfl⟩
  rw [← hℒ_eq] at hquad_or_im hs_strip ⊢
  obtain ⟨δ, hδ_eq⟩ : ∃ d : ℝ, d = (1 / (10 ^ 12 : ℝ)) / ℒ ^ 9 := ⟨_, rfl⟩
  rw [← hδ_eq] at hs_strip
  have hV_ge1 : 1 ≤ V := by rw [hV_eq]; exact Nat.mul_pos hq_pos (by omega)
  have hℒ_ge1 : 1 ≤ ℒ := by
    rw [hℒ_eq]
    have h1 : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV_ge1
    linarith [Real.log_nonneg h1]
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le zero_lt_one hℒ_ge1
  have hℒ9_ge1 : 1 ≤ ℒ ^ 9 := one_le_pow₀ hℒ_ge1
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le_small : δ ≤ 1 / (10 ^ 12 : ℝ) := by
    rw [hδ_eq]
    exact div_le_self (by norm_num) hℒ9_ge1
  by_cases hs_right : 1 + (1 / 4 : ℝ) * δ ≤ s.re
  · -- Right of `1 + (1/4) δ`: direct Dirichlet-series bounds apply without Borel–Carathéodory.
    have hs_gt1 : 1 < s.re := by linarith
    have hinv_sub : 1 / (s.re - 1) ≤ 4 / δ := by
      rw [div_le_div_iff₀ (sub_pos.mpr hs_gt1) hδ_pos]
      linarith
    have h4δ : 1 + 4 / δ ≤ 5 * (10 ^ 12 : ℝ) * ℒ ^ 9 := by
      have h1 : 4 / δ = 4 * (10 ^ 12 : ℝ) * ℒ ^ 9 := by
        rw [hδ_eq]; field_simp [(pow_pos hℒ_pos 9).ne']
      rw [h1]
      nlinarith [hℒ9_ge1]
    constructor
    · have h1 : ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 5 * (10 ^ 12 : ℝ) * ℒ ^ 9 := by
        have hraw := norm_inv_LFunction_le_of_one_lt_re χ hs_gt1
        linarith
      have hexp_ge1 : 1 ≤ Real.exp 288 := Real.one_le_exp (by norm_num)
      have hpow_le : ℒ ^ 9 ≤ ℒ ^ 69 := pow_le_pow_right₀ hℒ_ge1 (by decide)
      calc
        ‖(DirichletCharacter.LFunction χ s)⁻¹‖
            ≤ 5 * (10 ^ 12 : ℝ) * ℒ ^ 9 := h1
        _ ≤ 5 * (10 ^ 12 : ℝ) * (Real.exp 288 * ℒ ^ 69) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              calc
                ℒ ^ 9 = 1 * ℒ ^ 9 := (one_mul _).symm
                _ ≤ Real.exp 288 * ℒ ^ 69 :=
                  mul_le_mul hexp_ge1 hpow_le (pow_nonneg hℒ_pos.le 9) (Real.exp_nonneg _)
        _ = 5 * (10 ^ 12 : ℝ) * Real.exp 288 * ℒ ^ 69 := by ring
    · have h1 :
          ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
            (15 / 8 : ℝ) * (5 * (10 ^ 12 : ℝ) * ℒ ^ 9) := by
        have hraw := norm_logDeriv_LFunction_le_of_one_lt_re χ hs_gt1
        linarith
      have hpow_le : ℒ ^ 9 ≤ ℒ ^ 10 := pow_le_pow_right₀ hℒ_ge1 (by decide)
      calc
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
            ≤ (15 / 8 : ℝ) * (5 * (10 ^ 12 : ℝ) * ℒ ^ 9) := h1
        _ ≤ 9 * (10 ^ 15 : ℝ) * ℒ ^ 10 := by
              nlinarith [mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 9 * 10 ^ 15),
                pow_nonneg hℒ_pos.le 9]
  · -- Critical-strip collar `1 - (1/4) δ ≤ s.re < 1 + (1/4) δ`: apply Landau on `ball s₀ R`.
    push Not at hs_right
    let s₀ : ℂ := ((1 + (1 / 4 : ℝ) * δ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
    let R : ℝ := (3 / 4 : ℝ) * δ
    let M : ℝ := 48 + 10 * Real.log ℒ
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hM_pos : 0 < M := by
      dsimp [M]
      linarith [Real.log_nonneg hℒ_ge1]
    have hs₀_re : s₀.re = 1 + (1 / 4 : ℝ) * δ := by dsimp [s₀]; simp
    have hs₀_im : s₀.im = s.im := by dsimp [s₀]; simp
    -- 1. `s ∈ closedBall s₀ ((3 / 4) * R)`.
    have hs_mem : s ∈ closedBall s₀ ((3 / 4) * R) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : s - s₀ = ((s.re - (1 + (1 / 4 : ℝ) * δ) : ℝ) : ℂ) := by
        dsimp [s₀]
        nth_rw 1 [← Complex.re_add_im s]
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      dsimp [R]; linarith
    -- 2. Nonvanishing of `LFunction χ` on `ball s₀ R` via `LFunction_ne_zero_of_polylog_strip`.
    have hnz_ball : ∀ u ∈ ball s₀ R, DirichletCharacter.LFunction χ u ≠ 0 := by
      intro u hu
      rw [mem_ball, dist_eq_norm] at hu
      have hu_re_diff : |u.re - s₀.re| < R :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - s₀)) hu
      have hu_im_diff : |u.im - s.im| < R :=
        lt_of_le_of_lt (by simpa [hs₀_im] using Complex.abs_im_le_norm (u - s₀)) hu
      have hu_re_gt : 1 - (1 / 2 : ℝ) * δ < u.re := by
        have h1 := (abs_lt.mp hu_re_diff).1
        rw [hs₀_re] at h1
        dsimp [R] at h1; linarith
      have hR_lt1 : R < 1 := by dsimp [R]; linarith
      have hu_im_le : |u.im| ≤ |s.im| + 1 := by
        have htri : |u.im| ≤ |s.im| + |u.im - s.im| := by
          have := abs_add_le s.im (u.im - s.im)
          simpa using this
        linarith
      have hceil_im : Nat.ceil |u.im| + 8 ≤ Nat.ceil |s.im| + 10 := by
        have h1 : Nat.ceil |u.im| ≤ Nat.ceil |s.im| + 1 := by
          refine Nat.ceil_le.mpr ?_
          push_cast
          linarith [Nat.le_ceil |s.im|]
        omega
      set V_u : ℕ := q * (Nat.ceil |u.im| + 8)
      set ℒ_u : ℝ := 1 + Real.log (V_u : ℝ)
      have hVu_ge1 : 1 ≤ V_u := Nat.mul_pos hq_pos (by omega)
      have hℒu_ge1 : 1 ≤ ℒ_u := by
        dsimp [ℒ_u]
        have h1 : (1 : ℝ) ≤ (V_u : ℝ) := Nat.one_le_cast.mpr hVu_ge1
        linarith [Real.log_nonneg h1]
      have hℒu_pos : 0 < ℒ_u := lt_of_lt_of_le zero_lt_one hℒu_ge1
      have hℒu_le_ℒ : ℒ_u ≤ ℒ := by
        dsimp [ℒ_u]; rw [hℒ_eq]
        have hVu_le : (V_u : ℝ) ≤ (V : ℝ) := by
          rw [hV_eq]; exact Nat.cast_le.mpr (Nat.mul_le_mul_left q hceil_im)
        linarith [Real.log_le_log (Nat.cast_pos.mpr hVu_ge1) hVu_le]
      have hδ_le_u : δ ≤ (1 / (10 ^ 12 : ℝ)) / ℒ_u ^ 9 := by
        rw [hδ_eq]
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hℒu_pos 9)
          (pow_le_pow_left₀ hℒu_pos.le hℒu_le_ℒ 9)
      have hu_strip : 1 - (1 / (10 ^ 12 : ℝ)) / ℒ_u ^ 9 ≤ u.re := by linarith
      have hu_quad_or_im : χ ^ 2 ≠ 1 ∨ 1 / ℒ_u ≤ |u.im| := by
        rcases hquad_or_im with hnq | him_ge
        · exact Or.inl hnq
        · right
          have hℒ_le_2ℒu : ℒ ≤ 2 * ℒ_u := by
            have hs_im_le_u : |s.im| ≤ |u.im| + 1 := by
              have htri := abs_add_le u.im (s.im - u.im)
              rw [add_sub_cancel, abs_sub_comm] at htri
              linarith
            have hceil_rev : Nat.ceil |s.im| ≤ Nat.ceil |u.im| + 1 := by
              refine Nat.ceil_le.mpr ?_
              push_cast
              linarith [Nat.le_ceil |u.im|]
            have hV_le_sq : V ≤ V_u ^ 2 := by
              rw [hV_eq]; dsimp [V_u]
              have h1 : Nat.ceil |s.im| + 10 ≤ 2 * (Nat.ceil |u.im| + 8) := by omega
              have h2 : 2 ≤ q * (Nat.ceil |u.im| + 8) := by
                have : 1 * 8 ≤ q * (Nat.ceil |u.im| + 8) :=
                  Nat.mul_le_mul hq_pos (by omega : 8 ≤ Nat.ceil |u.im| + 8)
                omega
              calc
                q * (Nat.ceil |s.im| + 10)
                    ≤ q * (2 * (Nat.ceil |u.im| + 8)) := Nat.mul_le_mul_left q h1
                _ = 2 * (q * (Nat.ceil |u.im| + 8)) := by ring
                _ ≤ (q * (Nat.ceil |u.im| + 8)) * (q * (Nat.ceil |u.im| + 8)) :=
                      Nat.mul_le_mul_right _ h2
                _ = (q * (Nat.ceil |u.im| + 8)) ^ 2 := (sq _).symm
            have hVR : (V : ℝ) ≤ (V_u : ℝ) ^ 2 := by exact_mod_cast hV_le_sq
            have hlogV : Real.log (V : ℝ) ≤ 2 * Real.log (V_u : ℝ) := by
              have hl := Real.log_le_log (Nat.cast_pos.mpr hV_ge1) hVR
              rw [Real.log_pow] at hl
              push_cast at hl
              exact hl
            rw [hℒ_eq]; dsimp [ℒ_u]; linarith
          have hinv_ℒu : 1 / ℒ_u ≤ 2 / ℒ := by
            rw [div_le_div_iff₀ hℒu_pos hℒ_pos]
            linarith
          have hR_le_inv : R ≤ 1 / (2 * ℒ) := by
            have hℒ_le9 : ℒ ≤ ℒ ^ 9 := by
              nth_rw 1 [← pow_one ℒ]
              exact pow_le_pow_right₀ hℒ_ge1 (by decide)
            dsimp [R]; rw [hδ_eq]
            rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hℒ_pos 9) (by positivity)]
            nlinarith
          have him_u_ge : 2 / ℒ ≤ |u.im| := by
            have htri : |s.im| ≤ |u.im| + |u.im - s.im| := by
              have := abs_add_le u.im (s.im - u.im)
              rwa [add_sub_cancel, abs_sub_comm] at this
            have hhalf : 1 / (2 * ℒ) = (1 / 2 : ℝ) * (1 / ℒ) := by field_simp [hℒ_pos.ne']
            have htwo : 2 / ℒ = 2 * (1 / ℒ) := by ring
            have hthree : 3 / ℒ = 3 * (1 / ℒ) := by ring
            linarith
          exact hinv_ℒu.trans him_u_ge
      exact LFunction_ne_zero_of_polylog_strip hχ hu_quad_or_im hu_strip
    -- 3. Growth bound `‖LFunction χ u / LFunction χ s₀‖ ≤ Real.exp M` on `ball s₀ R`.
    have hs₀_inv_le : ‖(DirichletCharacter.LFunction χ s₀)⁻¹‖ ≤ 5 * (10 ^ 12 : ℝ) * ℒ ^ 9 := by
      have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; linarith
      have h1 := norm_inv_LFunction_le_of_one_lt_re χ hs₀_gt1
      have hsub : s₀.re - 1 = (1 / 4 : ℝ) * δ := by rw [hs₀_re]; ring
      rw [hsub] at h1
      have hdiv : 1 / ((1 / 4 : ℝ) * δ) = 4 * (10 ^ 12 : ℝ) * ℒ ^ 9 := by
        rw [hδ_eq]; field_simp [(pow_pos hℒ_pos 9).ne']
      rw [hdiv] at h1
      nlinarith [h1, hℒ9_ge1]
    have hgrowth_ball : ∀ u ∈ ball s₀ R,
        ‖DirichletCharacter.LFunction χ u / DirichletCharacter.LFunction χ s₀‖ ≤ Real.exp M := by
      intro u hu
      rw [mem_ball, dist_eq_norm] at hu
      have hu_re_diff : |u.re - s₀.re| < R :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - s₀)) hu
      have hu_im_diff : |u.im - s.im| < R :=
        lt_of_le_of_lt (by simpa [hs₀_im] using Complex.abs_im_le_norm (u - s₀)) hu
      have hu_re_lo : 1 - (1 / 2 : ℝ) * δ < u.re := by
        have h1 := (abs_lt.mp hu_re_diff).1
        rw [hs₀_re] at h1; dsimp [R] at h1; linarith
      have hu_re_hi : u.re < 1 + δ := by
        have h1 := (abs_lt.mp hu_re_diff).2
        rw [hs₀_re] at h1; dsimp [R] at h1; linarith
      have hu_re_half : (1 / 2 : ℝ) ≤ u.re := by linarith
      have hu_norm_le : ‖u‖ ≤ |s.im| + 3 := by
        have h1 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
        have h2 : |u.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h3 : |u.im| ≤ |s.im| + 1 := by
          have htri := abs_add_le s.im (u.im - s.im)
          simp only [add_sub_cancel] at htri
          dsimp [R] at hu_im_diff; linarith
        linarith
      set U_u : ℕ := q * (Nat.ceil ‖u‖ + 4)
      have hceil_norm : Nat.ceil ‖u‖ + 4 ≤ Nat.ceil |s.im| + 10 := by
        have h1 : Nat.ceil ‖u‖ ≤ Nat.ceil |s.im| + 3 := by
          refine Nat.ceil_le.mpr ?_
          push_cast
          linarith [Nat.le_ceil |s.im|]
        omega
      have hUu_ge1 : 1 ≤ U_u := Nat.mul_pos hq_pos (by omega)
      have hLu_ge1 : 1 ≤ 1 + Real.log (U_u : ℝ) := by
        have h1 : (1 : ℝ) ≤ (U_u : ℝ) := Nat.one_le_cast.mpr hUu_ge1
        linarith [Real.log_nonneg h1]
      have hLu_le_ℒ : 1 + Real.log (U_u : ℝ) ≤ ℒ := by
        rw [hℒ_eq]
        have hUu_le : (U_u : ℝ) ≤ (V : ℝ) := by
          rw [hV_eq]; exact Nat.cast_le.mpr (Nat.mul_le_mul_left q hceil_norm)
        linarith [Real.log_le_log (Nat.cast_pos.mpr hUu_ge1) hUu_le]
      have hu_strip_U : 1 - 1 / (1 + Real.log (U_u : ℝ)) ≤ u.re := by
        have h1 : (1 / 2 : ℝ) * δ ≤ 1 / (1 + Real.log (U_u : ℝ)) := by
          have hLu_le9 : 1 + Real.log (U_u : ℝ) ≤ ℒ ^ 9 :=
            hLu_le_ℒ.trans (by nth_rw 1 [← pow_one ℒ]; exact pow_le_pow_right₀ hℒ_ge1 (by decide))
          rw [hδ_eq]
          rw [mul_div_assoc',
            div_le_div_iff₀ (pow_pos hℒ_pos 9) (lt_of_lt_of_le zero_lt_one hLu_ge1)]
          nlinarith
        linarith
      have hLu_bound : ‖DirichletCharacter.LFunction χ u‖ ≤ 15 * ℒ :=
        (norm_LFunction_le_log_of_nontriv hχ hu_re_half hu_strip_U).trans
          (mul_le_mul_of_nonneg_left hLu_le_ℒ (by norm_num))
      have hexp_M_ge : 75 * (10 ^ 12 : ℝ) * ℒ ^ 10 ≤ Real.exp M := by
        dsimp [M]
        rw [Real.exp_add, show (10 : ℝ) * Real.log ℒ = ((10 : ℕ) : ℝ) * Real.log ℒ by norm_num,
          Real.exp_nat_mul, Real.exp_log hℒ_pos]
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
          have h := Real.add_one_le_exp (1 : ℝ); linarith
        have hexp48 : (2 : ℝ) ^ 48 ≤ Real.exp 48 := by
          rw [show (48 : ℝ) = ((48 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) hexp1 48
        have h75 : (75 * (10 ^ 12 : ℝ)) ≤ (2 : ℝ) ^ 48 := by norm_num
        exact mul_le_mul_of_nonneg_right (h75.trans hexp48) (pow_nonneg hℒ_pos.le 10)
      rw [div_eq_mul_inv, norm_mul]
      calc
        ‖DirichletCharacter.LFunction χ u‖ * ‖(DirichletCharacter.LFunction χ s₀)⁻¹‖
            ≤ (15 * ℒ) * (5 * (10 ^ 12 : ℝ) * ℒ ^ 9) :=
              mul_le_mul hLu_bound hs₀_inv_le (norm_nonneg _) (by positivity)
        _ = 75 * (10 ^ 12 : ℝ) * ℒ ^ 10 := by
              rw [show (15 * ℒ) * (5 * (10 ^ 12 : ℝ) * ℒ ^ 9) =
                75 * (10 ^ 12 : ℝ) * (ℒ ^ 9 * ℒ) by ring, ← pow_succ]
        _ ≤ Real.exp M := hexp_M_ge
    -- 4. Apply `landau_logDeriv_and_inv_bound_on_ball` at `w = s`.
    obtain ⟨hinv_s, hlogDeriv_s⟩ :=
      landau_logDeriv_and_inv_bound_on_ball hR_pos hM_pos
        (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
        hnz_ball hgrowth_ball s hs_mem
    constructor
    · have hexp_6M : Real.exp (6 * M) = Real.exp 288 * ℒ ^ 60 := by
        dsimp [M]
        rw [show 6 * (48 + 10 * Real.log ℒ) = 288 + ((60 : ℕ) : ℝ) * Real.log ℒ by
          push_cast; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log hℒ_pos]
      rw [hexp_6M] at hinv_s
      calc
        ‖(DirichletCharacter.LFunction χ s)⁻¹‖
            ≤ ‖(DirichletCharacter.LFunction χ s₀)⁻¹‖ * (Real.exp 288 * ℒ ^ 60) := hinv_s
        _ ≤ (5 * (10 ^ 12 : ℝ) * ℒ ^ 9) * (Real.exp 288 * ℒ ^ 60) :=
              mul_le_mul_of_nonneg_right hs₀_inv_le (by positivity)
        _ = 5 * (10 ^ 12 : ℝ) * Real.exp 288 * (ℒ ^ 9 * ℒ ^ 60) := by ring
        _ = 5 * (10 ^ 12 : ℝ) * Real.exp 288 * ℒ ^ 69 := by rw [← pow_add]
    · have hM_le_58 : M ≤ 58 * ℒ := by
        dsimp [M]
        have hlog_le : Real.log ℒ ≤ ℒ - 1 := Real.log_le_sub_one_of_pos hℒ_pos
        linarith
      have hR_eq : 112 * M / R ≤ 9 * (10 ^ 15 : ℝ) * ℒ ^ 10 := by
        have h1 : 112 * M / R ≤ 112 * (58 * ℒ) / R :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_58 (by norm_num)) hR_pos.le
        have h2 : 112 * (58 * ℒ) / R = ((112 * 58 * 4 / 3 : ℝ) * (10 ^ 12 : ℝ)) * ℒ ^ 10 := by
          dsimp [R]; rw [hδ_eq]
          have hℒ9_ne : ℒ ^ 9 ≠ 0 := (pow_pos hℒ_pos 9).ne'
          field_simp [hℒ9_ne]
        have h3 : ((112 * 58 * 4 / 3 : ℝ) * (10 ^ 12 : ℝ)) ≤ 9 * (10 ^ 15 : ℝ) := by norm_num
        exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (pow_nonneg hℒ_pos.le 10)))
      exact hlogDeriv_s.trans hR_eq

/-- Direct projection of the critical-strip polynomial-log logarithmic-derivative bound
`‖deriv (LFunction χ) s / LFunction χ s‖ ≤ 9 * 10 ^ 15 * ℒ ^ 10`. -/
theorem norm_logDeriv_LFunction_le_polylog_of_strip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hquad_or_im :
      χ ^ 2 ≠ 1 ∨
        3 / (1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)) ≤ |s.im|)
    (hs_strip :
      1 - (1 / 4 : ℝ) *
          ((1 / (10 ^ 12 : ℝ)) /
            (1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)) ^ 9) ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      9 * (10 ^ 15 : ℝ) *
        (1 + Real.log ((q * (Nat.ceil |s.im| + 10) : ℕ) : ℝ)) ^ 10 :=
  (norm_inv_and_logDeriv_LFunction_le_polylog_of_strip hχ hquad_or_im hs_strip).2

/-! ### Section 3: Twisted Chebyshev Mellin–Abel Identity & Cesàro-Smoothed Unsmoothing to `PolylogOddAPBound 10 36` -/

/-- **Exact Mellin–Abel Representation of `- L'(s, χ) / L(s, χ)` on `1 < s.re`**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** `χ : DirichletCharacter ℂ q`, and **every**
`s : ℂ` with `1 < s.re`,
`- deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
  s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q) * (Λ k : ℂ)) * t ^ (-(s + 1))`. -/
theorem neg_logDeriv_LFunction_eq_mul_mellin_twistedPsi {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Icc 1 (Nat.floor t), χ (k : ZMod q) * (Λ k : ℂ)) * (t : ℂ) ^ (-(s + 1)) := by
  let f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (Λ n : ℂ))
  have hL :
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
        LSeries f s := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs).symm
  rw [hL]
  have hbigO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.trans ?_ sum_Icc_vonMangoldt_isBigO
    refine Asymptotics.isBigO_of_le atTop fun n => ?_
    have hnn1 : 0 ≤ ∑ k ∈ Icc 1 n, ‖f k‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ ∑ k ∈ Icc 1 n, (Λ k : ℝ) :=
      sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnn1, Real.norm_eq_abs, abs_of_nonneg hnn2]
    refine sum_le_sum fun k _ => ?_
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc
      ‖χ (k : ZMod q)‖ * Λ k ≤ 1 * Λ k :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ k)
          ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ k := one_mul _
  exact LSeries_eq_mul_integral' f zero_le_one hs hbigO

/-- **Cesàro-Smoothed Odd-Prime AP Sum `cesaroOddPrimeCountAP X q b`**:
`∑_{t = 1}^{X - 1} oddPrimeCountAP t q b`, whose Mellin/Perron transform carries the absolutely
integrable vertical-line decay factor `(s * (s + 1))⁻¹`. -/
def cesaroOddPrimeCountAP (X q b : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 (X - 1), oddPrimeCountAP t q b

/-- **Exact Linear-Weight Identity for `cesaroOddPrimeCountAP`**:
`cesaroOddPrimeCountAP X q b = ∑_{1 ≤ n ≤ X - 1, n % q = b} (X - n) * oddVonMangoldt n`. -/
theorem cesaroOddPrimeCountAP_eq_weighted_sum (X q b : ℕ) :
    cesaroOddPrimeCountAP X q b =
      ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => n % q = b),
        ((X - n : ℕ) : ℝ) * oddVonMangoldt n := by
  unfold cesaroOddPrimeCountAP oddPrimeCountAP
  have hpt : ∀ t ∈ Icc 1 (X - 1),
      ∑ n ∈ (Icc 1 t).filter (fun n => n % q = b), oddVonMangoldt n =
        ∑ n ∈ (Icc 1 (X - 1)).filter (fun n => n % q = b),
          if n ≤ t then oddVonMangoldt n else 0 := by
    intro t ht
    rcases mem_Icc.mp ht with ⟨_, htX⟩
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_filter, mem_Icc]
    refine ⟨fun ⟨⟨hn1, hnt⟩, hmod⟩ => ⟨⟨⟨hn1, hnt.trans htX⟩, hmod⟩, hnt⟩,
      fun ⟨⟨⟨hn1, _⟩, hmod⟩, hnt⟩ => ⟨⟨hn1, hnt⟩, hmod⟩⟩
  rw [sum_congr rfl hpt, Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rcases mem_Icc.mp (mem_filter.mp hn).1 with ⟨hn1, hnX⟩
  rw [← sum_filter]
  have hfilt : (Icc 1 (X - 1)).filter (fun t => n ≤ t) = Icc n (X - 1) := by
    ext t; simp only [mem_filter, mem_Icc]; omega
  rw [hfilt, sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hlen : X - 1 + 1 - n = X - n := by omega
  rw [hlen]

open scoped Classical in
/-- **Exact Character-Sum Error Decomposition of `cesaroOddPrimeCountAP X q b`**:
for every `q ≥ 1` (`[NeZero q]`), `b < q` (`q.Coprime b`), and `X : ℕ`,
`cesaroOddPrimeCountAP X q b - (1 / φ(q)) * ∑_{1 ≤ n ≤ X - 1, q.Coprime n} (X - n) * oddVonMangoldt n`
equals the real part of
`(1 / φ(q)) * ∑_{χ ≠ 1} χ(b⁻¹) * ∑_{n = 1}^{X - 1} (X - n) * oddVonMangoldt n * χ(n)`. -/
theorem cesaroOddPrimeCountAP_sub_coprimeAvg_eq_nontriv_charSum {q b : ℕ} [NeZero q]
    (hb_lt : b < q) (hb_cop : q.Coprime b) (X : ℕ) :
    cesaroOddPrimeCountAP X q b -
        (1 / (q.totient : ℝ)) *
          ∑ n ∈ (Icc 1 (X - 1)).filter q.Coprime, ((X - n : ℕ) : ℝ) * oddVonMangoldt n =
      ((1 / (q.totient : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          χ ((b : ZMod q)⁻¹) *
            (∑ n ∈ Icc 1 (X - 1),
              (((X - n : ℕ) : ℝ) : ℂ) * (oddVonMangoldt n : ℂ) * χ (n : ZMod q))).re := by
  unfold cesaroOddPrimeCountAP
  have hcop_swap :
      ∑ n ∈ (Icc 1 (X - 1)).filter q.Coprime, ((X - n : ℕ) : ℝ) * oddVonMangoldt n =
        ∑ t ∈ Icc 1 (X - 1), ∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n := by
    have hpt : ∀ t ∈ Icc 1 (X - 1),
        ∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n =
          ∑ n ∈ (Icc 1 (X - 1)).filter q.Coprime,
            if n ≤ t then oddVonMangoldt n else 0 := by
      intro t ht
      rcases mem_Icc.mp ht with ⟨_, htX⟩
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext n
      simp only [mem_filter, mem_Icc]
      refine ⟨fun ⟨⟨hn1, hnt⟩, hcop⟩ => ⟨⟨⟨hn1, hnt.trans htX⟩, hcop⟩, hnt⟩,
        fun ⟨⟨⟨hn1, _⟩, hcop⟩, hnt⟩ => ⟨⟨hn1, hnt⟩, hcop⟩⟩
    rw [sum_congr rfl hpt, Finset.sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rcases mem_Icc.mp (mem_filter.mp hn).1 with ⟨hn1, hnX⟩
    rw [← sum_filter]
    have hfilt : (Icc 1 (X - 1)).filter (fun t => n ≤ t) = Icc n (X - 1) := by
      ext t; simp only [mem_filter, mem_Icc]; omega
    rw [hfilt, sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hlen : X - 1 + 1 - n = X - n := by omega
    rw [hlen]
  rw [hcop_swap, mul_sum, ← sum_sub_distrib]
  simp_rw [oddPrimeCountAP_sub_coprimeAvg_eq_nontriv_charSum hb_lt hb_cop]
  rw [← Complex.re_sum, ← mul_sum, Finset.sum_comm]
  congr 2
  refine sum_congr rfl fun χ _ => ?_
  rw [← mul_sum]
  congr 1
  have hpt_c : ∀ t ∈ Icc 1 (X - 1),
      ∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q) =
        ∑ n ∈ Icc 1 (X - 1), if n ≤ t then (oddVonMangoldt n : ℂ) * χ (n : ZMod q) else 0 := by
    intro t ht
    rcases mem_Icc.mp ht with ⟨_, htX⟩
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext n; simp only [mem_filter, mem_Icc]; omega
  rw [sum_congr rfl hpt_c, Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rcases mem_Icc.mp hn with ⟨hn1, hnX⟩
  rw [← sum_filter]
  have hfilt : (Icc 1 (X - 1)).filter (fun t => n ≤ t) = Icc n (X - 1) := by
    ext t; simp only [mem_filter, mem_Icc]; omega
  rw [hfilt, sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hlen : X - 1 + 1 - n = X - n := by omega
  rw [hlen]
  push_cast; ring

private lemma oddPrimeCountAP_mono (q b : ℕ) : Monotone (fun t : ℕ => oddPrimeCountAP t q b) := by
  intro t₁ t₂ hle
  unfold oddPrimeCountAP
  refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
  · intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hmod⟩
    rcases mem_Icc.mp hnI with ⟨hn1, hnt₁⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnt₁.trans hle⟩, hmod⟩
  · unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]

private lemma oddPrimeCountAP_nonneg (t q b : ℕ) : 0 ≤ oddPrimeCountAP t q b := by
  unfold oddPrimeCountAP
  refine sum_nonneg fun n _ => ?_
  unfold oddVonMangoldt coprimeVonMangoldt
  split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]

/-- **Monotone Finite-Difference Unsmoothing Inequality (`cesaroOddPrimeCountAP → oddPrimeCountAP`)**:
for any `1 ≤ q`, `1 ≤ H`, `0 ≤ E_ces`, and `X : ℕ`, if
`|cesaroOddPrimeCountAP Y q b - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / (2 * (q.totient : ℝ))| ≤ E_ces`
across all `Y ∈ Icc 1 (X + H)`, then for every `t ∈ Icc 1 (X - 1)`,
`|oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤
  2 * E_ces / (H : ℝ) + (H : ℝ) / (q.totient : ℝ)`. -/
theorem abs_oddPrimeCountAP_sub_div_le_of_cesaro {X H q b : ℕ}
    (hq : 1 ≤ q) (hH : 1 ≤ H) {E_ces : ℝ} (hE_nn : 0 ≤ E_ces)
    (hces : ∀ Y ∈ Icc 1 (X + H),
      |cesaroOddPrimeCountAP Y q b -
        ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / (2 * (q.totient : ℝ))| ≤ E_ces) :
    ∀ t ∈ Icc 1 (X - 1),
      |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤
        2 * E_ces / (H : ℝ) + (H : ℝ) / (q.totient : ℝ) := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  intro t ht
  rcases mem_Icc.mp ht with ⟨ht1, htX1⟩
  have ht_lt_X : t < X := by omega
  -- 1. Upper bound via forward difference `Y₂ = t + H + 1`, `Y₁ = t + 1`.
  have hup : oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ) ≤
      2 * E_ces / (H : ℝ) + (H : ℝ) / (q.totient : ℝ) := by
    have hdiff_sum :
        cesaroOddPrimeCountAP (t + H + 1) q b - cesaroOddPrimeCountAP (t + 1) q b =
          ∑ u ∈ Icc (t + 1) (t + H), oddPrimeCountAP u q b := by
      unfold cesaroOddPrimeCountAP
      have hs1 : t + H + 1 - 1 = t + H := by omega
      have hs2 : t + 1 - 1 = t := by omega
      rw [hs1, hs2]
      have hdisj : Disjoint (Icc 1 t) (Icc (t + 1) (t + H)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2; simp only [mem_Icc] at hu1 hu2; omega
      have hunion : Icc 1 (t + H) = Icc 1 t ∪ Icc (t + 1) (t + H) := by
        ext u; simp only [mem_Icc, mem_union]; omega
      rw [hunion, sum_union hdisj]
      ring
    have hmono_ge :
        (H : ℝ) * oddPrimeCountAP t q b ≤
          ∑ u ∈ Icc (t + 1) (t + H), oddPrimeCountAP u q b := by
      have hcard : (Icc (t + 1) (t + H)).card = H := by rw [Nat.card_Icc]; omega
      calc
        (H : ℝ) * oddPrimeCountAP t q b
            = ∑ _u ∈ Icc (t + 1) (t + H), oddPrimeCountAP t q b := by
              rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Icc (t + 1) (t + H), oddPrimeCountAP u q b :=
              sum_le_sum fun u hu => oddPrimeCountAP_mono q b (by simp only [mem_Icc] at hu; omega)
    have hY2_mem : t + H + 1 ∈ Icc 1 (X + H) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hY1_mem : t + 1 ∈ Icc 1 (X + H) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hY2_hi := (abs_le.mp (hces (t + H + 1) hY2_mem)).2
    have hY1_lo := (abs_le.mp (hces (t + 1) hY1_mem)).1
    have hmain_diff :
        (((t + H + 1 - 1 : ℕ) : ℝ) * ((t + H + 1 : ℕ) : ℝ) / (2 * (q.totient : ℝ))) -
          (((t + 1 - 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) / (2 * (q.totient : ℝ))) ≤
          (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) + (H : ℝ) / (q.totient : ℝ)) := by
      have hs1 : t + H + 1 - 1 = t + H := by omega
      have hs2 : t + 1 - 1 = t := by omega
      rw [hs1, hs2]
      have hHR_ge1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
      have hnum :
          ((t + H : ℕ) : ℝ) * ((t + H + 1 : ℕ) : ℝ) - (t : ℝ) * ((t + 1 : ℕ) : ℝ) ≤
            2 * (H : ℝ) * ((t : ℝ) + (H : ℝ)) := by
        push_cast; nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * (q.totient : ℝ))
      have hrhs_eq : (2 * (H : ℝ) * ((t : ℝ) + (H : ℝ))) / (2 * (q.totient : ℝ)) =
          (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) + (H : ℝ) / (q.totient : ℝ)) := by
        field_simp [htot_pos.ne']
      linarith [div_sub_div_same
        (((t + H : ℕ) : ℝ) * ((t + H + 1 : ℕ) : ℝ))
        ((t : ℝ) * ((t + 1 : ℕ) : ℝ))
        (2 * (q.totient : ℝ))]
    have hH_mul_le :
        (H : ℝ) * oddPrimeCountAP t q b ≤
          (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) + (H : ℝ) / (q.totient : ℝ)) + 2 * E_ces := by
      linarith
    have hdiv_H := (le_div_iff₀ hHR_pos).mpr
      (show oddPrimeCountAP t q b * (H : ℝ) ≤
        (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) + (H : ℝ) / (q.totient : ℝ)) + 2 * E_ces by
        linarith)
    have hsimp :
        ((H : ℝ) * ((t : ℝ) / (q.totient : ℝ) + (H : ℝ) / (q.totient : ℝ)) + 2 * E_ces) / (H : ℝ) =
          (t : ℝ) / (q.totient : ℝ) + 2 * E_ces / (H : ℝ) + (H : ℝ) / (q.totient : ℝ) := by
      field_simp [hHR_pos.ne']; ring
    linarith
  -- 2. Lower bound: split on `t < H` (trivial via `0 ≤ oddPrimeCountAP`) vs `H ≤ t` (backward difference).
  have hlo : -((2 * E_ces / (H : ℝ) + (H : ℝ) / (q.totient : ℝ))) ≤
      oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ) := by
    by_cases htH : t < H
    · have hnn := oddPrimeCountAP_nonneg t q b
      have ht_le_H : (t : ℝ) / (q.totient : ℝ) ≤ (H : ℝ) / (q.totient : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr htH.le) htot_pos.le
      have h2E_nn : 0 ≤ 2 * E_ces / (H : ℝ) := div_nonneg (by linarith) hHR_pos.le
      linarith
    · push Not at htH
      have hdiff_sum :
          cesaroOddPrimeCountAP (t + 1) q b - cesaroOddPrimeCountAP (t + 1 - H) q b =
            ∑ u ∈ Icc (t + 1 - H) t, oddPrimeCountAP u q b := by
        unfold cesaroOddPrimeCountAP
        have hs1 : t + 1 - 1 = t := by omega
        have hs0 : t + 1 - H - 1 = t - H := by omega
        rw [hs1, hs0]
        have hdisj : Disjoint (Icc 1 (t - H)) (Icc (t + 1 - H) t) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2; simp only [mem_Icc] at hu1 hu2; omega
        have hunion : Icc 1 t = Icc 1 (t - H) ∪ Icc (t + 1 - H) t := by
          ext u; simp only [mem_Icc, mem_union]; omega
        rw [hunion, sum_union hdisj]
        ring
      have hmono_le :
          ∑ u ∈ Icc (t + 1 - H) t, oddPrimeCountAP u q b ≤
            (H : ℝ) * oddPrimeCountAP t q b := by
        have hcard : (Icc (t + 1 - H) t).card = H := by rw [Nat.card_Icc]; omega
        calc
          ∑ u ∈ Icc (t + 1 - H) t, oddPrimeCountAP u q b
              ≤ ∑ _u ∈ Icc (t + 1 - H) t, oddPrimeCountAP t q b :=
                sum_le_sum fun u hu =>
                  oddPrimeCountAP_mono q b (by simp only [mem_Icc] at hu; omega)
          _ = (H : ℝ) * oddPrimeCountAP t q b := by rw [sum_const, hcard, nsmul_eq_mul]
      have hY1_mem : t + 1 ∈ Icc 1 (X + H) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hY0_mem : t + 1 - H ∈ Icc 1 (X + H) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hY1_lo := (abs_le.mp (hces (t + 1) hY1_mem)).1
      have hY0_hi := (abs_le.mp (hces (t + 1 - H) hY0_mem)).2
      have hmain_diff :
          (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) - (H : ℝ) / (q.totient : ℝ)) ≤
            (((t + 1 - 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) / (2 * (q.totient : ℝ))) -
              (((t + 1 - H - 1 : ℕ) : ℝ) * ((t + 1 - H : ℕ) : ℝ) / (2 * (q.totient : ℝ))) := by
        have hs1 : t + 1 - 1 = t := by omega
        have hs0 : t + 1 - H - 1 = t - H := by omega
        rw [hs1, hs0]
        have hsub1 : ((t - H : ℕ) : ℝ) = (t : ℝ) - (H : ℝ) := Nat.cast_sub htH
        have hsub2 : ((t + 1 - H : ℕ) : ℝ) = (t : ℝ) + 1 - (H : ℝ) := by
          rw [Nat.cast_sub (by omega : H ≤ t + 1)]; push_cast; ring
        have hHR_ge1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
        have hnum :
            2 * (H : ℝ) * ((t : ℝ) - (H : ℝ)) ≤
              (t : ℝ) * ((t + 1 : ℕ) : ℝ) - ((t - H : ℕ) : ℝ) * ((t + 1 - H : ℕ) : ℝ) := by
          rw [hsub1, hsub2]; push_cast; nlinarith
        have hdiv := div_le_div_of_nonneg_right hnum
          (by positivity : (0 : ℝ) ≤ 2 * (q.totient : ℝ))
        have hlhs_eq : (2 * (H : ℝ) * ((t : ℝ) - (H : ℝ))) / (2 * (q.totient : ℝ)) =
            (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) - (H : ℝ) / (q.totient : ℝ)) := by
          field_simp [htot_pos.ne']
        linarith [div_sub_div_same
          ((t : ℝ) * ((t + 1 : ℕ) : ℝ))
          (((t - H : ℕ) : ℝ) * ((t + 1 - H : ℕ) : ℝ))
          (2 * (q.totient : ℝ))]
      have hH_mul_ge :
          (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) - (H : ℝ) / (q.totient : ℝ)) - 2 * E_ces ≤
            (H : ℝ) * oddPrimeCountAP t q b := by
        linarith
      have hdiv_H := (div_le_iff₀ hHR_pos).mpr
        (show (H : ℝ) * ((t : ℝ) / (q.totient : ℝ) - (H : ℝ) / (q.totient : ℝ)) - 2 * E_ces ≤
          oddPrimeCountAP t q b * (H : ℝ) by linarith)
      have hsimp :
          ((H : ℝ) * ((t : ℝ) / (q.totient : ℝ) - (H : ℝ) / (q.totient : ℝ)) - 2 * E_ces) / (H : ℝ) =
            (t : ℝ) / (q.totient : ℝ) - (2 * E_ces / (H : ℝ) + (H : ℝ) / (q.totient : ℝ)) := by
        field_simp [hHR_pos.ne']; ring
      linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- **Cesàro-Smoothed Polylogarithmic Odd-AP Hypothesis `CesaroPolylogOddAPBound B A`**:
there exists `C > 0` such that across all `X ≥ 2`, `1 ≤ q ≤ (1 + log X)^B`, coprime `b < q`, and
`Y ∈ Icc 1 (2 * X)`,
`|cesaroOddPrimeCountAP Y q b - (Y - 1) * Y / (2 * φ(q))| ≤ C * X^2 / (1 + log X)^A`. -/
def CesaroPolylogOddAPBound (B A : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      ∀ b ∈ (range q).filter q.Coprime, ∀ Y ∈ Icc 1 (2 * X),
        |cesaroOddPrimeCountAP Y q b -
          ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / (2 * (q.totient : ℝ))| ≤
          C * (X : ℝ) ^ 2 / (1 + Real.log (X : ℝ)) ^ A

/-- **Unsmoothing Reduction Theorem (`CesaroPolylogOddAPBound B (2 * A) → PolylogOddAPBound B A`)**:
choosing step `H = min X (⌈X / (1 + log X)^A⌉)` reduces `PolylogOddAPBound B A` (in particular
`PolylogOddAPBound 10 36`, and hence `(goldbachFailuresUpTo X).card / X → 0`) directly to
`CesaroPolylogOddAPBound B (2 * A)` (`CesaroPolylogOddAPBound 10 72`). -/
theorem polylogOddAPBound_of_cesaroPolylogOddAPBound {B A : ℕ}
    (hces : CesaroPolylogOddAPBound B (2 * A)) :
    PolylogOddAPBound B A := by
  rcases hces with ⟨C, hC_pos, hbd⟩
  let M_A : ℝ := ((2 * (A + 1) : ℝ) ^ A) ^ (2 * (A + 1))
  refine ⟨2 * C + 2 + 2 * M_A ^ A, by positivity, fun X hX2 q hq1 hqB b hb t ht => ?_⟩
  set ℒ : ℝ := 1 + Real.log (X : ℝ)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXR_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  have hℒ_ge1 : 1 ≤ ℒ := by dsimp [ℒ]; linarith [Real.log_nonneg hX1]
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le zero_lt_one hℒ_ge1
  have hℒA_ge1 : 1 ≤ ℒ ^ A := one_le_pow₀ hℒ_ge1
  have hℒA_pos : 0 < ℒ ^ A := pow_pos hℒ_pos A
  set H : ℕ := Nat.ceil ((X : ℝ) / ℒ ^ A)
  have hquot_pos : 0 < (X : ℝ) / ℒ ^ A := div_pos hXR_pos hℒA_pos
  have hquot_le_X : (X : ℝ) / ℒ ^ A ≤ (X : ℝ) := div_le_self hXR_pos.le hℒA_ge1
  have hH_ge1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hquot_pos).ne'
  have hH_le_X : H ≤ X := Nat.ceil_le.mpr hquot_le_X
  have hquot_le_H : (X : ℝ) / ℒ ^ A ≤ (H : ℝ) := Nat.le_ceil _
  have hH_le_quot_add1 : (H : ℝ) ≤ (X : ℝ) / ℒ ^ A + 1 :=
    (Nat.ceil_lt_add_one hquot_pos.le).le
  let E_ces : ℝ := C * (X : ℝ) ^ 2 / ℒ ^ (2 * A)
  have hE_nn : 0 ≤ E_ces := by dsimp [E_ces]; positivity
  have hces_XH : ∀ Y ∈ Icc 1 (X + H),
      |cesaroOddPrimeCountAP Y q b -
        ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / (2 * (q.totient : ℝ))| ≤ E_ces := by
    intro Y hY
    rcases mem_Icc.mp hY with ⟨hY1, hYXH⟩
    exact hbd X hX2 q hq1 hqB b hb Y (mem_Icc.mpr ⟨hY1, by omega⟩)
  have hraw := abs_oddPrimeCountAP_sub_div_le_of_cesaro hq1 hH_ge1 hE_nn hces_XH t ht
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_ge1
  have htot_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) :=
    Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1)
  have hterm1 : 2 * E_ces / (H : ℝ) ≤ 2 * C * (X : ℝ) / ℒ ^ A := by
    have h1 : 2 * E_ces / (H : ℝ) ≤ 2 * E_ces / ((X : ℝ) / ℒ ^ A) :=
      div_le_div_of_nonneg_left (by positivity) hquot_pos hquot_le_H
    have h2 : 2 * E_ces / ((X : ℝ) / ℒ ^ A) = 2 * C * (X : ℝ) / ℒ ^ A := by
      dsimp [E_ces]
      have hpow2A : ℒ ^ (2 * A) = ℒ ^ A * ℒ ^ A := by rw [two_mul, pow_add]
      rw [hpow2A]
      field_simp [hXR_pos.ne', hℒA_pos.ne']
    exact h1.trans_eq h2
  by_cases hX_ge_LA : ℒ ^ A ≤ (X : ℝ)
  · have h1_le_quot : 1 ≤ (X : ℝ) / ℒ ^ A := (one_le_div hℒA_pos).mpr hX_ge_LA
    have hterm2 : (H : ℝ) / (q.totient : ℝ) ≤ 2 * (X : ℝ) / ℒ ^ A := by
      calc
        (H : ℝ) / (q.totient : ℝ) ≤ (H : ℝ) := div_le_self hHR_pos.le htot_ge1
        _ ≤ (X : ℝ) / ℒ ^ A + 1 := hH_le_quot_add1
        _ ≤ (X : ℝ) / ℒ ^ A + (X : ℝ) / ℒ ^ A := by linarith
        _ = 2 * (X : ℝ) / ℒ ^ A := by ring
    have hMA_nn : 0 ≤ 2 * M_A ^ A * (X : ℝ) / ℒ ^ A := by positivity
    calc
      |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)|
          ≤ 2 * E_ces / (H : ℝ) + (H : ℝ) / (q.totient : ℝ) := hraw
      _ ≤ 2 * C * (X : ℝ) / ℒ ^ A + 2 * (X : ℝ) / ℒ ^ A := add_le_add hterm1 hterm2
      _ ≤ (2 * C + 2 + 2 * M_A ^ A) * (X : ℝ) / ℒ ^ A := by
            have heq :
                (2 * C + 2 + 2 * M_A ^ A) * (X : ℝ) / ℒ ^ A =
                  2 * C * (X : ℝ) / ℒ ^ A + 2 * (X : ℝ) / ℒ ^ A +
                    2 * M_A ^ A * (X : ℝ) / ℒ ^ A := by ring
            linarith
  · -- Finite initial range `(X : ℝ) < ℒ ^ A`: implies `(X : ℝ) ≤ M_A`, so `ℒ ^ A ≤ M_A ^ A`.
    push Not at hX_ge_LA
    set m : ℕ := 2 * (A + 1)
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    set z : ℝ := (X : ℝ) ^ (1 / (m : ℝ))
    have hz_ge1 : 1 ≤ z := Real.one_le_rpow hX1 (by positivity)
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz_ge1
    have hzm_eq_X : z ^ m = (X : ℝ) := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXR_pos.le,
        one_div_mul_cancel hmR_pos.ne', Real.rpow_one]
    have hℒ_le_mz : ℒ ≤ (m : ℝ) * z := by
      have hlogX : Real.log (X : ℝ) = (m : ℝ) * Real.log z := by
        rw [← hzm_eq_X, Real.log_pow]
      have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
      dsimp [ℒ]; rw [hlogX]
      nlinarith
    have hℒA_le : ℒ ^ A ≤ ((m : ℝ) ^ A) * z ^ A := by
      have hp := pow_le_pow_left₀ hℒ_pos.le hℒ_le_mz A
      rwa [mul_pow] at hp
    have hz_mul_le_X : z * z ^ A ≤ (X : ℝ) := by
      rw [← hzm_eq_X, ← pow_succ']
      exact pow_le_pow_right₀ hz_ge1 (by dsimp [m]; omega)
    have hz_lt : z < (m : ℝ) ^ A := by
      have hlt : z * z ^ A < ((m : ℝ) ^ A) * z ^ A :=
        (hz_mul_le_X.trans_lt hX_ge_LA).trans_le hℒA_le
      exact lt_of_mul_lt_mul_right hlt (pow_nonneg hz_pos.le A)
    have hX_le_MA : (X : ℝ) ≤ M_A := by
      have hp : z ^ m ≤ ((m : ℝ) ^ A) ^ m := pow_le_pow_left₀ hz_pos.le hz_lt.le m
      rw [hzm_eq_X] at hp
      have hMA_eq : ((m : ℝ) ^ A) ^ m = M_A := by dsimp [M_A, m]; push_cast; rfl
      rwa [hMA_eq] at hp
    have hℒ_le_MA : ℒ ≤ M_A := by
      dsimp [ℒ]
      have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) - 1 := Real.log_le_sub_one_of_pos hXR_pos
      linarith
    have hℒA_le_MAA : ℒ ^ A ≤ M_A ^ A := pow_le_pow_left₀ hℒ_pos.le hℒ_le_MA A
    -- Direct Chebyshev bound `|oddPrimeCountAP t q b - t / φ(q)| ≤ 2 * X`.
    rcases mem_Icc.mp ht with ⟨_, htX1⟩
    have hap_le_2X : oddPrimeCountAP t q b ≤ 2 * (X : ℝ) := by
      have h1 : oddPrimeCountAP t q b ≤ ∑ n ∈ Icc 1 t, (Λ n : ℝ) := by
        unfold oddPrimeCountAP
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ?_).trans
          (sum_le_sum fun n _ => ?_)
        · unfold oddVonMangoldt coprimeVonMangoldt
          split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        · unfold oddVonMangoldt coprimeVonMangoldt
          split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
      have h2 : ∑ n ∈ Icc 1 t, (Λ n : ℝ) = Chebyshev.psi (t : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        have hsplit : Icc 0 t = insert 0 (Icc 1 t) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
      have h3 := chebyshev_psi_nat_le_fifteen_eighths t
      have ht_le_X : (t : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hdiv_le_2X : (t : ℝ) / (q.totient : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 : (t : ℝ) / (q.totient : ℝ) ≤ (t : ℝ) :=
        div_le_self (Nat.cast_nonneg t) htot_ge1
      have ht_le_X : (t : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have habs_le_2X : |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ 2 * (X : ℝ) := by
      have hnn1 := oddPrimeCountAP_nonneg t q b
      have hnn2 : 0 ≤ (t : ℝ) / (q.totient : ℝ) := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2X_le : 2 * (X : ℝ) ≤ 2 * M_A ^ A * (X : ℝ) / ℒ ^ A := by
      rw [le_div_iff₀ hℒA_pos]
      have hm := mul_le_mul_of_nonneg_left hℒA_le_MAA (by positivity : 0 ≤ 2 * (X : ℝ))
      linarith
    have hextra_nn : 0 ≤ (2 * C + 2) * (X : ℝ) / ℒ ^ A := by positivity
    calc
      |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)|
          ≤ 2 * (X : ℝ) := habs_le_2X
      _ ≤ 2 * M_A ^ A * (X : ℝ) / ℒ ^ A := h2X_le
      _ ≤ (2 * C + 2 + 2 * M_A ^ A) * (X : ℝ) / ℒ ^ A := by
            have heq :
                (2 * C + 2 + 2 * M_A ^ A) * (X : ℝ) / ℒ ^ A =
                  (2 * C + 2) * (X : ℝ) / ℒ ^ A + 2 * M_A ^ A * (X : ℝ) / ℒ ^ A := by ring
            linarith

/-- Direct zero-density corollary: `CesaroPolylogOddAPBound 10 72` implies
`(goldbachFailuresUpTo X).card / X → 0`. -/
theorem tendsto_goldbachFailuresUpTo_div_self_zero_of_cesaroPolylogOddAP_10_72
    (hces : CesaroPolylogOddAPBound 10 72) :
    Tendsto
      (fun X : ℕ => ((goldbachFailuresUpTo X).card : ℝ) / (X : ℝ))
      atTop (𝓝 0) :=
  tendsto_goldbachFailuresUpTo_div_self_zero_of_polylogOddAP_10_36
    (polylogOddAPBound_of_cesaroPolylogOddAPBound (A := 36) hces)

end TruthMines.GoldbachConjecture
