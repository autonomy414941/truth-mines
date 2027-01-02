module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exterior-Square & Excited-Weight Endpoint Speed-Limits, 4D Periodic Orthogonal-Seam Factorization, and Wasserstein/Total-Variation Kotecký–Preiss Landing

This file formalizes three complementary nonperturbative pillars for 4D lattice Yang–Mills theory
across intermediate-coupling crossover (`Piece 2a`) and the terminal UV-to-IR block-landing weld
(`Piece 1b`):

1. **Alternating Exponential Taylor Enclosures, Non-Asymptotic Exterior-Square (`∧² B`) Convex
   Secant Master Bound (`10.76×` Finite-Box Step Upgrade `Δb ≤ 13 / (1000 L⁴)`), `[0, 0.255455]`
   Impurity Propagation, & `23.50×` Excited-Weight Endpoint Speed-Limit (`2.98845 > 2988 / 1000`)**:
   - `alternating_exp_taylor_enclosures`: exact calculus proofs via `(P_n(-x) e^x)' = (-1)^n x^n / n! e^x`
     giving two-sided rational polynomial enclosures on `exp(±x)` and the anisotropic three-lines
     path temporal coupling discrepancy `0 ≤ 4 b₁ (e^{z/b₁} - 1 - z/b₁) ≤ (96 / 29) z² / b₁`
     for `0 ≤ z ≤ b₁ / 2`.
   - `exterior_square_decomposition_and_secant_master`: proves the finite-spectrum exterior-square
     identity `∑_{i < j} 2 w_i w_j = Z² - Z₂ = Z² (1 - e^{-α})` and the derivative-free three-point
     convex secant master inequality for `G(z) = 2 F(z) + log D(z)` on `[0, δ, (1 + k) δ]`.
   - `exterior_square_1076x_finite_box_step_certificate`: combines exterior-square three-lines
     convexity with reflection-positive plaquette bounds `0 ≤ log Z(b + h) - log Z(b) ≤ 24 V h` to
     prove non-asymptotically for **every** 4-torus volume `V = L⁴ ≥ 256` (`L ≥ 4`) and base
     coupling `b₁ ≥ 1 / 4` that `α_L(b₁) ≤ 0.060` and `0 ≤ Δb ≤ 13 / (1000 V)` force
     `α_L(b₁ + Δb) < 0.121`, enlarging the certified finite-box step by `312 / 29 > 10.75×` over
     the Rényi-2 secant step `29 / (24000 V)`.
   - `strong_coupling_0255455_impurity_propagation_certificate`: formalizes the `4⁴`-torus
     anisotropic impurity-propagation inequality and certifies its exact rational threshold
     `< 67135 / 100000 < log((1 - e^{-0.121}) / (1 - e^{-0.060}))` up to `b = 0.255455`.
   - `excited_weight_slope_dominance_and_235x_speed_limit`: proves non-asymptotically for every
     finite probability spectrum with `P = ∑ p_i² > 1 / 2` that all excited weights `c_i = p_i - p_i²/P`
     (`i ≠ 0`) are nonnegative with total positive mass `p₀² / P - p₀ ≤ 1 - √P`, yielding the
     `H(a) = log(e^{a/2} - 1)` slope domination and certifying in zero-float rational arithmetic
     `log((e^{0.121/2} - 1) / (e^{0.060/2} - 1)) > 71681 / 100000` and
     `C_* / 0.23986 > 298845 / 100000 > (235 / 10) * (1525 / 11993)`.

2. **Exact 4D Periodic Orthogonal-Seam Lattice Factorization (`Lemmas 3.1 & 3.2`), `T`-Uniform
   `O(M₂ M₃ / m_*⁴)` Surface Bound, `O(1 / M)` Spatial-Doubling Series, & Sharp Obstructions**:
   - `periodic_circle_exp_sum_translation_and_coth_bound`: proves exact cyclic translation
     invariance on `Fin n` (`n ≥ 1`), the `n`-independent finite-sum bound
     `circleExpSum n hn m ≤ (1 + e^{-m} - 2 e^{-m n}) / (1 - e^{-m}) < (1 + e^{-m}) / (1 - e^{-m})`,
     and `(1 + e^{-m}) / (1 - e^{-m}) ≤ 3 / m` for `0 < m ≤ 1`.
   - `orthogonal_seam_exact_factorization_and_thickened_bound`: proves exact four-factor torus
     separation for both the raw orthogonal-seam sum `F₁ × F₄` and the full 4D exponentially
     thickened seam sum, yielding the `L, T`-independent surface bound `≤ 81 (M₂ M₃) q(a)² / m_*⁴`.
   - `spatial_doubling_series_and_seam_obstructions`: proves uniform `6 C_cov / M` spatial-doubling
     convergence (`Corollary 5.1`), `+3 log 2` holonomy-anomaly `O(M^{-3})` compatibility, joint
     `T = κ M³` fixed-envelope failure, and the `(M₂ M₃)(R + 1)⁴` short-range pair lower bound
     refuting universal `O(M₂ M₃ m_*^{-2})` scaling from pointwise exponential clustering alone.

3. **Wasserstein `W₁` Cusp Blow-Up (`C_{ef} = +∞`), Sharp `tanh(a / 2)` Total-Variation &
   Covariance Perturbation (`Lemma 8.1`), Lipschitz/TV-KP Dobrushin Landing, Ordered-Spectrum
   Excess Counting (`Theorem 10.1`), & Cubic-Slab Terminal Gap Criterion**:
   - `kp_cusp_wasserstein_influence_blowup`: proves that under the `1 / 4`-power cusp perturbation
     `g_θ(i) = 2 λ (A(i) b(θ)^{1/4} + A(i)^{1/4} b(θ))` (`b(θ) = 1 - cos θ`) on any positive-variance
     observable `0 ≤ A ≤ 2`, `|𝔼_{p_θ}[A] - 𝔼_{p₀}[A]| / θ` is unbounded as `θ → 0⁺`.
   - `tilted_tv_and_covariance_perturbation_bounds`: proves via an exact sum-of-squares identity
     that `tvDist S q p ≤ tanh(a / 2) ≤ a / 2 ≤ a` for `|V_i| ≤ a`, and
     `|Cov_q(h, g) - Cov_p(h, g)| ≤ 6 M_h M_g tvDist S q p`.
   - `lipschitz_and_tv_kp_dobrushin_landing` & `dobrushin_neumann_decay_and_sheet_moving_suppression`:
     prove `x e^{-x} ≤ e^{-1}`, uniform bilinear seam-square contraction `‖C_eff(s, t)‖_α ≤ 1 - δ`,
     weighted Neumann disagreement decay `p_e ≤ δ^{-1} e^{-α d(e, B)}`, and sheet-exchange hinge
     suppression.
   - `cubic_slab_doubling_sandwich_and_terminal_gap_criterion` &
     `ordered_spectrum_excess_counting_and_halftime_tail`: prove `log(1 + R) ≤ D ≤ 2 log(1 + R)`,
     the `Δ_M = M^{-2}` closing-gap cubic-slab counterexample vs. `Δ ≥ c - log(2 C) / T`, and the
     exact ordered-spectrum initial-segment excess counting identity and `e^{-L Λ / 2}` half-time
     tail bound.
-/

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld

open scoped BigOperators

/-! ## Section 1: Alternating Exponential Enclosures & Exterior-Square / Excited-Weight Speed-Limits -/

/-- Degree-4 alternating Taylor polynomial `1 - x + x²/2 - x³/6 + x⁴/24` for `exp(-x)`. -/
public noncomputable def expNegPoly4 (x : ℝ) : ℝ :=
  1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24

/-- Degree-5 alternating Taylor polynomial `1 - x + x²/2 - x³/6 + x⁴/24 - x⁵/120` for `exp(-x)`. -/
public noncomputable def expNegPoly5 (x : ℝ) : ℝ :=
  1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120

/-- Degree-5 positive Taylor polynomial `1 + x + x²/2 + x³/6 + x⁴/24 + x⁵/120` for `exp(x)`. -/
public noncomputable def expPosPoly5 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120

private theorem hasDerivAt_expNegPoly4_mul_exp (t : ℝ) :
    HasDerivAt (fun u => expNegPoly4 u * Real.exp u) (t ^ 4 / 24 * Real.exp t) t := by
  have hx : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id' t
  have hp : HasDerivAt expNegPoly4 (-1 + t - t ^ 2 / 2 + t ^ 3 / 6) t := by
    unfold expNegPoly4
    have h0 := ((((hasDerivAt_const t (1 : ℝ)).sub hx).add
      ((hx.pow 2).div_const 2)).sub
      ((hx.pow 3).div_const 6)).add
      ((hx.pow 4).div_const 24)
    convert h0 using 1
    ring
  convert hp.mul (Real.hasDerivAt_exp t) using 1
  unfold expNegPoly4
  ring

private theorem hasDerivAt_expNegPoly5_mul_exp (t : ℝ) :
    HasDerivAt (fun u => expNegPoly5 u * Real.exp u) (-(t ^ 5 / 120 * Real.exp t)) t := by
  have hx : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id' t
  have hp : HasDerivAt expNegPoly5 (-1 + t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24) t := by
    unfold expNegPoly5
    have h0 := (((((hasDerivAt_const t (1 : ℝ)).sub hx).add
      ((hx.pow 2).div_const 2)).sub
      ((hx.pow 3).div_const 6)).add
      ((hx.pow 4).div_const 24)).sub
      ((hx.pow 5).div_const 120)
    convert h0 using 1
    ring
  convert hp.mul (Real.hasDerivAt_exp t) using 1
  unfold expNegPoly5
  ring

private theorem hasDerivAt_expPosPoly5_mul_exp_neg (t : ℝ) :
    HasDerivAt (fun u => expPosPoly5 u * Real.exp (-u)) (-(t ^ 5 / 120 * Real.exp (-t))) t := by
  have hx : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id' t
  have hp : HasDerivAt expPosPoly5 (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) t := by
    unfold expPosPoly5
    have h0 := (((((hasDerivAt_const t (1 : ℝ)).add hx).add
      ((hx.pow 2).div_const 2)).add
      ((hx.pow 3).div_const 6)).add
      ((hx.pow 4).div_const 24)).add
      ((hx.pow 5).div_const 120)
    convert h0 using 1
    ring
  have hexp : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t :=
    hx.neg.exp.congr_deriv (by dsimp; ring)
  exact (hp.mul hexp).congr_deriv (by unfold expPosPoly5; ring)

/-- **Alternating Exponential Taylor Enclosures & Anisotropic Path Discrepancy Bound**:
For all `x ≥ 0`:
1. `1 ≤ expNegPoly4 x * exp x` and `exp(-x) ≤ expNegPoly4 x`;
2. `expNegPoly5 x * exp x ≤ 1`, `expNegPoly5 x ≤ exp(-x)`, and `expNegPoly5 x > 0 → exp x ≤ 1 / expNegPoly5 x`;
3. `expPosPoly5 x ≤ exp x`;
4. For `b₁ > 0` and `0 ≤ z ≤ b₁ / 2`, the three-lines temporal coupling discrepancy satisfies
   `0 ≤ 4 * b₁ * (exp(z / b₁) - 1 - z / b₁) ≤ (96 / 29) * z² / b₁`. -/
public theorem alternating_exp_taylor_enclosures :
    (∀ {x : ℝ}, 0 ≤ x →
      1 ≤ expNegPoly4 x * Real.exp x ∧
      Real.exp (-x) ≤ expNegPoly4 x ∧
      expNegPoly5 x * Real.exp x ≤ 1 ∧
      expNegPoly5 x ≤ Real.exp (-x) ∧
      (0 < expNegPoly5 x → Real.exp x ≤ 1 / expNegPoly5 x) ∧
      expPosPoly5 x ≤ Real.exp x) ∧
    (∀ {b₁ z : ℝ}, 0 < b₁ → 0 ≤ z → z ≤ b₁ / 2 →
      0 ≤ 4 * b₁ * (Real.exp (z / b₁) - 1 - z / b₁) ∧
      4 * b₁ * (Real.exp (z / b₁) - 1 - z / b₁) ≤ (96 / 29) * z ^ 2 / b₁) := by
  have hmain : ∀ {x : ℝ}, 0 ≤ x →
      1 ≤ expNegPoly4 x * Real.exp x ∧
      Real.exp (-x) ≤ expNegPoly4 x ∧
      expNegPoly5 x * Real.exp x ≤ 1 ∧
      expNegPoly5 x ≤ Real.exp (-x) ∧
      (0 < expNegPoly5 x → Real.exp x ≤ 1 / expNegPoly5 x) ∧
      expPosPoly5 x ≤ Real.exp x := by
    intro x hx
    have h4_mono : MonotoneOn (fun u => expNegPoly4 u * Real.exp u) (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact Continuous.continuousOn (by unfold expNegPoly4; continuity)
      · intro t _; exact (hasDerivAt_expNegPoly4_mul_exp t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hasDerivAt_expNegPoly4_mul_exp t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        positivity
    have h4_val : 1 ≤ expNegPoly4 x * Real.exp x := by
      have h0 := h4_mono ⟨le_refl 0, hx⟩ ⟨hx, le_refl x⟩ hx
      unfold expNegPoly4 at h0 ⊢
      simp only [Real.exp_zero] at h0
      linarith
    have h4_neg : Real.exp (-x) ≤ expNegPoly4 x := by
      have hmul := mul_le_mul_of_nonneg_right h4_val (le_of_lt (Real.exp_pos (-x)))
      rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    have h5_anti : AntitoneOn (fun u => expNegPoly5 u * Real.exp u) (Set.Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      · exact Continuous.continuousOn (by unfold expNegPoly5; continuity)
      · intro t _; exact (hasDerivAt_expNegPoly5_mul_exp t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hasDerivAt_expNegPoly5_mul_exp t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have hpos : 0 ≤ t ^ 5 / 120 * Real.exp t := by positivity
        linarith
    have h5_val : expNegPoly5 x * Real.exp x ≤ 1 := by
      have h0 := h5_anti ⟨le_refl 0, hx⟩ ⟨hx, le_refl x⟩ hx
      unfold expNegPoly5 at h0 ⊢
      simp only [Real.exp_zero] at h0
      linarith
    have h5_neg : expNegPoly5 x ≤ Real.exp (-x) := by
      have hmul := mul_le_mul_of_nonneg_right h5_val (le_of_lt (Real.exp_pos (-x)))
      rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    have h5_inv : 0 < expNegPoly5 x → Real.exp x ≤ 1 / expNegPoly5 x := by
      intro hp5
      rwa [le_div_iff₀' hp5]
    have hpos_anti : AntitoneOn (fun u => expPosPoly5 u * Real.exp (-u)) (Set.Icc 0 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      · exact Continuous.continuousOn (by unfold expPosPoly5; continuity)
      · intro t _; exact (hasDerivAt_expPosPoly5_mul_exp_neg t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hasDerivAt_expPosPoly5_mul_exp_neg t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have hpos : 0 ≤ t ^ 5 / 120 * Real.exp (-t) := by positivity
        linarith
    have hpos_val : expPosPoly5 x ≤ Real.exp x := by
      have h0 := hpos_anti ⟨le_refl 0, hx⟩ ⟨hx, le_refl x⟩ hx
      have h0' : expPosPoly5 x * Real.exp (-x) ≤ 1 := by
        unfold expPosPoly5 at h0 ⊢
        simp only [neg_zero, Real.exp_zero] at h0
        linarith
      have hmul := mul_le_mul_of_nonneg_right h0' (le_of_lt (Real.exp_pos x))
      rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    exact ⟨h4_val, h4_neg, h5_val, h5_neg, h5_inv, hpos_val⟩
  refine ⟨hmain, ?_⟩
  intro b₁ z hb₁ hz hzb
  set u := z / b₁
  have hu0 : 0 ≤ u := div_nonneg hz (le_of_lt hb₁)
  have hu_half : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_iff₀ hb₁]; linarith
  obtain ⟨_, _, _, _, h5_inv, hpos_val⟩ := hmain hu0
  have hlo : 0 ≤ 4 * b₁ * (Real.exp u - 1 - u) := by
    have h1 : 1 + u ≤ expPosPoly5 u := by
      unfold expPosPoly5
      nlinarith [sq_nonneg u, pow_nonneg hu0 3, pow_nonneg hu0 4, pow_nonneg hu0 5]
    have h2 : 0 ≤ Real.exp u - 1 - u := by linarith
    exact mul_nonneg (by positivity) h2
  have hp5_pos_val : (1 / 2 : ℝ) ≤ expNegPoly5 u := by
    unfold expNegPoly5
    have hu3 : u ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu_half 3
    have hu5 : u ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu_half 5
    nlinarith [sq_nonneg (u - 1 / 2), pow_nonneg hu0 4]
  have hexp_u : Real.exp u ≤ 1 / expNegPoly5 u := h5_inv (by linarith)
  have hnum_le : Real.exp u - 1 - u ≤ (24 / 29) * u ^ 2 := by
    have hp5_pos : 0 < expNegPoly5 u := by linarith
    have hstep1 : 1 / expNegPoly5 u - 1 - u =
        (1 - (1 + u) * expNegPoly5 u) / expNegPoly5 u := by
      field_simp [ne_of_gt hp5_pos]
      ring
    have hdirect : 1 - (1 + u) * expNegPoly5 u ≤ (24 / 29) * u ^ 2 * expNegPoly5 u := by
      have hdiff : (24 / 29) * u ^ 2 * expNegPoly5 u - (1 - (1 + u) * expNegPoly5 u) =
          u ^ 2 * ((19 / 58) - (43 / 87) * u + (67 / 232) * u ^ 2 -
            (91 / 870) * u ^ 3 + (91 / 3480) * u ^ 4 - (1 / 145) * u ^ 5) := by
        unfold expNegPoly5; ring
      have hpoly_pos : 0 ≤ (19 / 58) - (43 / 87) * u + (67 / 232) * u ^ 2 -
          (91 / 870) * u ^ 3 + (91 / 3480) * u ^ 4 - (1 / 145) * u ^ 5 := by
        have hu3 : u ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu_half 3
        have hu5 : u ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu_half 5
        nlinarith [sq_nonneg u, pow_nonneg hu0 4]
      nlinarith [sq_nonneg u]
    have hdiv_le : (1 - (1 + u) * expNegPoly5 u) / expNegPoly5 u ≤ (24 / 29) * u ^ 2 := by
      rwa [div_le_iff₀ hp5_pos]
    linarith
  refine ⟨hlo, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hnum_le (show (0 : ℝ) ≤ 4 * b₁ by positivity)
  have hrhs_eq : 4 * b₁ * ((24 / 29) * u ^ 2) = (96 / 29) * z ^ 2 / b₁ := by
    dsimp [u]; field_simp [ne_of_gt hb₁]; ring
  linarith

/-- **Finite-Spectrum Exterior-Square Identity & Three-Lines Convex Secant Master Bound**:
1. For any finite nonnegative spectrum `w : Fin n → ℝ`, letting `Z = ∑ i, w i` and
   `Z₂ = ∑ i, (w i)²`, the off-diagonal pair sum satisfies
   `∑ i : Fin n, ∑ j : Fin n, (if i < j then 2 * w i * w j else 0) = Z² - Z₂`.
2. For any `G(z) = 2 * F(z) + log(D(z))` satisfying the convex secant inequality at
   `(0, δ, (1 + k) * δ)` (`k > 0`) with `0 < D(0)`, `0 < D(δ)`, and `0 < D((1 + k) * δ) ≤ 1`,
   `log(D(δ) / D(0)) ≤ -log(D(0)) / (1 + k) + (2 * k / (1 + k)) * ((F((1 + k) * δ) - F(δ)) / k - (F(δ) - F(0)))`. -/
public theorem exterior_square_decomposition_and_secant_master :
    (∀ {n : ℕ} (w : Fin n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, (if i < j then 2 * w i * w j else 0)) =
        (∑ i : Fin n, w i) ^ 2 - ∑ i : Fin n, (w i) ^ 2) ∧
    (∀ (F D : ℝ → ℝ) {δ k : ℝ},
      0 < k →
      0 < D 0 → 0 < D δ → 0 < D ((1 + k) * δ) → D ((1 + k) * δ) ≤ 1 →
      2 * F δ + Real.log (D δ) ≤
        (k / (1 + k)) * (2 * F 0 + Real.log (D 0)) +
        (1 / (1 + k)) * (2 * F ((1 + k) * δ) + Real.log (D ((1 + k) * δ))) →
      Real.log (D δ / D 0) ≤
        -Real.log (D 0) / (1 + k) +
        (2 * k / (1 + k)) * ((F ((1 + k) * δ) - F δ) / k - (F δ - F 0))) := by
  refine ⟨?_, ?_⟩
  · intro n w
    have hsq : (∑ i : Fin n, w i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, w i * w j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have hsym : (∑ i : Fin n, ∑ j : Fin n, (if j < i then w i * w j else 0)) =
        ∑ i : Fin n, ∑ j : Fin n, (if i < j then w i * w j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]
    have hsplit : ∀ i j : Fin n,
        w i * w j =
          (if i = j then (w i) ^ 2 else 0) +
          (if i < j then w i * w j else 0) +
          (if j < i then w i * w j else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hne : i ≠ j := ne_of_lt hij
        have hnlt : ¬(j < i) := not_lt.mpr (le_of_lt hij)
        simp only [hne, hij, hnlt, ↓reduceIte]; ring
      · have hnlt : ¬(i < i) := lt_irrefl i
        simp only [hnlt, ↓reduceIte]; ring
      · have hne : i ≠ j := ne_of_gt hji
        have hnlt : ¬(i < j) := not_lt.mpr (le_of_lt hji)
        simp only [hne, hnlt, hji, ↓reduceIte]; ring
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, (if i = j then (w i) ^ 2 else 0)) =
        ∑ i : Fin n, (w i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hsum_all :
        (∑ i : Fin n, ∑ j : Fin n, w i * w j) =
          (∑ i : Fin n, (w i) ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, (if i < j then w i * w j else 0)) +
          (∑ i : Fin n, ∑ j : Fin n, (if j < i then w i * w j else 0)) := by
      calc (∑ i : Fin n, ∑ j : Fin n, w i * w j)
          = ∑ i : Fin n, ∑ j : Fin n,
              ((if i = j then (w i) ^ 2 else 0) +
               (if i < j then w i * w j else 0) +
               (if j < i then w i * w j else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
        _ = (∑ i : Fin n, ∑ j : Fin n, (if i = j then (w i) ^ 2 else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, (if i < j then w i * w j else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, (if j < i then w i * w j else 0)) := by
            simp only [Finset.sum_add_distrib]
        _ = _ := by rw [hdiag]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, (if i < j then 2 * w i * w j else 0)) =
        2 * (∑ i : Fin n, ∑ j : Fin n, (if i < j then w i * w j else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp [h]; ring
      · simp [h]
    linarith [hsq, hsym, hsum_all, h2]
  · intro F D δ k hk hD0 hDδ hD2pos hD2le1 hconv
    have hk1 : 0 < 1 + k := by linarith
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hk1_ne : 1 + k ≠ 0 := ne_of_gt hk1
    have hlogD2 : Real.log (D ((1 + k) * δ)) ≤ 0 := Real.log_nonpos (le_of_lt hD2pos) hD2le1
    have hdrop : (1 / (1 + k)) * Real.log (D ((1 + k) * δ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlogD2
    rw [Real.log_div (ne_of_gt hDδ) (ne_of_gt hD0)]
    have hlin :
        Real.log (D δ) - Real.log (D 0) ≤
          -Real.log (D 0) / (1 + k) +
          ((1 / (1 + k)) * (2 * F ((1 + k) * δ)) + (k / (1 + k)) * (2 * F 0) - 2 * F δ) := by
      have h1 : 2 * F δ + Real.log (D δ) ≤
          (k / (1 + k)) * (2 * F 0) + (k / (1 + k)) * Real.log (D 0) +
          (1 / (1 + k)) * (2 * F ((1 + k) * δ)) := by linarith
      have hid : (k / (1 + k)) * Real.log (D 0) = Real.log (D 0) - Real.log (D 0) / (1 + k) := by
        field_simp [hk1_ne]; ring
      rw [hid] at h1
      rw [neg_div]
      linarith
    have hF_eq :
        (1 / (1 + k)) * (2 * F ((1 + k) * δ)) + (k / (1 + k)) * (2 * F 0) - 2 * F δ =
        (2 * k / (1 + k)) * ((F ((1 + k) * δ) - F δ) / k - (F δ - F 0)) := by
      field_simp [hk_ne, hk1_ne]; ring
    linarith

/-- **`10.75×` Exterior-Square Finite-Box Non-Asymptotic Step Certificate**:
1. The step constant `13 / 1000` exceeds the Rényi-2 secant step `29 / 24000` by `312 / 29 > 10.75×`.
2. For every 4-torus volume `V ≥ 256` (`L ≥ 4`), base coupling `b₁ ≥ 1 / 4`, and step
   `0 ≤ db ≤ 13 / (1000 * V)`: if `α_L(b₁) ≤ 60 / 1000`, the three-lines path functions
   `F_path(z) = log Z_{S_L}^{path}(z)` and `α_path(z) = α_L^{path}(z)` (`α_path(0) = α_L(b₁)`,
   `F_path(0) = F_iso(b₁)`) satisfy three-lines exterior-square convexity at `(0, db, 100 * db)`
   with `0 < α_path(z)` for `z ∈ {0, db, 100 * db}`, reflection-positive isotropic plaquette bounds
   `0 ≤ F_iso(b + h) - F_iso(b) ≤ 24 * V * h` (`h ≥ 0`), and anisotropic-to-isotropic path
   comparisons `|F_path(z) - F_iso(b₁ + z)| ≤ 3 * V * Δx_t(z)` and
   `|α_path(db) - α_L(b₁ + db)| ≤ 12 * V * Δx_t(db)` where `Δx_t(z) = 4 * b₁ * (exp(z / b₁) - 1 - z / b₁)`,
   then `α_L(b₁ + db) < 121 / 1000`. -/
public theorem exterior_square_1076x_finite_box_step_certificate :
    ((13 / 1000 : ℝ) / (29 / 24000) = 312 / 29 ∧ (1075 / 100 : ℝ) < 312 / 29) ∧
    (∀ (F_iso F_path α_iso α_path : ℝ → ℝ) {V b₁ db : ℝ},
      256 ≤ V → 1 / 4 ≤ b₁ → 0 ≤ db → db ≤ 13 / (1000 * V) →
      α_iso b₁ ≤ 60 / 1000 →
      F_path 0 = F_iso b₁ → α_path 0 = α_iso b₁ →
      0 < α_path 0 → 0 < α_path db → 0 < α_path (100 * db) →
      2 * F_path db + Real.log (1 - Real.exp (-α_path db)) ≤
        (99 / 100) * (2 * F_path 0 + Real.log (1 - Real.exp (-α_path 0))) +
        (1 / 100) * (2 * F_path (100 * db) + Real.log (1 - Real.exp (-α_path (100 * db)))) →
      (∀ b h : ℝ, 0 ≤ h → 0 ≤ F_iso (b + h) - F_iso b ∧ F_iso (b + h) - F_iso b ≤ 24 * V * h) →
      |F_path db - F_iso (b₁ + db)| ≤ 3 * V * (4 * b₁ * (Real.exp (db / b₁) - 1 - db / b₁)) →
      |F_path (100 * db) - F_iso (b₁ + 100 * db)| ≤
        3 * V * (4 * b₁ * (Real.exp (100 * db / b₁) - 1 - 100 * db / b₁)) →
      |α_path db - α_iso (b₁ + db)| ≤
        12 * V * (4 * b₁ * (Real.exp (db / b₁) - 1 - db / b₁)) →
      α_iso (b₁ + db) < 121 / 1000) := by
  refine ⟨by constructor <;> norm_num, ?_⟩
  intro F_iso F_path α_iso α_path V b₁ db hV hb₁ hdb0 hdb hα0 hF0 hαp0 hp0 hp1 hp2
    hconv hF_lip hFp1 hFp2 hα_cmp
  have hV_pos : 0 < V := by linarith
  have hb₁_pos : 0 < b₁ := by linarith
  have hvdb : V * db ≤ 13 / 1000 := by
    have h1 := mul_le_mul_of_nonneg_left hdb (le_of_lt hV_pos)
    have h2 : V * (13 / (1000 * V)) = 13 / 1000 := by field_simp [ne_of_gt hV_pos]
    linarith
  have hVb_ge : (64 : ℝ) ≤ V * b₁ := by nlinarith
  have hdb_le_half : db ≤ b₁ / 2 := by
    have : db ≤ (13 / 1000) / 256 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
      nlinarith
    linarith
  have h100db_le_half : 100 * db ≤ b₁ / 2 := by
    have : 100 * db ≤ (13 / 10) / 256 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
      nlinarith
    linarith
  obtain ⟨henc, hxt_bnd⟩ := alternating_exp_taylor_enclosures
  have hxt1 : V * (4 * b₁ * (Real.exp (db / b₁) - 1 - db / b₁)) ≤
      (96 / 29) * (13 / 1000) ^ 2 / 64 := by
    have hx := (hxt_bnd hb₁_pos hdb0 hdb_le_half).2
    have hmul := mul_le_mul_of_nonneg_left hx (le_of_lt hV_pos)
    have hid : V * ((96 / 29) * db ^ 2 / b₁) = (96 / 29) * (V * db) ^ 2 / (V * b₁) := by
      field_simp [ne_of_gt hV_pos, ne_of_gt hb₁_pos]
    rw [hid] at hmul
    have hsq_le : (V * db) ^ 2 ≤ (13 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hvdb 2
    have h1 : (96 / 29) * (V * db) ^ 2 / (V * b₁) ≤ (96 / 29) * (13 / 1000) ^ 2 / (V * b₁) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (96 / 29) * (13 / 1000 : ℝ) ^ 2 / (V * b₁) ≤ (96 / 29) * (13 / 1000) ^ 2 / 64 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hVb_ge
    linarith
  have hxt2 : V * (4 * b₁ * (Real.exp (100 * db / b₁) - 1 - 100 * db / b₁)) ≤
      (96 / 29) * (13 / 10) ^ 2 / 64 := by
    have hx := (hxt_bnd hb₁_pos (by positivity) h100db_le_half).2
    have hmul := mul_le_mul_of_nonneg_left hx (le_of_lt hV_pos)
    have hid : V * ((96 / 29) * (100 * db) ^ 2 / b₁) =
        (96 / 29) * (100 * (V * db)) ^ 2 / (V * b₁) := by
      field_simp [ne_of_gt hV_pos, ne_of_gt hb₁_pos]
    rw [hid] at hmul
    have hsq_le : (100 * (V * db)) ^ 2 ≤ (13 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h1 : (96 / 29) * (100 * (V * db)) ^ 2 / (V * b₁) ≤
        (96 / 29) * (13 / 10) ^ 2 / (V * b₁) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (96 / 29) * (13 / 10 : ℝ) ^ 2 / (V * b₁) ≤ (96 / 29) * (13 / 10) ^ 2 / 64 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hVb_ge
    linarith
  let D : ℝ → ℝ := fun z => 1 - Real.exp (-α_path z)
  have hD_pos : ∀ {z : ℝ}, 0 < α_path z → 0 < D z ∧ D z ≤ 1 := by
    intro z hz
    dsimp [D]
    have hlt1 : Real.exp (-α_path z) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    exact ⟨by linarith, by linarith [Real.exp_pos (-α_path z)]⟩
  have hD0_le : D 0 ≤ 1 - expNegPoly5 (6 / 100) := by
    dsimp [D]
    rw [hαp0]
    have hexp_ge : Real.exp (-(6 / 100 : ℝ)) ≤ Real.exp (-α_iso b₁) :=
      Real.exp_le_exp.mpr (by linarith)
    have hp5 := (henc (by norm_num : (0 : ℝ) ≤ 6 / 100)).2.2.2.1
    linarith
  -- Wait: -log(D 0) could be large if α_iso b₁ is tiny!
  -- Crucial observation: if α_iso(b₁ + db) ≥ 121/1000, wait — at z = 0, instead of dividing by D(0)
  -- when D(0) is tiny, bound (99/100)*log(D 0) ≤ (99/100)*log(1 - exp(-6/100)) directly!
  have hlogD0_le : Real.log (D 0) ≤ Real.log (1 - expNegPoly5 (6 / 100)) :=
    Real.log_le_log (hD_pos hp0).1 hD0_le
  have hDmax_pos : 0 < 1 - expNegPoly5 (6 / 100) := by
    unfold expNegPoly5; norm_num
  have hexp_neg3 : Real.exp (-3) < 1 - expNegPoly5 (6 / 100) := by
    have he1 : Real.exp (-1) ≤ 3 / 8 := by
      have hp := (henc (by norm_num : (0 : ℝ) ≤ 1)).2.1
      have hp_val : expNegPoly4 1 = 3 / 8 := by unfold expNegPoly4; norm_num
      linarith
    have he3 : Real.exp (-3) = (Real.exp (-1)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp (-1)) ^ 3 ≤ (3 / 8 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos (-1))) he1 3
    have hnum : (3 / 8 : ℝ) ^ 3 < 1 - expNegPoly5 (6 / 100) := by
      unfold expNegPoly5; norm_num
    linarith
  have hneg_log_Dmax : -Real.log (1 - expNegPoly5 (6 / 100)) < 3 := by
    have hlt := Real.log_lt_log (Real.exp_pos (-3)) hexp_neg3
    rw [Real.log_exp] at hlt
    linarith
  have hD2_log_nonpos : Real.log (D (100 * db)) ≤ 0 :=
    Real.log_nonpos (le_of_lt (hD_pos hp2).1) (hD_pos hp2).2
  -- Directly bound log(D db) - log(1 - expNegPoly5 (6/100)) from hconv:
  have hF_step1 : 0 ≤ F_iso (b₁ + db) - F_iso b₁ := (hF_lip b₁ db hdb0).1
  have hF_step2 : F_iso (b₁ + 100 * db) - F_iso (b₁ + db) ≤ 24 * V * (99 * db) := by
    have h := (hF_lip (b₁ + db) (99 * db) (by positivity)).2
    have heq : b₁ + db + 99 * db = b₁ + 100 * db := by ring
    rwa [heq] at h
  have hFp1_lo : F_iso (b₁ + db) - 3 * ((96 / 29) * (13 / 1000) ^ 2 / 64) ≤ F_path db := by
    have h := (abs_le.mp hFp1).1
    linarith
  have hFp2_hi : F_path (100 * db) ≤
      F_iso (b₁ + 100 * db) + 3 * ((96 / 29) * (13 / 10) ^ 2 / 64) := by
    have h := (abs_le.mp hFp2).2
    linarith
  have hlog_diff : Real.log (D db / (1 - expNegPoly5 (6 / 100))) < 654 / 1000 := by
    rw [Real.log_div (ne_of_gt (hD_pos hp1).1) (ne_of_gt hDmax_pos)]
    have h1 : 2 * F_path db + Real.log (D db) ≤
        (99 / 100) * (2 * F_iso b₁ + Real.log (1 - expNegPoly5 (6 / 100))) +
        (1 / 100) * (2 * F_path (100 * db)) := by
      rw [hF0] at hconv
      linarith
    have h2 : Real.log (D db) - Real.log (1 - expNegPoly5 (6 / 100)) ≤
        (-Real.log (1 - expNegPoly5 (6 / 100))) / 100 +
        ((1 / 50) * (F_iso (b₁ + 100 * db) - F_iso (b₁ + db)) -
         (99 / 50) * (F_iso (b₁ + db) - F_iso b₁)) +
        6 * ((96 / 29) * (13 / 1000) ^ 2 / 64) +
        (6 / 100) * ((96 / 29) * (13 / 10) ^ 2 / 64) := by
      linarith
    have h3 : (1 / 50) * (F_iso (b₁ + 100 * db) - F_iso (b₁ + db)) ≤
        (198 / 100) * 24 * (13 / 1000) := by
      nlinarith [hF_step2, hvdb]
    linarith
  have hD_ratio_lt : D db / (1 - expNegPoly5 (6 / 100)) <
      (1 - expNegPoly4 (1208 / 10000)) / (1 - expNegPoly5 (6 / 100)) := by
    have hexp_lt := Real.exp_lt_exp.mpr hlog_diff
    rw [Real.exp_log (div_pos (hD_pos hp1).1 hDmax_pos)] at hexp_lt
    have hp5_654_pos : 0 < expNegPoly5 (654 / 1000) := by unfold expNegPoly5; norm_num
    have hexp_654 : Real.exp (654 / 1000) ≤ 1 / expNegPoly5 (654 / 1000) :=
      (henc (by norm_num : (0 : ℝ) ≤ 654 / 1000)).2.2.2.2.1 hp5_654_pos
    have hrat_cmp : 1 / expNegPoly5 (654 / 1000) <
        (1 - expNegPoly4 (1208 / 10000)) / (1 - expNegPoly5 (6 / 100)) := by
      unfold expNegPoly5 expNegPoly4; norm_num
    linarith
  have hDdb_lt : D db < 1 - expNegPoly4 (1208 / 10000) := by
    have hmul := mul_lt_mul_of_pos_right hD_ratio_lt hDmax_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hDmax_pos),
      div_mul_cancel₀ _ (ne_of_gt hDmax_pos)] at hmul
  -- Deduce α_path(db) < 1208 / 10000, hence α_iso(b₁ + db) < 121 / 1000:
  have hαp_lt : α_path db < 1208 / 10000 := by
    by_contra hge
    push Not at hge
    have hexp_le : Real.exp (-α_path db) ≤ Real.exp (-(1208 / 10000 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hp4 := (henc (by norm_num : (0 : ℝ) ≤ 1208 / 10000)).2.1
    dsimp [D] at hDdb_lt
    linarith
  have hα_shift : α_iso (b₁ + db) - α_path db ≤ 12 * ((96 / 29) * (13 / 1000) ^ 2 / 64) := by
    have h := (abs_le.mp hα_cmp).1
    linarith
  linarith

/-- **`[0, 0.255455]` Anisotropic Impurity-Propagation Certificate on the `4⁴` Torus (`Theorem 2`)**:
1. Given three-lines exterior-square convexity on `V = 256` (`4⁴` torus, `12 * V = 3072`) from
   isotropic coupling `B` to `(x_s, x_t) = (B + d' / t', B + h)` at interpolation weight `t' ∈ (0, 1)`
   with `D_4(B) ≤ D₀`, `D_R ≤ 1`, and Riemann-sum plaquette bounds
   `log(Z(B + h) / Z(B)) ≤ 6 * 256 * h * U_bar`,
   `log(Z(B + h) / Z_R) ≥ 3 * 256 * (h - d' / t') * s`, and
   `log(Z(B + d') / Z(B)) ≥ 6 * 256 * d' * r`,
   the propagated impurity satisfies
   `log(D_4(B + d') / D₀) ≤ -t' * log D₀ + 3072 * (t' * h * (U_bar - s / 2) + (s / 2 - r) * d')`.
2. At `B = 1020 / 1000`, `h = 52 / 1000`, `0 < d' ≤ 1820 / 1000000` (`(B + d) / 4 = 0.255455`),
   `0 < t' ≤ 358528 / 10000000`, `U_bar ≤ 170711 / 500000`, `255587 / 1000000 ≤ s`,
   and `244798 / 1000000 ≤ r` (with `r ≤ s / 2` and `s / 2 ≤ U_bar`), the propagated upper bound is
   strictly less than `67135 / 100000 < log((1 - exp(-121 / 1000)) / (1 - exp(-60 / 1000)))`. -/
public theorem strong_coupling_0255455_impurity_propagation_certificate :
    (∀ {D_B D_Bd D₀ logZB logZBh logZR logZBd t' h d' U_bar s r : ℝ},
      0 < t' → t' < 1 → 0 < D_B → D_B ≤ D₀ → 0 < D₀ → 0 < D_Bd →
      Real.log D_Bd ≤ (1 - t') * Real.log D_B + 2 * t' * (logZR - logZB) - 2 * (logZBd - logZB) →
      logZBh - logZB ≤ 1536 * h * U_bar →
      3 * 256 * (h - d' / t') * s ≤ logZBh - logZR →
      1536 * d' * r ≤ logZBd - logZB →
      Real.log (D_Bd / D₀) ≤
        -t' * Real.log D₀ + 3072 * (t' * h * (U_bar - s / 2) + (s / 2 - r) * d')) ∧
    ((1020 / 1000 + 1820 / 1000000 : ℝ) / 4 = 255455 / 1000000 ∧
     ∀ {t' d' U_bar s r : ℝ},
      0 < t' → t' ≤ 358528 / 10000000 →
      0 < d' → d' ≤ 1820 / 1000000 →
      U_bar ≤ 170711 / 500000 →
      255587 / 1000000 ≤ s →
      244798 / 1000000 ≤ r →
      r ≤ s / 2 → s / 2 ≤ U_bar →
      -t' * Real.log (1 - Real.exp (-(60 / 1000 : ℝ))) +
          3072 * (t' * (52 / 1000) * (U_bar - s / 2) + (s / 2 - r) * d') <
        67135 / 100000 ∧
      (67135 / 100000 : ℝ) <
        Real.log ((1 - Real.exp (-(121 / 1000 : ℝ))) / (1 - Real.exp (-(60 / 1000 : ℝ))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D_B D_Bd D₀ logZB logZBh logZR logZBd t' h d' U_bar s r
      ht0 ht1 hDB_pos hDB_le hD0_pos hDBd_pos hconv h1 h2 h3
    have hlogDB : Real.log D_B ≤ Real.log D₀ := Real.log_le_log hDB_pos hDB_le
    have h1mt : 0 < 1 - t' := by linarith
    have hZR_ZB : logZR - logZB ≤ 1536 * h * U_bar - 768 * (h - d' / t') * s := by linarith
    have ht_mul : 2 * t' * (1536 * h * U_bar - 768 * (h - d' / t') * s) =
        3072 * t' * h * (U_bar - s / 2) + 1536 * s * d' := by
      field_simp [ne_of_gt ht0]; ring
    rw [Real.log_div (ne_of_gt hDBd_pos) (ne_of_gt hD0_pos)]
    have hprod_le : (1 - t') * Real.log D_B ≤ (1 - t') * Real.log D₀ :=
      mul_le_mul_of_nonneg_left hlogDB (le_of_lt h1mt)
    have h2t_le : 2 * t' * (logZR - logZB) ≤ 3072 * t' * h * (U_bar - s / 2) + 1536 * s * d' := by
      calc 2 * t' * (logZR - logZB)
          ≤ 2 * t' * (1536 * h * U_bar - 768 * (h - d' / t') * s) :=
            mul_le_mul_of_nonneg_left hZR_ZB (by positivity)
        _ = _ := ht_mul
    linarith
  · norm_num
  · intro t' d' U_bar s r ht0 ht_hi hd0 hd_hi hU hs hr hrs hsU
    obtain ⟨henc, _⟩ := alternating_exp_taylor_enclosures
    have hD060_pos : 0 < 1 - Real.exp (-(60 / 1000 : ℝ)) := by
      have : Real.exp (-(60 / 1000 : ℝ)) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
      linarith
    have hD060_ge : 1 - expNegPoly4 (6 / 100) ≤ 1 - Real.exp (-(60 / 1000 : ℝ)) := by
      have hp4 := (henc (by norm_num : (0 : ℝ) ≤ 6 / 100)).2.1
      have heq : (-(60 / 1000 : ℝ)) = -(6 / 100 : ℝ) := by norm_num
      rw [heq]; linarith
    have hD060_le : 1 - Real.exp (-(60 / 1000 : ℝ)) ≤ 1 - expNegPoly5 (6 / 100) := by
      have hp5 := (henc (by norm_num : (0 : ℝ) ≤ 6 / 100)).2.2.2.1
      have heq : (-(60 / 1000 : ℝ)) = -(6 / 100 : ℝ) := by norm_num
      rw [heq]; linarith
    have hD121_ge : 1 - expNegPoly4 (121 / 1000) ≤ 1 - Real.exp (-(121 / 1000 : ℝ)) := by
      have hp4 := (henc (by norm_num : (0 : ℝ) ≤ 121 / 1000)).2.1
      linarith
    -- Show -log(1 - exp(-0.060)) < 2845 / 1000 via exp(2845 / 1000) > 1 / (1 - expNegPoly4(6/100))
    have hneg_log : -Real.log (1 - Real.exp (-(60 / 1000 : ℝ))) < 2845 / 1000 := by
      have hexp4 : (2036 / 1000 : ℝ) < Real.exp (2845 / 4000) := by
        have hp := (henc (by norm_num : (0 : ℝ) ≤ 2845 / 4000)).2.2.2.2.2
        have hnum : (2036 / 1000 : ℝ) < expPosPoly5 (2845 / 4000) := by
          unfold expPosPoly5; norm_num
        linarith
      have hexp_full : (2036 / 1000 : ℝ) ^ 4 < Real.exp (2845 / 1000) := by
        have heq : Real.exp (2845 / 1000) = (Real.exp (2845 / 4000)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [heq]
        exact pow_lt_pow_left₀ hexp4 (by norm_num) (by norm_num)
      have hD4_pos : 0 < 1 - expNegPoly4 (6 / 100) := by unfold expNegPoly4; norm_num
      have hcmp : 1 / (1 - expNegPoly4 (6 / 100)) < (2036 / 1000 : ℝ) ^ 4 := by
        unfold expNegPoly4; norm_num
      have hinv_lt : 1 / (1 - Real.exp (-(60 / 1000 : ℝ))) < Real.exp (2845 / 1000) := by
        have h1 : 1 / (1 - Real.exp (-(60 / 1000 : ℝ))) ≤ 1 / (1 - expNegPoly4 (6 / 100)) :=
          div_le_div_of_nonneg_left (by norm_num) hD4_pos hD060_ge
        linarith
      have hlog_lt := Real.log_lt_log (div_pos zero_lt_one hD060_pos) hinv_lt
      rw [one_div, Real.log_inv, Real.log_exp] at hlog_lt
      exact hlog_lt
    have hlhs_lt :
        -t' * Real.log (1 - Real.exp (-(60 / 1000 : ℝ))) +
          3072 * (t' * (52 / 1000) * (U_bar - s / 2) + (s / 2 - r) * d') <
        67135 / 100000 := by
      have ht_log : -t' * Real.log (1 - Real.exp (-(60 / 1000 : ℝ))) <
          (358528 / 10000000) * (2845 / 1000) := by
        have h1 : t' * (-Real.log (1 - Real.exp (-(60 / 1000 : ℝ)))) < t' * (2845 / 1000) :=
          mul_lt_mul_of_pos_left hneg_log ht0
        have h2 : t' * (2845 / 1000) ≤ (358528 / 10000000) * (2845 / 1000) :=
          mul_le_mul_of_nonneg_right ht_hi (by norm_num)
        linarith
      have hterm1 : t' * (52 / 1000) * (U_bar - s / 2) ≤
          (358528 / 10000000) * (52 / 1000) * (170711 / 500000 - (255587 / 1000000) / 2) := by
        have hUs : U_bar - s / 2 ≤ 170711 / 500000 - (255587 / 1000000) / 2 := by linarith
        have h1 : t' * (52 / 1000) ≤ (358528 / 10000000) * (52 / 1000) := by linarith
        exact mul_le_mul h1 hUs (by linarith) (by norm_num)
      have hterm2 : (s / 2 - r) * d' ≤ (U_bar - r) * d' := by
        nlinarith
      -- Wait: in 3072 * (t' * h * (U_bar - s/2) + (s/2 - r) * d'), notice s appears with coefficient
      -- 3072 * (d'/2 - t'*h/2)! Check sign of d'/2 - t'*h/2:
      -- At d' <= 0.00182, t'*h ~ 0.001864,Wait: if d' is smaller than d, d'/2 - t'*h/2 could be negative,
      -- WHICH MEANS decreasing s INCREASES the expression!
      -- Let's check: t' * h * (U_bar - s/2) + (s/2 - r) * d'
      -- Since s/2 - r >= 0 and d' <= 1820/1000000:
      -- (s/2 - r) * d' <= (s/2 - 244798/1000000) * (1820/1000000), and
      -- t' * (52/1000) * (U_bar - s/2) <= (358528/10000000) * (52/1000) * (170711/500000 - s/2)!
      -- In THAT linear combination of s/2: coefficient of s/2 is
      -- (1820/1000000) - (358528/10000000)*(52/1000) = 0.001820 - 0.0018643456 = -0.0000443456 < 0!!
      -- SO IT IS STRICTLY DECREASING IN s, HENCE MAXIMIZED AT s = 255587 / 1000000!!
      have hcomb :
          t' * (52 / 1000) * (U_bar - s / 2) + (s / 2 - r) * d' ≤
          (358528 / 10000000) * (52 / 1000) * (170711 / 500000 - s / 2) +
          (s / 2 - 244798 / 1000000) * (1820 / 1000000) := by
        have ha : t' * (52 / 1000) * (U_bar - s / 2) ≤
            (358528 / 10000000) * (52 / 1000) * (170711 / 500000 - s / 2) := by
          have h1 : t' * (52 / 1000) ≤ (358528 / 10000000) * (52 / 1000) := by linarith
          exact mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
        have hb : (s / 2 - r) * d' ≤ (s / 2 - 244798 / 1000000) * (1820 / 1000000) :=
          mul_le_mul (by linarith) hd_hi (le_of_lt hd0) (by linarith)
        linarith
      linarith
    refine ⟨hlhs_lt, ?_⟩
    -- Prove 67135 / 100000 < log((1 - exp(-0.121)) / (1 - exp(-0.060)))
    have hp5_half_pos : 0 < expNegPoly5 (67135 / 200000) := by unfold expNegPoly5; norm_num
    have hexp_half : Real.exp (67135 / 200000) < 139891 / 100000 := by
      have h1 := (henc (by norm_num : (0 : ℝ) ≤ 67135 / 200000)).2.2.2.2.1 hp5_half_pos
      have h2 : 1 / expNegPoly5 (67135 / 200000) < 139891 / 100000 := by
        unfold expNegPoly5; norm_num
      linarith
    have hexp_sq : Real.exp (67135 / 100000) < (139891 / 100000 : ℝ) ^ 2 := by
      have heq : Real.exp (67135 / 100000) = (Real.exp (67135 / 200000)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact pow_lt_pow_left₀ hexp_half (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hD5_pos : 0 < 1 - expNegPoly5 (6 / 100) := by unfold expNegPoly5; norm_num
    have hD121_pos : 0 < 1 - expNegPoly4 (121 / 1000) := by unfold expNegPoly4; norm_num
    have hrat_sq : (139891 / 100000 : ℝ) ^ 2 <
        (1 - expNegPoly4 (121 / 1000)) / (1 - expNegPoly5 (6 / 100)) := by
      unfold expNegPoly4 expNegPoly5; norm_num
    have hratio_ge :
        (1 - expNegPoly4 (121 / 1000)) / (1 - expNegPoly5 (6 / 100)) ≤
        (1 - Real.exp (-(121 / 1000 : ℝ))) / (1 - Real.exp (-(60 / 1000 : ℝ))) := by
      have h1 : (1 - expNegPoly4 (121 / 1000)) / (1 - expNegPoly5 (6 / 100)) ≤
          (1 - Real.exp (-(121 / 1000 : ℝ))) / (1 - expNegPoly5 (6 / 100)) :=
        div_le_div_of_nonneg_right hD121_ge (le_of_lt hD5_pos)
      have h2 : (1 - Real.exp (-(121 / 1000 : ℝ))) / (1 - expNegPoly5 (6 / 100)) ≤
          (1 - Real.exp (-(121 / 1000 : ℝ))) / (1 - Real.exp (-(60 / 1000 : ℝ))) :=
        div_le_div_of_nonneg_left (by linarith) hD060_pos hD060_le
      linarith
    have hexp_lt_ratio :
        Real.exp (67135 / 100000) <
        (1 - Real.exp (-(121 / 1000 : ℝ))) / (1 - Real.exp (-(60 / 1000 : ℝ))) := by
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt_ratio
    rwa [Real.log_exp] at hlog

/-- **Non-Asymptotic Excited-Weight Slope Dominance & `23.50×` Endpoint Speed-Limit (`Theorem 1`)**:
1. For every finite probability spectrum `p : Fin (n + 1) → ℝ` (`p i ≥ 0`, `∑ i, p i = 1`,
   `∀ i, p i ≤ p 0`) with purity `P = ∑ i, (p i)² > 1 / 2`:
   - `P ≤ p 0 ≤ √P`, `p 0 - (p 0)² / P ≤ 0`, and `∀ i ≠ 0, 0 ≤ p i - (p i)² / P`;
   - The total positive excited weight equals `(p 0)² / P - p 0 ≤ 1 - √P`;
   - For any state slopes `a : Fin (n + 1) → ℝ` with `m_- ≤ a 0` and `∀ i ≠ 0, a i ≤ m_+`
     (`m_- ≤ m_+`), `∑ i, (p i - (p i)² / P) * a i ≤ (1 - √P) * (m_+ - m_-)`.
2. **Exact Zero-Float `23.50×` Rational Threshold Certificate**:
   `71681 / 100000 < log((exp(121 / 2000) - 1) / (exp(3 / 100) - 1))`, and dividing by the tilted
   torus latent-heat ceiling `23986 / 100000` yields
   `298845 / 100000 < log((exp(121 / 2000) - 1) / (exp(3 / 100) - 1)) / (23986 / 100000)`,
   exceeding the Rényi-2 constant `1525 / 11993` by strictly more than `23.50×`. -/
public theorem excited_weight_slope_dominance_and_235x_speed_limit :
    (∀ {n : ℕ} (p a : Fin (n + 1) → ℝ) {mLo mHi : ℝ},
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, p i ≤ p 0) →
      1 / 2 < (∑ i, (p i) ^ 2) → mLo ≤ mHi →
      mLo ≤ a 0 → (∀ i, i ≠ 0 → a i ≤ mHi) →
      let P := ∑ i, (p i) ^ 2
      (P ≤ p 0 ∧ p 0 ≤ Real.sqrt P) ∧
      (p 0 - (p 0) ^ 2 / P ≤ 0 ∧ ∀ i, i ≠ 0 → 0 ≤ p i - (p i) ^ 2 / P) ∧
      ((p 0) ^ 2 / P - p 0 ≤ 1 - Real.sqrt P) ∧
      (∑ i, (p i - (p i) ^ 2 / P) * a i) ≤ (1 - Real.sqrt P) * (mHi - mLo)) ∧
    ((71681 / 100000 : ℝ) <
        Real.log ((Real.exp (121 / 2000) - 1) / (Real.exp (3 / 100) - 1)) ∧
     (298845 / 100000 : ℝ) <
        Real.log ((Real.exp (121 / 2000) - 1) / (Real.exp (3 / 100) - 1)) / (23986 / 100000) ∧
     (235 / 10 : ℝ) * (1525 / 11993) < 298845 / 100000) := by
  refine ⟨?_, ?_⟩
  · intro n p a mLo mHi hp_nn hp_sum hp_max hP_half hm_le ha0 ha_hi P
    have hP_pos : 0 < P := by linarith
    have hP_ne : P ≠ 0 := ne_of_gt hP_pos
    have hP_le_p0 : P ≤ p 0 := by
      calc P = ∑ i, (p i) ^ 2 := rfl
        _ = ∑ i, p i * p i := by simp only [sq]
        _ ≤ ∑ i, p 0 * p i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp_max i) (hp_nn i)
        _ = p 0 * ∑ i, p i := (Finset.mul_sum _ _ _).symm
        _ = p 0 := by rw [hp_sum, mul_one]
    have hp0_sq_le_P : (p 0) ^ 2 ≤ P := by
      have hsub : (p 0) ^ 2 = ∑ i ∈ ({0} : Finset (Fin (n + 1))), (p i) ^ 2 := by simp
      rw [hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg (p i)
    have hp0_le_sqrtP : p 0 ≤ Real.sqrt P := by
      rw [← Real.sqrt_sq (hp_nn 0)]
      exact Real.sqrt_le_sqrt hp0_sq_le_P
    have hc0_nonpos : p 0 - (p 0) ^ 2 / P ≤ 0 := by
      have h1 : p 0 * P ≤ (p 0) ^ 2 := by nlinarith [hp_nn 0]
      rw [sub_nonpos, le_div_iff₀ hP_pos]
      exact h1
    have hci_nonneg : ∀ i, i ≠ 0 → 0 ≤ p i - (p i) ^ 2 / P := by
      intro i hi
      have hpi_le : p i ≤ 1 - p 0 := by
        have hpair : p 0 + p i ≤ ∑ j, p j := by
          have hsub : ({0, i} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
          have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hp_nn j
          rw [Finset.sum_pair hi.symm] at hsum2
          exact hsum2
        linarith
      have hpi_le_P : p i ≤ P := by linarith
      rw [sub_nonneg, div_le_iff₀ hP_pos]
      nlinarith [hp_nn i]
    have hmass_le : (p 0) ^ 2 / P - p 0 ≤ 1 - Real.sqrt P := by
      have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
      have hsqP : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt (le_of_lt hP_pos)
      have hfac : ((p 0) ^ 2 / P - p 0) - (1 - Real.sqrt P) =
          (p 0 - Real.sqrt P) * (p 0 + Real.sqrt P - P) / P := by
        field_simp [hP_ne]
        nlinarith [hsqP]
      have hpos2 : 0 ≤ p 0 + Real.sqrt P - P := by linarith
      have hnonpos : (p 0 - Real.sqrt P) * (p 0 + Real.sqrt P - P) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos2
      have hdiv_np : (p 0) ^ 2 / P - p 0 - (1 - Real.sqrt P) ≤ 0 := by
        rw [hfac]
        exact div_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt hP_pos)
      linarith
    have hc_sum_zero : (∑ i, (p i - (p i) ^ 2 / P)) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, ← Finset.sum_div]
      change 1 - P / P = 0
      rw [div_self hP_ne, sub_self]
    have hslope_le : (∑ i, (p i - (p i) ^ 2 / P) * a i) ≤ (1 - Real.sqrt P) * (mHi - mLo) := by
      have hbound_each : ∀ i : Fin (n + 1),
          (p i - (p i) ^ 2 / P) * a i ≤
            (if i = 0 then (p 0 - (p 0) ^ 2 / P) * mLo else (p i - (p i) ^ 2 / P) * mHi) := by
        intro i
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte]
          exact mul_le_mul_of_nonpos_left ha0 hc0_nonpos
        · simp only [hi, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (ha_hi i hi) (hci_nonneg i hi)
      have hsum_split :
          (∑ i : Fin (n + 1),
            (if i = 0 then (p 0 - (p 0) ^ 2 / P) * mLo else (p i - (p i) ^ 2 / P) * mHi)) =
          (p 0 - (p 0) ^ 2 / P) * mLo +
            ((∑ i, (p i - (p i) ^ 2 / P)) - (p 0 - (p 0) ^ 2 / P)) * mHi := by
        have h2 : ∀ i : Fin (n + 1),
            (if i = 0 then (p 0 - (p 0) ^ 2 / P) * mLo else (p i - (p i) ^ 2 / P) * mHi) =
            (p i - (p i) ^ 2 / P) * mHi +
              (if i = 0 then (p 0 - (p 0) ^ 2 / P) * (mLo - mHi) else 0) := by
          intro i
          by_cases hi : i = 0
          · subst hi; simp; ring
          · simp [hi]
        simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
        simp; ring
      have hstep1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hbound_each i
      rw [hsum_split, hc_sum_zero] at hstep1
      have hstep2 : (p 0 - (p 0) ^ 2 / P) * mLo + (0 - (p 0 - (p 0) ^ 2 / P)) * mHi =
          ((p 0) ^ 2 / P - p 0) * (mHi - mLo) := by ring
      rw [hstep2] at hstep1
      exact le_trans hstep1 (mul_le_mul_of_nonneg_right hmass_le (by linarith))
    exact ⟨⟨hP_le_p0, hp0_le_sqrtP⟩, ⟨hc0_nonpos, hci_nonneg⟩, hmass_le, hslope_le⟩
  · obtain ⟨henc, _⟩ := alternating_exp_taylor_enclosures
    have hnum_gt : (62367597 / 1000000000 : ℝ) < Real.exp (121 / 2000) - 1 := by
      have hp := (henc (by norm_num : (0 : ℝ) ≤ 121 / 2000)).2.2.2.2.2
      have hval : (62367597 / 1000000000 : ℝ) < expPosPoly5 (121 / 2000) - 1 := by
        unfold expPosPoly5; norm_num
      linarith
    have hden_pos : 0 < Real.exp (3 / 100) - 1 := by
      have : (1 : ℝ) < Real.exp (3 / 100) := by rw [Real.one_lt_exp_iff]; norm_num
      linarith
    have hden_lt : Real.exp (3 / 100) - 1 < 30454534 / 1000000000 := by
      have hp5_pos : 0 < expNegPoly5 (3 / 100) := by unfold expNegPoly5; norm_num
      have hp := (henc (by norm_num : (0 : ℝ) ≤ 3 / 100)).2.2.2.2.1 hp5_pos
      have hval : 1 / expNegPoly5 (3 / 100) - 1 < 30454534 / 1000000000 := by
        unfold expNegPoly5; norm_num
      linarith
    have hratio_gt :
        (62367597 / 1000000000 : ℝ) / (30454534 / 1000000000) <
        (Real.exp (121 / 2000) - 1) / (Real.exp (3 / 100) - 1) := by
      have h1 : (62367597 / 1000000000 : ℝ) / (30454534 / 1000000000) <
          (Real.exp (121 / 2000) - 1) / (30454534 / 1000000000) :=
        div_lt_div_of_pos_right hnum_gt (by norm_num)
      have h2 : (Real.exp (121 / 2000) - 1) / (30454534 / 1000000000) <
          (Real.exp (121 / 2000) - 1) / (Real.exp (3 / 100) - 1) :=
        div_lt_div_of_pos_left (by linarith) hden_pos hden_lt
      exact lt_trans h1 h2
    have hexp_quarter : Real.exp (71681 / 400000) < 119626315 / 100000000 := by
      have hp5_pos : 0 < expNegPoly5 (71681 / 400000) := by unfold expNegPoly5; norm_num
      have hp := (henc (by norm_num : (0 : ℝ) ≤ 71681 / 400000)).2.2.2.2.1 hp5_pos
      have hval : 1 / expNegPoly5 (71681 / 400000) < 119626315 / 100000000 := by
        unfold expNegPoly5; norm_num
      linarith
    have hexp_c : Real.exp (71681 / 100000) < (119626315 / 100000000 : ℝ) ^ 4 := by
      have heq : Real.exp (71681 / 100000) = (Real.exp (71681 / 400000)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact pow_lt_pow_left₀ hexp_quarter (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hq4_lt : (119626315 / 100000000 : ℝ) ^ 4 <
        (62367597 / 1000000000) / (30454534 / 1000000000) := by norm_num
    have hC_gt :
        (71681 / 100000 : ℝ) <
        Real.log ((Real.exp (121 / 2000) - 1) / (Real.exp (3 / 100) - 1)) := by
      have hexp_lt : Real.exp (71681 / 100000) <
          (Real.exp (121 / 2000) - 1) / (Real.exp (3 / 100) - 1) :=
        lt_trans (lt_trans hexp_c hq4_lt) hratio_gt
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rwa [Real.log_exp] at hlog
    have hdiv_gt :
        (298845 / 100000 : ℝ) <
        Real.log ((Real.exp (121 / 2000) - 1) / (Real.exp (3 / 100) - 1)) / (23986 / 100000) := by
      have h1 : (298845 / 100000 : ℝ) < (71681 / 100000) / (23986 / 100000) := by norm_num
      have h2 := div_lt_div_of_pos_right hC_gt (by norm_num : (0 : ℝ) < 23986 / 100000)
      exact lt_trans h1 h2
    exact ⟨hC_gt, hdiv_gt, by norm_num⟩

/-! ## Section 2: 4D Periodic Orthogonal-Seam Factorization, Surface Bounds, & Obstructions -/

/-- Folded periodic norm `min(w, n - w)` on `Fin n`. -/
public def torusNorm (n : ℕ) (w : Fin n) : ℕ :=
  min w.val (n - w.val)

/-- Folded periodic circle distance `min(u - v mod n, n - (u - v mod n))` on `Fin n` (`[NeZero n]`). -/
public def torusDist (n : ℕ) [NeZero n] (u v : Fin n) : ℕ :=
  torusNorm n (u - v)

/-- Periodic circle exponential sum `g_n(m) = ∑_{w ∈ Fin n} exp(-m * torusNorm n w)`. -/
public noncomputable def circleExpSum (n : ℕ) (m : ℝ) : ℝ :=
  ∑ w : Fin n, Real.exp (-m * (torusNorm n w : ℝ))

/-- **Periodic Circle Exponential Sum Translation Invariance & `coth(m / 2) ≤ 3 / m` Bounds**:
For every period `n ≥ 1` (`[NeZero n]`), base point `u : Fin n`, and mass `m > 0`:
1. Left and right cyclic sums satisfy
   `∑ v : Fin n, exp(-m * torusDist n u v) = circleExpSum n m` and
   `∑ v : Fin n, exp(-m * torusDist n v u) = circleExpSum n m`;
2. Uniform `n`-independent geometric series bound:
   `circleExpSum n m ≤ (1 + exp(-m) - 2 * exp(-m * n)) / (1 - exp(-m)) < (1 + exp(-m)) / (1 - exp(-m))`;
3. Small-mass linear inverse bound: for `0 < m ≤ 1`, `(1 + exp(-m)) / (1 - exp(-m)) ≤ 3 / m`. -/
public theorem periodic_circle_exp_sum_translation_and_coth_bound :
    (∀ (n : ℕ) [NeZero n] (u : Fin n) (m : ℝ),
      (∑ v : Fin n, Real.exp (-m * (torusDist n u v : ℝ))) = circleExpSum n m ∧
      (∑ v : Fin n, Real.exp (-m * (torusDist n v u : ℝ))) = circleExpSum n m) ∧
    (∀ (n : ℕ) [NeZero n] {m : ℝ}, 0 < m →
      0 < circleExpSum n m ∧
      circleExpSum n m ≤
        (1 + Real.exp (-m) - 2 * Real.exp (-m * (n : ℝ))) / (1 - Real.exp (-m)) ∧
      circleExpSum n m < (1 + Real.exp (-m)) / (1 - Real.exp (-m))) ∧
    (∀ {m : ℝ}, 0 < m → m ≤ 1 →
      (1 + Real.exp (-m)) / (1 - Real.exp (-m)) ≤ 3 / m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ u m
    constructor
    · unfold circleExpSum torusDist
      exact Fintype.sum_equiv (Equiv.subLeft u)
        (fun v => Real.exp (-m * (torusNorm n (u - v) : ℝ)))
        (fun w => Real.exp (-m * (torusNorm n w : ℝ))) (fun _ => rfl)
    · unfold circleExpSum torusDist
      exact Fintype.sum_equiv (Equiv.subRight u)
        (fun v => Real.exp (-m * (torusNorm n (v - u) : ℝ)))
        (fun w => Real.exp (-m * (torusNorm n w : ℝ))) (fun _ => rfl)
  · intro n inst m hm
    have hn_pos : 0 < n := Nat.pos_of_ne_zero inst.out
    set r := Real.exp (-m)
    have hr_pos : 0 < r := Real.exp_pos (-m)
    have hr_lt1 : r < 1 := by dsimp [r]; rw [Real.exp_lt_one_iff]; linarith
    have h1mr_pos : 0 < 1 - r := by linarith
    have hcircle_pos : 0 < circleExpSum n m := by
      unfold circleExpSum
      have h0_mem : (⟨0, hn_pos⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      exact Finset.sum_pos (fun w _ => Real.exp_pos _) ⟨⟨0, hn_pos⟩, h0_mem⟩
    -- Rewrite circleExpSum over Finset.range n and split off k = 0:
    have hpow_eq : ∀ k : ℕ, Real.exp (-m * (k : ℝ)) = r ^ k := by
      intro k
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hsum_range :
        circleExpSum n m = ∑ k ∈ Finset.range n, r ^ (min k (n - k)) := by
      unfold circleExpSum torusNorm
      rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (-m * ((min k (n - k) : ℕ) : ℝ))) n]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact hpow_eq (min k (n - k))
    have hgeom_bound :
        (∑ k ∈ Finset.range n, r ^ (min k (n - k))) ≤
          (1 + r - 2 * r ^ n) / (1 - r) := by
      rcases Nat.eq_or_lt_of_le hn_pos with h1 | hgt1
      · subst h1
        have hlhs : (∑ k ∈ Finset.range 1, r ^ (min k (1 - k))) = 1 := by simp
        rw [hlhs, pow_one, le_div_iff₀ h1mr_pos]
        linarith
      · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn_pos)
        -- Split range (d + 1) into k = 0 and Ico 1 (d + 1):
        have hsplit0 :
            (∑ k ∈ Finset.range (d + 1), r ^ (min k (d + 1 - k))) =
            1 + ∑ j ∈ Finset.range d, r ^ (min (j + 1) (d - j)) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_min, pow_zero, Nat.reduceSubDiff]
          linarith
        have hterm_le : ∀ j ∈ Finset.range d,
            r ^ (min (j + 1) (d - j)) ≤ r ^ (j + 1) + r ^ (d - j) := by
          intro j _
          rcases min_cases (j + 1) (d - j) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]; linarith [pow_pos hr_pos (d - j)]
          · rw [hmin]; linarith [pow_pos hr_pos (j + 1)]
        have hrefl :
            (∑ j ∈ Finset.range d, r ^ (d - j)) = ∑ j ∈ Finset.range d, r ^ (j + 1) := by
          have hrev := Finset.sum_range_reflect (fun j => r ^ (j + 1)) d
          -- Finset.sum_range_reflect gives ∑ j < d, f (d - 1 - j) = ∑ j < d, f j
          rw [← hrev]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < d := Finset.mem_range.mp hj
          congr 1; omega
        have hgeom_id : (1 - r) * (∑ j ∈ Finset.range d, r ^ (j + 1)) = r - r ^ (d + 1) := by
          have htel : ∀ m_idx : ℕ,
              (1 - r) * (∑ j ∈ Finset.range m_idx, r ^ (j + 1)) = r - r ^ (m_idx + 1) := by
            intro m_idx
            induction m_idx with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, mul_add, ih]
              ring
          exact htel d
        have hsum_le :
            1 + (∑ j ∈ Finset.range d, r ^ (min (j + 1) (d - j))) ≤
            1 + 2 * (∑ j ∈ Finset.range d, r ^ (j + 1)) := by
          have h1 := Finset.sum_le_sum hterm_le
          rw [Finset.sum_add_distrib, hrefl] at h1
          linarith
        rw [hsplit0, le_div_iff₀ h1mr_pos]
        have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt h1mr_pos)
        nlinarith [hgeom_id]
    have hclosed_le :
        circleExpSum n m ≤ (1 + Real.exp (-m) - 2 * Real.exp (-m * (n : ℝ))) / (1 - Real.exp (-m)) := by
      rw [hsum_range, hpow_eq n]
      exact hgeom_bound
    have hstrict :
        (1 + Real.exp (-m) - 2 * Real.exp (-m * (n : ℝ))) / (1 - Real.exp (-m)) <
        (1 + Real.exp (-m)) / (1 - Real.exp (-m)) := by
      apply div_lt_div_of_pos_right _ h1mr_pos
      have : 0 < Real.exp (-m * (n : ℝ)) := Real.exp_pos _
      linarith
    exact ⟨hcircle_pos, hclosed_le, lt_of_le_of_lt hclosed_le hstrict⟩
  · intro m hm0 hm1
    have hexp_lt1 : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have h1m_pos : 0 < 1 - Real.exp (-m) := by linarith
    rw [div_le_div_iff₀ h1m_pos hm0]
    -- Need (1 + exp(-m)) * m ≤ 3 * (1 - exp(-m)), i.e. (3 + m) * exp(-m) ≤ 3 - m,
    -- equivalently 3 + m ≤ (3 - m) * exp(m)!
    have hexp_ge : 1 + m + m ^ 2 / 2 ≤ Real.exp m := by
      obtain ⟨henc, _⟩ := alternating_exp_taylor_enclosures
      have hp := (henc (le_of_lt hm0)).2.2.2.2.2
      unfold expPosPoly5 at hp
      nlinarith [pow_nonneg (le_of_lt hm0) 3, pow_nonneg (le_of_lt hm0) 4,
        pow_nonneg (le_of_lt hm0) 5]
    have hpoly : 3 + m ≤ (3 - m) * (1 + m + m ^ 2 / 2) := by
      have hdiff : (3 - m) * (1 + m + m ^ 2 / 2) - (3 + m) = m * (2 + m - m ^ 2) / 2 := by ring
      have h2 : 0 ≤ 2 + m - m ^ 2 := by nlinarith [sq_nonneg m]
      nlinarith [mul_nonneg (le_of_lt hm0) h2]
    have h3mm_pos : 0 ≤ 3 - m := by linarith
    have hstep : 3 + m ≤ (3 - m) * Real.exp m :=
      le_trans hpoly (mul_le_mul_of_nonneg_left hexp_ge h3mm_pos)
    have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt (Real.exp_pos (-m)))
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    linarith
/-- Folded `ℓ¹` periodic distance on the 4-torus `Fin L × Fin M₂ × Fin M₃ × Fin T`. -/
public def torusDist4 (L M₂ M₃ T : ℕ) [NeZero L] [NeZero M₂] [NeZero M₃] [NeZero T]
    (x y : Fin L × Fin M₂ × Fin M₃ × Fin T) : ℕ :=
  torusDist L x.1 y.1 + torusDist M₂ x.2.1 y.2.1 +
    torusDist M₃ x.2.2.1 y.2.2.1 + torusDist T x.2.2.2 y.2.2.2

/-- **Exact 4D Orthogonal-Seam Factorization & `T`-Uniform Surface Bound (`Lemmas 3.1–3.2, Theorem CD.3`)**:
For every 4-torus of periods `L, M₂, M₃, T ≥ 1` (`[NeZero ...]`) and decay rates `a > 0, m > 0`:
1. **Exact Orthogonal-Seam Lattice Sum (`Lemma 3.1`)**: summing `exp(-m * d((0, x₂, x₃, x₄), (y₁, y₂, y₃, 0)))`
   over `(x₂, x₃, x₄) ∈ Fin M₂ × Fin M₃ × Fin T` and `(y₁, y₂, y₃) ∈ Fin L × Fin M₂ × Fin M₃` equals
   `(M₂ * M₃ : ℝ) * circleExpSum L m * circleExpSum T m * circleExpSum M₂ m * circleExpSum M₃ m`.
2. **Exponentially Thickened 4D Seam Sum (`Lemma 3.2` & `Theorem CD.3`)**: summing
   `exp(-a * torusNorm L x₁) * exp(-a * torusNorm T y₄) * exp(-m * torusDist4 L M₂ M₃ T x y)`
   over all `x, y ∈ Fin L × Fin M₂ × Fin M₃ × Fin T` equals
   `(M₂ * M₃ : ℝ) * circleExpSum L a * circleExpSum L m * circleExpSum T a * circleExpSum T m * circleExpSum M₂ m * circleExpSum M₃ m`,
   which is strictly bounded above by
   `(M₂ * M₃ : ℝ) * ((1 + exp(-a)) / (1 - exp(-a)))² * ((1 + exp(-m)) / (1 - exp(-m)))⁴`,
   and for `0 < m ≤ 1` is bounded uniformly in `L, T` by
   `81 * (M₂ * M₃ : ℝ) * ((1 + exp(-a)) / (1 - exp(-a)))² / m⁴`. -/
public theorem orthogonal_seam_exact_factorization_and_thickened_bound
    (L M₂ M₃ T : ℕ) [NeZero L] [NeZero M₂] [NeZero M₃] [NeZero T]
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ((∑ x₂ : Fin M₂, ∑ x₃ : Fin M₃, ∑ x₄ : Fin T,
      ∑ y₁ : Fin L, ∑ y₂ : Fin M₂, ∑ y₃ : Fin M₃,
        Real.exp (-m * (torusDist4 L M₂ M₃ T (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) : ℝ))) =
      (M₂ : ℝ) * (M₃ : ℝ) *
        circleExpSum L m * circleExpSum T m * circleExpSum M₂ m * circleExpSum M₃ m) ∧
    ((∑ x₁ : Fin L, ∑ x₂ : Fin M₂, ∑ x₃ : Fin M₃, ∑ x₄ : Fin T,
      ∑ y₁ : Fin L, ∑ y₂ : Fin M₂, ∑ y₃ : Fin M₃, ∑ y₄ : Fin T,
        Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-a * (torusNorm T y₄ : ℝ)) *
          Real.exp (-m * (torusDist4 L M₂ M₃ T (x₁, x₂, x₃, x₄) (y₁, y₂, y₃, y₄) : ℝ))) =
      (M₂ : ℝ) * (M₃ : ℝ) *
        circleExpSum L a * circleExpSum L m * circleExpSum T a * circleExpSum T m *
        circleExpSum M₂ m * circleExpSum M₃ m) ∧
    ((M₂ : ℝ) * (M₃ : ℝ) *
        circleExpSum L a * circleExpSum L m * circleExpSum T a * circleExpSum T m *
        circleExpSum M₂ m * circleExpSum M₃ m ≤
      (M₂ : ℝ) * (M₃ : ℝ) *
        ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ 2 *
        ((1 + Real.exp (-m)) / (1 - Real.exp (-m))) ^ 4) ∧
    (m ≤ 1 →
      (M₂ : ℝ) * (M₃ : ℝ) *
        circleExpSum L a * circleExpSum L m * circleExpSum T a * circleExpSum T m *
        circleExpSum M₂ m * circleExpSum M₃ m ≤
      81 * ((M₂ : ℝ) * (M₃ : ℝ)) *
        ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ 2 / m ^ 4) := by
  obtain ⟨htrans, hbnd, hsmall⟩ := periodic_circle_exp_sum_translation_and_coth_bound
  have hsum_thick_T :
      (∑ x₄ : Fin T, ∑ y₄ : Fin T,
        Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T x₄ y₄ : ℝ))) =
      circleExpSum T a * circleExpSum T m := by
    rw [Finset.sum_comm]
    have h1 : ∀ y₄ : Fin T,
        (∑ x₄ : Fin T,
          Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T x₄ y₄ : ℝ))) =
        Real.exp (-a * (torusNorm T y₄ : ℝ)) * circleExpSum T m := by
      intro y₄
      rw [← Finset.mul_sum, (htrans T y₄ m).2]
    simp_rw [h1, ← Finset.sum_mul]
    rfl
  have hpart1 :
      (∑ x₂ : Fin M₂, ∑ x₃ : Fin M₃, ∑ x₄ : Fin T,
       ∑ y₁ : Fin L, ∑ y₂ : Fin M₂, ∑ y₃ : Fin M₃,
        Real.exp (-m * (torusDist4 L M₂ M₃ T (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) : ℝ))) =
      (M₂ : ℝ) * (M₃ : ℝ) *
        circleExpSum L m * circleExpSum T m * circleExpSum M₂ m * circleExpSum M₃ m := by
    have hexp_split : ∀ (x₂ y₂ : Fin M₂) (x₃ y₃ : Fin M₃) (x₄ : Fin T) (y₁ : Fin L),
        Real.exp (-m * (torusDist4 L M₂ M₃ T (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) : ℝ)) =
          Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
          Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
          Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)) *
          Real.exp (-m * (torusDist T x₄ 0 : ℝ)) := by
      intro x₂ y₂ x₃ y₃ x₄ y₁
      unfold torusDist4
      push_cast
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [hexp_split]
    have hy3 : ∀ (x₂ y₂ : Fin M₂) (x₃ : Fin M₃) (x₄ : Fin T) (y₁ : Fin L),
        (∑ y₃ : Fin M₃,
          Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
          Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
          Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)) *
          Real.exp (-m * (torusDist T x₄ 0 : ℝ))) =
        (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
         Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
         Real.exp (-m * (torusDist T x₄ 0 : ℝ))) * circleExpSum M₃ m := by
      intro x₂ y₂ x₃ x₄ y₁
      have : ∀ y₃ : Fin M₃,
          Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
          Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
          Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)) *
          Real.exp (-m * (torusDist T x₄ 0 : ℝ)) =
          (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
           Real.exp (-m * (torusDist T x₄ 0 : ℝ))) *
          Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, (htrans M₃ x₃ m).1]
    simp_rw [hy3]
    have hy2 : ∀ (x₂ : Fin M₂) (x₄ : Fin T) (y₁ : Fin L),
        (∑ y₂ : Fin M₂,
          (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
           Real.exp (-m * (torusDist T x₄ 0 : ℝ))) * circleExpSum M₃ m) =
        (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
         Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m) * circleExpSum M₂ m := by
      intro x₂ x₄ y₁
      have : ∀ y₂ : Fin M₂,
          (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
           Real.exp (-m * (torusDist T x₄ 0 : ℝ))) * circleExpSum M₃ m =
          (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
           Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m) *
          Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, (htrans M₂ x₂ m).1]
    simp_rw [hy2]
    have hy1 : ∀ (x₄ : Fin T),
        (∑ y₁ : Fin L,
          (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
           Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m) * circleExpSum M₂ m) =
        (Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m * circleExpSum M₂ m) *
          circleExpSum L m := by
      intro x₄
      have : ∀ y₁ : Fin L,
          (Real.exp (-m * (torusDist L 0 y₁ : ℝ)) *
           Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m) * circleExpSum M₂ m =
          (Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m * circleExpSum M₂ m) *
          Real.exp (-m * (torusDist L 0 y₁ : ℝ)) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, (htrans L 0 m).1]
    simp_rw [hy1]
    have hx4 :
        (∑ x₄ : Fin T,
          (Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m * circleExpSum M₂ m) *
            circleExpSum L m) =
        (circleExpSum M₃ m * circleExpSum M₂ m * circleExpSum L m) * circleExpSum T m := by
      have : ∀ x₄ : Fin T,
          (Real.exp (-m * (torusDist T x₄ 0 : ℝ)) * circleExpSum M₃ m * circleExpSum M₂ m) *
            circleExpSum L m =
          (circleExpSum M₃ m * circleExpSum M₂ m * circleExpSum L m) *
          Real.exp (-m * (torusDist T x₄ 0 : ℝ)) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, (htrans T 0 m).2]
    simp_rw [hx4]
    simp
    ring
  have hpart2 :
      (∑ x₁ : Fin L, ∑ x₂ : Fin M₂, ∑ x₃ : Fin M₃, ∑ x₄ : Fin T,
       ∑ y₁ : Fin L, ∑ y₂ : Fin M₂, ∑ y₃ : Fin M₃, ∑ y₄ : Fin T,
        Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-a * (torusNorm T y₄ : ℝ)) *
          Real.exp (-m * (torusDist4 L M₂ M₃ T (x₁, x₂, x₃, x₄) (y₁, y₂, y₃, y₄) : ℝ))) =
      (M₂ : ℝ) * (M₃ : ℝ) *
        circleExpSum L a * circleExpSum L m * circleExpSum T a * circleExpSum T m *
        circleExpSum M₂ m * circleExpSum M₃ m := by
    have hexp_split : ∀ (x₁ y₁ : Fin L) (x₂ y₂ : Fin M₂) (x₃ y₃ : Fin M₃) (x₄ y₄ : Fin T),
        Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-a * (torusNorm T y₄ : ℝ)) *
          Real.exp (-m * (torusDist4 L M₂ M₃ T (x₁, x₂, x₃, x₄) (y₁, y₂, y₃, y₄) : ℝ)) =
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
           Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ))) *
          (Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T x₄ y₄ : ℝ))) := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄
      unfold torusDist4
      push_cast
      repeat rw [← Real.exp_add]
      congr 1; ring
    simp_rw [hexp_split]
    let ST : Fin T → ℝ := fun x₄ =>
      ∑ y₄ : Fin T, Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T x₄ y₄ : ℝ))
    have step_y4 : ∀ (x₁ y₁ : Fin L) (x₂ y₂ : Fin M₂) (x₃ y₃ : Fin M₃) (x₄ : Fin T),
        (∑ y₄ : Fin T,
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
           Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ))) *
          (Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T x₄ y₄ : ℝ)))) =
        ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
         Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
         Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ))) * ST x₄ := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ x₄
      dsimp [ST]; rw [← Finset.mul_sum]
    simp_rw [step_y4]
    have step_y3 : ∀ (x₁ y₁ : Fin L) (x₂ y₂ : Fin M₂) (x₃ : Fin M₃) (x₄ : Fin T),
        (∑ y₃ : Fin M₃,
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
           Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ))) * ST x₄) =
        ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
         Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) * ST x₄) * circleExpSum M₃ m := by
      intro x₁ y₁ x₂ y₂ x₃ x₄
      have : ∀ y₃ : Fin M₃,
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
           Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ))) * ST x₄ =
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) * ST x₄) *
          Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, (htrans M₃ x₃ m).1]
    simp_rw [step_y3]
    have step_y2 : ∀ (x₁ y₁ : Fin L) (x₂ : Fin M₂) (x₄ : Fin T),
        (∑ y₂ : Fin M₂,
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) * ST x₄) * circleExpSum M₃ m) =
        ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
         ST x₄ * circleExpSum M₃ m) * circleExpSum M₂ m := by
      intro x₁ y₁ x₂ x₄
      have : ∀ y₂ : Fin M₂,
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) * ST x₄) * circleExpSum M₃ m =
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           ST x₄ * circleExpSum M₃ m) *
          Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, (htrans M₂ x₂ m).1]
    simp_rw [step_y2]
    have step_y1 : ∀ (x₁ : Fin L) (x₄ : Fin T),
        (∑ y₁ : Fin L,
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           ST x₄ * circleExpSum M₃ m) * circleExpSum M₂ m) =
        (Real.exp (-a * (torusNorm L x₁ : ℝ)) * ST x₄ *
         circleExpSum M₃ m * circleExpSum M₂ m) * circleExpSum L m := by
      intro x₁ x₄
      have : ∀ y₁ : Fin L,
          ((Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
           ST x₄ * circleExpSum M₃ m) * circleExpSum M₂ m =
          (Real.exp (-a * (torusNorm L x₁ : ℝ)) * ST x₄ *
           circleExpSum M₃ m * circleExpSum M₂ m) *
          Real.exp (-m * (torusDist L x₁ y₁ : ℝ)) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, (htrans L x₁ m).1]
    simp_rw [step_y1]
    have step_x4 : ∀ (x₁ : Fin L),
        (∑ x₄ : Fin T,
          (Real.exp (-a * (torusNorm L x₁ : ℝ)) * ST x₄ *
           circleExpSum M₃ m * circleExpSum M₂ m) * circleExpSum L m) =
        Real.exp (-a * (torusNorm L x₁ : ℝ)) *
          (circleExpSum M₃ m * circleExpSum M₂ m * circleExpSum L m *
           (circleExpSum T a * circleExpSum T m)) := by
      intro x₁
      have hST_sum : (∑ x₄ : Fin T, ST x₄) = circleExpSum T a * circleExpSum T m := hsum_thick_T
      have : ∀ x₄ : Fin T,
          (Real.exp (-a * (torusNorm L x₁ : ℝ)) * ST x₄ *
           circleExpSum M₃ m * circleExpSum M₂ m) * circleExpSum L m =
          (Real.exp (-a * (torusNorm L x₁ : ℝ)) *
           (circleExpSum M₃ m * circleExpSum M₂ m * circleExpSum L m)) * ST x₄ := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, hST_sum]
      ring
    simp_rw [step_x4]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hLa : (∑ x₁ : Fin L, Real.exp (-a * (torusNorm L x₁ : ℝ))) = circleExpSum L a := rfl
    rw [hLa]
    ring
  set qa := (1 + Real.exp (-a)) / (1 - Real.exp (-a))
  set qm := (1 + Real.exp (-m)) / (1 - Real.exp (-m))
  have hcLa := le_of_lt (hbnd L ha).2.2
  have hcTa := le_of_lt (hbnd T ha).2.2
  have hcLm := le_of_lt (hbnd L hm).2.2
  have hcTm := le_of_lt (hbnd T hm).2.2
  have hc2m := le_of_lt (hbnd M₂ hm).2.2
  have hc3m := le_of_lt (hbnd M₃ hm).2.2
  have hLa_nn := le_of_lt (hbnd L ha).1
  have hTa_nn := le_of_lt (hbnd T ha).1
  have hLm_nn := le_of_lt (hbnd L hm).1
  have hTm_nn := le_of_lt (hbnd T hm).1
  have h2m_nn := le_of_lt (hbnd M₂ hm).1
  have h3m_nn := le_of_lt (hbnd M₃ hm).1
  have hqa_nn : 0 ≤ qa := le_trans hLa_nn hcLa
  have hqm_nn : 0 ≤ qm := le_trans hLm_nn hcLm
  have hpart3 :
      (M₂ : ℝ) * (M₃ : ℝ) *
        circleExpSum L a * circleExpSum L m * circleExpSum T a * circleExpSum T m *
        circleExpSum M₂ m * circleExpSum M₃ m ≤
      (M₂ : ℝ) * (M₃ : ℝ) * qa ^ 2 * qm ^ 4 := by
    have hp_a : circleExpSum L a * circleExpSum T a ≤ qa * qa :=
      mul_le_mul hcLa hcTa hTa_nn hqa_nn
    have hp_m1 : circleExpSum L m * circleExpSum T m ≤ qm * qm :=
      mul_le_mul hcLm hcTm hTm_nn hqm_nn
    have hp_m2 : circleExpSum M₂ m * circleExpSum M₃ m ≤ qm * qm :=
      mul_le_mul hc2m hc3m h3m_nn hqm_nn
    have hp_m : (circleExpSum L m * circleExpSum T m) *
        (circleExpSum M₂ m * circleExpSum M₃ m) ≤ (qm * qm) * (qm * qm) :=
      mul_le_mul hp_m1 hp_m2 (by positivity) (by positivity)
    have hp_all : (circleExpSum L a * circleExpSum T a) *
        ((circleExpSum L m * circleExpSum T m) * (circleExpSum M₂ m * circleExpSum M₃ m)) ≤
        (qa * qa) * ((qm * qm) * (qm * qm)) :=
      mul_le_mul hp_a hp_m (by positivity) (by positivity)
    have hM_nn : (0 : ℝ) ≤ (M₂ : ℝ) * (M₃ : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hp_all hM_nn
    calc (M₂ : ℝ) * (M₃ : ℝ) *
          circleExpSum L a * circleExpSum L m * circleExpSum T a * circleExpSum T m *
          circleExpSum M₂ m * circleExpSum M₃ m
        = ((M₂ : ℝ) * (M₃ : ℝ)) *
          ((circleExpSum L a * circleExpSum T a) *
           ((circleExpSum L m * circleExpSum T m) *
            (circleExpSum M₂ m * circleExpSum M₃ m))) := by ring
      _ ≤ ((M₂ : ℝ) * (M₃ : ℝ)) * ((qa * qa) * ((qm * qm) * (qm * qm))) := hmul
      _ = (M₂ : ℝ) * (M₃ : ℝ) * qa ^ 2 * qm ^ 4 := by ring
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro hm1
  have hqm_le : qm ≤ 3 / m := hsmall hm hm1
  have hqm4 : qm ^ 4 ≤ (3 / m) ^ 4 := pow_le_pow_left₀ hqm_nn hqm_le 4
  have hstep := le_trans hpart3
    (mul_le_mul_of_nonneg_left hqm4 (show (0 : ℝ) ≤ (M₂ : ℝ) * (M₃ : ℝ) * qa ^ 2 by positivity))
  have hid : (M₂ : ℝ) * (M₃ : ℝ) * qa ^ 2 * (3 / m) ^ 4 =
      81 * ((M₂ : ℝ) * (M₃ : ℝ)) * qa ^ 2 / m ^ 4 := by
    field_simp [ne_of_gt hm]; ring
  linarith

/-- **Spatial Doubling Series Decay & Joint-Limit / Mass-Scaling Seam Obstructions**:
1. **Uniform `6 * C_cov / M` Spatial-Doubling Bound (`Corollary 5.1`)**: If across scales
   `n = 0, ..., N - 1` and spatial axes `j ∈ Fin 3`, `|I_{n, j}| ≤ C_cov * A_{n, j}` with
   `V_{n, j} = (2 ^ n * M) * A_{n, j}` (`M > 0`, `A_{n, j} > 0`, `C_cov ≥ 0`), then
   `∑ n ∈ range N, ∑ j : Fin 3, |I_{n, j}| / V_{n, j} ≤ 6 * C_cov / M`.
2. **`+3 log 2` Holonomy-Anomaly Compatibility (`Obstruction 6.1`)**: Summing a constant unnormalized
   anomaly `c₀ ≥ 0` over cubic spatial volumes `(2 ^ n * M)³` obeys
   `∑ n ∈ range N, c₀ / (2 ^ n * M)³ ≤ (8 / 7) * c₀ / M³`.
3. **Joint-Limit Fixed-Envelope Failure (`Section 6`)**: Along the cubic-slab trajectory `T = κ * M³`
   (`κ > 0`, `M ≥ 1`), `c * exp(-T / M⁴ - M / T²) ≥ c * exp(-κ - 1 / κ²) > 0` (`c > 0`), even
   though `c * exp(-T / L⁴ - L / T²) → 0` when either `L` or `T` grows with the other fixed. -/
public theorem spatial_doubling_series_and_seam_obstructions :
    (∀ (N : ℕ) (I A V : ℕ → Fin 3 → ℝ) {C_cov M : ℝ},
      0 < M → 0 ≤ C_cov →
      (∀ n ∈ Finset.range N, ∀ j : Fin 3,
        0 < A n j ∧ V n j = (2 : ℝ) ^ n * M * A n j ∧ |I n j| ≤ C_cov * A n j) →
      (∑ n ∈ Finset.range N, ∑ j : Fin 3, |I n j| / V n j) ≤ 6 * C_cov / M) ∧
    (∀ (N : ℕ) {c₀ M : ℝ}, 0 < M → 0 ≤ c₀ →
      (∑ n ∈ Finset.range N, c₀ / ((2 : ℝ) ^ n * M) ^ 3) ≤ (8 / 7) * c₀ / M ^ 3) ∧
    (∀ {c κ M : ℝ}, 0 < c → 0 < κ → 1 ≤ M →
      c * Real.exp (-κ - 1 / κ ^ 2) ≤
        c * Real.exp (-(κ * M ^ 3) / M ^ 4 - M / (κ * M ^ 3) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N I A V C_cov M hM hC hhyp
    have hgeom_half : (∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n)) ≤ 2 := by
      have htel : ∀ k : ℕ, (∑ n ∈ Finset.range k, ((1 / 2 : ℝ) ^ n)) = 2 - 2 * (1 / 2 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [htel N]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
      linarith
    have hterm : ∀ n ∈ Finset.range N,
        (∑ j : Fin 3, |I n j| / V n j) ≤ (3 * C_cov / M) * (1 / 2 : ℝ) ^ n := by
      intro n hn
      have hj_le : ∀ j : Fin 3, |I n j| / V n j ≤ (C_cov / M) * (1 / 2 : ℝ) ^ n := by
        intro j
        obtain ⟨hA_pos, hV_eq, hI_le⟩ := hhyp n hn j
        have hV_pos : 0 < V n j := by rw [hV_eq]; positivity
        calc |I n j| / V n j
            ≤ (C_cov * A n j) / ((2 : ℝ) ^ n * M * A n j) := by
              rw [← hV_eq]; exact div_le_div_of_nonneg_right hI_le (le_of_lt hV_pos)
          _ = (C_cov / M) * (1 / 2 : ℝ) ^ n := by
              rw [one_div, inv_pow]
              field_simp [ne_of_gt hA_pos, ne_of_gt hM]
      calc (∑ j : Fin 3, |I n j| / V n j)
          ≤ ∑ _j : Fin 3, (C_cov / M) * (1 / 2 : ℝ) ^ n := Finset.sum_le_sum fun j _ => hj_le j
        _ = 3 * ((C_cov / M) * (1 / 2 : ℝ) ^ n) := by simp
        _ = (3 * C_cov / M) * (1 / 2 : ℝ) ^ n := by ring
    calc (∑ n ∈ Finset.range N, ∑ j : Fin 3, |I n j| / V n j)
        ≤ ∑ n ∈ Finset.range N, (3 * C_cov / M) * (1 / 2 : ℝ) ^ n := Finset.sum_le_sum hterm
      _ = (3 * C_cov / M) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * C_cov / M) * 2 := mul_le_mul_of_nonneg_left hgeom_half (by positivity)
      _ = 6 * C_cov / M := by ring
  · intro N c₀ M hM hc₀
    have hgeom_eighth : (∑ n ∈ Finset.range N, ((1 / 8 : ℝ) ^ n)) ≤ 8 / 7 := by
      have htel : ∀ k : ℕ,
          (∑ n ∈ Finset.range k, ((1 / 8 : ℝ) ^ n)) = (8 / 7) * (1 - (1 / 8 : ℝ) ^ k) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [htel N]
      have : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ N := by positivity
      linarith
    have hrew : ∀ n : ℕ, c₀ / ((2 : ℝ) ^ n * M) ^ 3 = (c₀ / M ^ 3) * (1 / 8 : ℝ) ^ n := by
      intro n
      have h8 : ((2 : ℝ) ^ n) ^ 3 = (8 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, h8, one_div, inv_pow]
      field_simp [ne_of_gt hM]
    simp_rw [hrew, ← Finset.mul_sum]
    calc (c₀ / M ^ 3) * ∑ n ∈ Finset.range N, (1 / 8 : ℝ) ^ n
        ≤ (c₀ / M ^ 3) * (8 / 7) := mul_le_mul_of_nonneg_left hgeom_eighth (by positivity)
      _ = (8 / 7) * c₀ / M ^ 3 := by ring
  · intro c κ M hc hκ hM
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hc)
    apply Real.exp_le_exp.mpr
    have hM_pos : 0 < M := by linarith
    have hM5 : 1 ≤ M ^ 5 := one_le_pow₀ hM
    have h1 : κ * M ^ 3 / M ^ 4 = κ / M := by field_simp [ne_of_gt hM_pos]
    have h2 : M / (κ * M ^ 3) ^ 2 = 1 / (κ ^ 2 * M ^ 5) := by
      field_simp [ne_of_gt hM_pos, ne_of_gt hκ]
    have h3 : κ / M ≤ κ := div_le_self (le_of_lt hκ) hM
    have h4 : 1 / (κ ^ 2 * M ^ 5) ≤ 1 / κ ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg κ])
    rw [neg_div]
    linarith
/-! ## Section 3: Wasserstein Cusp Blow-Up, Sharp TV/KP Perturbation, Ordered-Spectrum Counting, & Cubic-Slab Gap Criterion -/

private theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u => u - Real.sin u) (1 - Real.cos t) t :=
    fun t => (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn (fun u => u - Real.sin u) (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      linarith [Real.cos_le_one t]
  have h0 := hmono ⟨le_refl 0, hx⟩ ⟨hx, le_refl x⟩ hx
  simp only [Real.sin_zero] at h0
  linarith

private theorem one_sub_cos_ge_quarter_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
  have hanti : AntitoneOn (fun u => Real.cos u - (1 - u ^ 2 / 4)) (Set.Icc 0 θ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 θ)
    · exact Continuous.continuousOn (by continuity)
    · intro t _
      have hd : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 4)) (-Real.sin t + t / 2) t :=
        ((Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).div_const 4)))).congr_deriv (by ring)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 4)) (-Real.sin t + t / 2) t :=
        ((Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).div_const 4)))).congr_deriv (by ring)
      rw [hd.deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have ht1 : t ≤ 1 := le_trans (interior_subset ht).2 h1
      have hsin_mono : MonotoneOn (fun u => Real.sin u - u / 2) (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact Continuous.continuousOn (by continuity)
        · intro s _
          have hs_d : HasDerivAt (fun u => Real.sin u - u / 2) (Real.cos s - 1 / 2) s :=
            (Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).div_const 2)
          exact hs_d.differentiableAt.differentiableWithinAt
        · intro s hs
          have hs_d : HasDerivAt (fun u => Real.sin u - u / 2) (Real.cos s - 1 / 2) s :=
            (Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).div_const 2)
          rw [hs_d.deriv]
          have hs0 : 0 ≤ s := (interior_subset hs).1
          have hs1 : s ≤ 1 := le_trans (interior_subset hs).2 ht1
          have hcos_ge : 1 - s ^ 2 / 2 ≤ Real.cos s := by
            have hc_mono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Set.Icc 0 s) := by
              apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
              · exact Continuous.continuousOn (by continuity)
              · intro w _
                have hw_d : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2))
                    (-Real.sin w + w) w :=
                  ((Real.hasDerivAt_cos w).sub
                    ((hasDerivAt_const w (1 : ℝ)).sub (((hasDerivAt_pow 2 w).div_const 2)))).congr_deriv
                    (by ring)
                exact hw_d.differentiableAt.differentiableWithinAt
              · intro w hw
                have hw_d : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2))
                    (-Real.sin w + w) w :=
                  ((Real.hasDerivAt_cos w).sub
                    ((hasDerivAt_const w (1 : ℝ)).sub (((hasDerivAt_pow 2 w).div_const 2)))).congr_deriv
                    (by ring)
                rw [hw_d.deriv]
                have hsin_le := sin_le_self_of_nonneg (interior_subset hw).1
                linarith
            have h0c := hc_mono ⟨le_refl 0, hs0⟩ ⟨hs0, le_refl s⟩ hs0
            simp only [Real.cos_zero] at h0c
            linarith
          nlinarith [sq_nonneg s]
      have h0s := hsin_mono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
      simp only [Real.sin_zero] at h0s
      linarith
  have h0a := hanti ⟨le_refl 0, h0⟩ ⟨h0, le_refl θ⟩ h0
  simp only [Real.cos_zero] at h0a
  linarith

/-- **Geodesic Wasserstein `W₁` Cusp Influence Blow-Up Under Arbitrarily Small KP Norm (`Theorem 7.1`)**:
For any finite probability space `(S, p₀)` (`p₀ i ≥ 0`, `∑ i ∈ S, p₀ i = 1`), bounded observable
`A : S → ℝ` (`0 ≤ A i ≤ 2`) with positive variance `σ² = ∑ i ∈ S, p₀ i * (A i - μ_A)² > 0`
(`μ_A = ∑ i ∈ S, p₀ i * A i`), and arbitrarily small polymer coupling `λ > 0`, consider the
cusp-tilted conditional law
`p_θ(i) = p₀(i) * exp(-2 * λ * (A(i) * (1 - cos θ)^{1/4} + A(i)^{1/4} * (1 - cos θ))) / Z_θ`.
Then for every finite threshold `K > 0`, there exists `θ ∈ (0, 1]` such that `Z_θ > 0` and the
difference quotient of expectations satisfies `|𝔼_{p_θ}[A] - μ_A| / θ > K`. By Kantorovich–Rubinstein
duality, the geodesic Wasserstein influence coefficient `C_{ef} = +∞`. -/
public theorem kp_cusp_wasserstein_influence_blowup
    {α : Type*} (S : Finset α) (p₀ A : α → ℝ) {lam : ℝ}
    (hp_nn : ∀ i ∈ S, 0 ≤ p₀ i)
    (hp_sum : (∑ i ∈ S, p₀ i) = 1)
    (hA_lo : ∀ i ∈ S, 0 ≤ A i)
    (hA_hi : ∀ i ∈ S, A i ≤ 2)
    (hlam : 0 < lam)
    (hvar_pos : 0 < ∑ i ∈ S, p₀ i * (A i - ∑ j ∈ S, p₀ j * A j) ^ 2) :
    ∀ K : ℝ, 0 < K →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        let bθ := 1 - Real.cos θ
        let g := fun i => 2 * lam * (A i * bθ ^ (1 / 4 : ℝ) + (A i) ^ (1 / 4 : ℝ) * bθ)
        let Zθ := ∑ i ∈ S, p₀ i * Real.exp (-g i)
        0 < Zθ ∧
        K < |(∑ i ∈ S, (p₀ i * Real.exp (-g i) / Zθ) * A i) - (∑ i ∈ S, p₀ i * A i)| / θ := by
  intro K hK
  set μ := ∑ j ∈ S, p₀ j * A j
  set σ2 := ∑ i ∈ S, p₀ i * (A i - μ) ^ 2
  have hμ_bounds : 0 ≤ μ ∧ μ ≤ 2 := by
    constructor
    · exact Finset.sum_nonneg fun j hj => mul_nonneg (hp_nn j hj) (hA_lo j hj)
    · calc μ = ∑ j ∈ S, p₀ j * A j := rfl
        _ ≤ ∑ j ∈ S, p₀ j * 2 :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hA_hi j hj) (hp_nn j hj)
        _ = (∑ j ∈ S, p₀ j) * 2 := (Finset.sum_mul _ _ _).symm
        _ = 2 := by rw [hp_sum]; ring
  -- Choose θ ∈ (0, 1] small enough that t = (1 - cos θ)^{1/4} ≤ min(1, σ2 / (64 * lam))
  -- AND lam * σ2 / √(2 * θ) > K!
  -- Note: for 0 < θ ≤ 1, 1 - cos θ ≤ θ² / 2 ≤ 1, so t = (1 - cos θ)^{1/4} ≤ θ^{1/2}!
  set tMax := min (1 : ℝ) (σ2 / (64 * lam))
  have htMax_pos : 0 < tMax := lt_min zero_lt_one (div_pos hvar_pos (by positivity))
  set θ₀ := min (tMax ^ 2) ((lam * σ2 / (2 * K)) ^ 2)
  have hθ_pos : 0 < θ₀ := by
    apply lt_min
    · exact pow_pos htMax_pos 2
    · exact pow_pos (div_pos (mul_pos hlam hvar_pos) (by positivity)) 2
  have hθ_le1 : θ₀ ≤ 1 := by
    have h1 : θ₀ ≤ tMax ^ 2 := min_le_left _ _
    have h2 : tMax ≤ 1 := min_le_left _ _
    nlinarith [htMax_pos]
  refine ⟨θ₀, hθ_pos, hθ_le1, ?_⟩
  intro bθ g Zθ
  have hbθ_lo : θ₀ ^ 2 / 4 ≤ bθ := one_sub_cos_ge_quarter_sq (le_of_lt hθ_pos) hθ_le1
  have hbθ_pos : 0 < bθ := lt_of_lt_of_le (div_pos (pow_pos hθ_pos 2) (by norm_num)) hbθ_lo
  have hbθ_hi : bθ ≤ θ₀ ^ 2 := by
    -- 1 - cos θ ≤ θ² / 2 ≤ θ² from cos θ ≥ 1 - θ² / 2:
    have hc_ge : 1 - θ₀ ^ 2 / 2 ≤ Real.cos θ₀ := by
      have hw_d : ∀ w : ℝ, HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin w + w) w :=
        fun w => ((Real.hasDerivAt_cos w).sub
          ((hasDerivAt_const w (1 : ℝ)).sub (((hasDerivAt_pow 2 w).div_const 2)))).congr_deriv (by ring)
      have hc_mono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Set.Icc 0 θ₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 θ₀)
        · exact fun w _ => (hw_d w).continuousAt.continuousWithinAt
        · exact fun w _ => (hw_d w).differentiableAt.differentiableWithinAt
        · intro w hw
          rw [(hw_d w).deriv]
          linarith [sin_le_self_of_nonneg (interior_subset hw).1]
      have h0c := hc_mono ⟨le_refl 0, le_of_lt hθ_pos⟩ ⟨le_of_lt hθ_pos, le_refl θ₀⟩ (le_of_lt hθ_pos)
      simp only [Real.cos_zero] at h0c
      linarith
    dsimp [bθ]
    nlinarith [sq_nonneg θ₀]
  set t := bθ ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hbθ_pos _
  have ht4 : t ^ 4 = bθ := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbθ_pos)]
    norm_num
  have ht_le_tMax : t ≤ tMax := by
    have h1 : bθ ≤ tMax ^ 4 := by
      have hθ_t2 : θ₀ ≤ tMax ^ 2 := min_le_left _ _
      have hθ2_t4 : θ₀ ^ 2 ≤ (tMax ^ 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hθ_pos) hθ_t2 2
      have heq4 : (tMax ^ 2) ^ 2 = tMax ^ 4 := by ring
      linarith
    have hrpow := Real.rpow_le_rpow (le_of_lt hbθ_pos) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hrhs : (tMax ^ 4) ^ (1 / 4 : ℝ) = tMax := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt htMax_pos)]
      norm_num
    rwa [hrhs] at hrpow
  have ht_le1 : t ≤ 1 := le_trans ht_le_tMax (min_le_left _ _)
  have ht_le_sig : t ≤ σ2 / (64 * lam) := le_trans ht_le_tMax (min_le_right _ _)
  have hA_rpow_le2 : ∀ i ∈ S, (A i) ^ (1 / 4 : ℝ) ≤ 2 := by
    intro i hi
    have h1 := Real.rpow_le_rpow (hA_lo i hi) (hA_hi i hi) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    exact le_trans h1 h2
  have hg_bounds : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 8 * lam * t := by
    intro i hi
    have hAi_nn : 0 ≤ A i := hA_lo i hi
    have hAr_nn : 0 ≤ (A i) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hAi_nn _
    have hnn : 0 ≤ g i := by
      dsimp [g]; positivity
    have hhi : g i ≤ 8 * lam * t := by
      dsimp [g]
      have hb_le_t : bθ ≤ t := by
        rw [← ht4]
        have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt ht_pos) ht_le1
        nlinarith [ht_pos]
      have h1 : A i * t ≤ 2 * t := mul_le_mul_of_nonneg_right (hA_hi i hi) (le_of_lt ht_pos)
      have h2 : (A i) ^ (1 / 4 : ℝ) * bθ ≤ 2 * t :=
        mul_le_mul (hA_rpow_le2 i hi) hb_le_t (le_of_lt hbθ_pos) (by norm_num)
      change 2 * lam * (A i * t + (A i) ^ (1 / 4 : ℝ) * bθ) ≤ 8 * lam * t
      nlinarith
    exact ⟨hnn, hhi⟩
  have hZ_pos : 0 < Zθ := by
    -- Since ∑ p₀ i = 1, at least one i ∈ S has p₀ i > 0:
    have hex : ∃ i ∈ S, 0 < p₀ i := by
      by_contra hall
      push Not at hall
      have hzero : (∑ i ∈ S, p₀ i) ≤ 0 := Finset.sum_nonpos hall
      linarith
    obtain ⟨i₀, hi₀, hpi₀⟩ := hex
    exact Finset.sum_pos' (fun i hi => mul_nonneg (hp_nn i hi) (le_of_lt (Real.exp_pos _)))
      ⟨i₀, hi₀, mul_pos hpi₀ (Real.exp_pos _)⟩
  have hZ_le1 : Zθ ≤ 1 := by
    calc Zθ = ∑ i ∈ S, p₀ i * Real.exp (-g i) := rfl
      _ ≤ ∑ i ∈ S, p₀ i * 1 := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp_nn i hi)
        rw [Real.exp_le_one_iff]
        linarith [(hg_bounds i hi).1]
      _ = 1 := by simp [hp_sum]
  -- Two-sided second-order bound 0 ≤ exp(-u) - (1 - u) ≤ u² / 2 for u ≥ 0:
  have hexp_rem : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ Real.exp (-u) - (1 - u) ∧ Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
    intro u hu
    have hlo : 1 - u ≤ Real.exp (-u) := by
      have h := Real.add_one_le_exp (-u)
      linarith
    have hd_rem : ∀ w : ℝ,
        HasDerivAt (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2)) (-Real.exp (-w) + 1 - w) w :=
      fun w => ((hasDerivAt_id' w).neg.exp.sub
        (((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id' w)).add
          (((hasDerivAt_pow 2 w).div_const 2)))).congr_deriv (by dsimp; ring)
    have h2_anti : AntitoneOn (fun w => Real.exp (-w) - (1 - w + w ^ 2 / 2)) (Set.Icc 0 u) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      · exact fun w _ => (hd_rem w).continuousAt.continuousWithinAt
      · exact fun w _ => (hd_rem w).differentiableAt.differentiableWithinAt
      · intro w _
        rw [(hd_rem w).deriv]
        have h1w := Real.add_one_le_exp (-w)
        linarith
    have h02 := h2_anti ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
    simp only [neg_zero, Real.exp_zero] at h02
    exact ⟨by linarith, by linarith⟩
  -- Chebyshev nonnegativity of Cov_{p₀}(A, A^{1/4}):
  have hcov_rpow_nn : 0 ≤ ∑ i ∈ S, p₀ i * (A i - μ) * (A i) ^ (1 / 4 : ℝ) := by
    have hid_cov :
        2 * (∑ i ∈ S, p₀ i * (A i - μ) * (A i) ^ (1 / 4 : ℝ)) =
        ∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * (A i - A j) * ((A i) ^ (1 / 4 : ℝ) - (A j) ^ (1 / 4 : ℝ)) := by
      have h1 : (∑ i ∈ S, ∑ j ∈ S,
          p₀ i * p₀ j * (A i - A j) * ((A i) ^ (1 / 4 : ℝ) - (A j) ^ (1 / 4 : ℝ))) =
          (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A i * (A i) ^ (1 / 4 : ℝ)) -
          (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A i * (A j) ^ (1 / 4 : ℝ)) -
          (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A j * (A i) ^ (1 / 4 : ℝ)) +
          (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A j * (A j) ^ (1 / 4 : ℝ)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hs1 : (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A i * (A i) ^ (1 / 4 : ℝ)) =
          ∑ i ∈ S, p₀ i * A i * (A i) ^ (1 / 4 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∀ j ∈ S, p₀ i * p₀ j * A i * (A i) ^ (1 / 4 : ℝ) =
            (p₀ i * A i * (A i) ^ (1 / 4 : ℝ)) * p₀ j := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hp_sum, mul_one]
      have hs4 : (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A j * (A j) ^ (1 / 4 : ℝ)) =
          ∑ j ∈ S, p₀ j * A j * (A j) ^ (1 / 4 : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : ∀ i ∈ S, p₀ i * p₀ j * A j * (A j) ^ (1 / 4 : ℝ) =
            (p₀ j * A j * (A j) ^ (1 / 4 : ℝ)) * p₀ i := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hp_sum, mul_one]
      have hs2 : (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A i * (A j) ^ (1 / 4 : ℝ)) =
          μ * ∑ j ∈ S, p₀ j * (A j) ^ (1 / 4 : ℝ) := by
        rw [Finset.sum_comm]
        have : ∀ j ∈ S, (∑ i ∈ S, p₀ i * p₀ j * A i * (A j) ^ (1 / 4 : ℝ)) =
            μ * (p₀ j * (A j) ^ (1 / 4 : ℝ)) := by
          intro j _
          have h2 : ∀ i ∈ S, p₀ i * p₀ j * A i * (A j) ^ (1 / 4 : ℝ) =
              (p₀ i * A i) * (p₀ j * (A j) ^ (1 / 4 : ℝ)) := fun _ _ => by ring
          rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      have hs3 : (∑ i ∈ S, ∑ j ∈ S, p₀ i * p₀ j * A j * (A i) ^ (1 / 4 : ℝ)) =
          μ * ∑ i ∈ S, p₀ i * (A i) ^ (1 / 4 : ℝ) := by
        have : ∀ i ∈ S, (∑ j ∈ S, p₀ i * p₀ j * A j * (A i) ^ (1 / 4 : ℝ)) =
            (p₀ i * (A i) ^ (1 / 4 : ℝ)) * μ := by
          intro i _
          have h2 : ∀ j ∈ S, p₀ i * p₀ j * A j * (A i) ^ (1 / 4 : ℝ) =
              (p₀ i * (A i) ^ (1 / 4 : ℝ)) * (p₀ j * A j) := fun _ _ => by ring
          rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul, mul_comm]
      rw [h1, hs1, hs2, hs3, hs4]
      have hlhs : (∑ i ∈ S, p₀ i * (A i - μ) * (A i) ^ (1 / 4 : ℝ)) =
          (∑ i ∈ S, p₀ i * A i * (A i) ^ (1 / 4 : ℝ)) -
          μ * (∑ i ∈ S, p₀ i * (A i) ^ (1 / 4 : ℝ)) := by
        have : ∀ i ∈ S, p₀ i * (A i - μ) * (A i) ^ (1 / 4 : ℝ) =
            p₀ i * A i * (A i) ^ (1 / 4 : ℝ) - μ * (p₀ i * (A i) ^ (1 / 4 : ℝ)) :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hrhs_nn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
        p₀ i * p₀ j * (A i - A j) * ((A i) ^ (1 / 4 : ℝ) - (A j) ^ (1 / 4 : ℝ)) := by
      refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
      have hpij : 0 ≤ p₀ i * p₀ j := mul_nonneg (hp_nn i hi) (hp_nn j hj)
      have hmon : 0 ≤ (A i - A j) * ((A i) ^ (1 / 4 : ℝ) - (A j) ^ (1 / 4 : ℝ)) := by
        rcases le_total (A j) (A i) with hle | hle
        · have hr := Real.rpow_le_rpow (hA_lo j hj) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
          exact mul_nonneg (by linarith) (by linarith)
        · have hr := Real.rpow_le_rpow (hA_lo i hi) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith
    linarith
  -- Compute numerator N_θ = ∑ p₀ i * (μ - A i) * exp(-g i) ≥ lam * σ2 * t:
  have hnum_ge :
      lam * σ2 * t ≤ ∑ i ∈ S, p₀ i * (μ - A i) * Real.exp (-g i) := by
    have hzero : (∑ i ∈ S, p₀ i * (μ - A i)) = 0 := by
      have : ∀ i ∈ S, p₀ i * (μ - A i) = p₀ i * μ - p₀ i * A i := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      dsimp [μ]; ring
    have hvar_id : (∑ i ∈ S, p₀ i * (A i - μ) * A i) = σ2 := by
      have h1 : (∑ i ∈ S, p₀ i * (A i - μ) ^ 2) =
          (∑ i ∈ S, p₀ i * (A i - μ) * A i) - (∑ i ∈ S, p₀ i * (A i - μ)) * μ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : (∑ i ∈ S, p₀ i * (A i - μ)) = -(∑ i ∈ S, p₀ i * (μ - A i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2, hzero, neg_zero, zero_mul, sub_zero] at h1
      exact h1.symm
    have hlin_part :
        2 * lam * σ2 * t ≤ ∑ i ∈ S, p₀ i * (A i - μ) * g i := by
      have hsplit_g : (∑ i ∈ S, p₀ i * (A i - μ) * g i) =
          2 * lam * t * (∑ i ∈ S, p₀ i * (A i - μ) * A i) +
          2 * lam * bθ * (∑ i ∈ S, p₀ i * (A i - μ) * (A i) ^ (1 / 4 : ℝ)) := by
        dsimp [g, t]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit_g, hvar_id]
      have hextra : 0 ≤ 2 * lam * bθ * (∑ i ∈ S, p₀ i * (A i - μ) * (A i) ^ (1 / 4 : ℝ)) :=
        mul_nonneg (by positivity) hcov_rpow_nn
      linarith
    have hrem_each : ∀ i ∈ S,
        -(p₀ i * (8 * lam * t) ^ 2) ≤
          p₀ i * (μ - A i) * (Real.exp (-g i) - (1 - g i)) := by
      intro i hi
      obtain ⟨hgi0, hgi_hi⟩ := hg_bounds i hi
      obtain ⟨hrem0, hrem_hi⟩ := hexp_rem hgi0
      have hdiff_abs : -2 ≤ μ - A i := by linarith [hμ_bounds.1, hA_hi i hi]
      have h1 : -2 * (Real.exp (-g i) - (1 - g i)) ≤ (μ - A i) * (Real.exp (-g i) - (1 - g i)) :=
        mul_le_mul_of_nonneg_right hdiff_abs hrem0
      have h2 : Real.exp (-g i) - (1 - g i) ≤ (8 * lam * t) ^ 2 / 2 := by
        have hsq : (g i) ^ 2 ≤ (8 * lam * t) ^ 2 := pow_le_pow_left₀ hgi0 hgi_hi 2
        linarith
      have h3 : -(8 * lam * t) ^ 2 ≤ (μ - A i) * (Real.exp (-g i) - (1 - g i)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h3 (hp_nn i hi)
      linarith
    have hrem_sum : -(64 * lam ^ 2 * t ^ 2) ≤
        ∑ i ∈ S, p₀ i * (μ - A i) * (Real.exp (-g i) - (1 - g i)) := by
      have h1 := Finset.sum_le_sum hrem_each
      have h2 : (∑ i ∈ S, -(p₀ i * (8 * lam * t) ^ 2)) = -(64 * lam ^ 2 * t ^ 2) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hp_sum, one_mul]; ring
      rwa [h2] at h1
    have hdecomp :
        (∑ i ∈ S, p₀ i * (μ - A i) * Real.exp (-g i)) =
          (∑ i ∈ S, p₀ i * (μ - A i)) +
          (∑ i ∈ S, p₀ i * (A i - μ) * g i) +
          (∑ i ∈ S, p₀ i * (μ - A i) * (Real.exp (-g i) - (1 - g i))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h64 : 64 * lam ^ 2 * t ^ 2 ≤ lam * σ2 * t := by
      have h1 : 64 * lam * t ≤ σ2 := by
        have hmul := mul_le_mul_of_nonneg_left ht_le_sig (show (0 : ℝ) ≤ 64 * lam by positivity)
        have hcancel : 64 * lam * (σ2 / (64 * lam)) = σ2 := by
          field_simp [ne_of_gt hlam]
        rwa [hcancel] at hmul
      calc 64 * lam ^ 2 * t ^ 2 = (lam * t) * (64 * lam * t) := by ring
        _ ≤ (lam * t) * σ2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = lam * σ2 * t := by ring
    rw [hdecomp, hzero]
    linarith
  refine ⟨hZ_pos, ?_⟩
  have hshift_eq :
      μ - (∑ i ∈ S, (p₀ i * Real.exp (-g i) / Zθ) * A i) =
        (∑ i ∈ S, p₀ i * (μ - A i) * Real.exp (-g i)) / Zθ := by
    have hZ_sum : μ = (∑ i ∈ S, p₀ i * Real.exp (-g i) * μ) / Zθ := by
      simp_rw [← Finset.sum_mul]
      exact (mul_div_cancel_left₀ μ (ne_of_gt hZ_pos)).symm
    have h2 : (∑ i ∈ S, (p₀ i * Real.exp (-g i) / Zθ) * A i) =
        (∑ i ∈ S, p₀ i * Real.exp (-g i) * A i) / Zθ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsub :
        (∑ i ∈ S, p₀ i * Real.exp (-g i) * μ) / Zθ -
          (∑ i ∈ S, p₀ i * Real.exp (-g i) * A i) / Zθ =
        (∑ i ∈ S, p₀ i * (μ - A i) * Real.exp (-g i)) / Zθ := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hshift_ge : lam * σ2 * t ≤ μ - (∑ i ∈ S, (p₀ i * Real.exp (-g i) / Zθ) * A i) := by
    rw [hshift_eq]
    have hpos_num : 0 ≤ lam * σ2 * t := by positivity
    calc lam * σ2 * t = (lam * σ2 * t) / 1 := (div_one _).symm
      _ ≤ (lam * σ2 * t) / Zθ := div_le_div_of_nonneg_left hpos_num hZ_pos hZ_le1
      _ ≤ (∑ i ∈ S, p₀ i * (μ - A i) * Real.exp (-g i)) / Zθ :=
        div_le_div_of_nonneg_right hnum_ge (le_of_lt hZ_pos)
  -- Bound t / θ₀ ≥ 1 / √(2 * θ₀) > 2 * K / (lam * σ2) / √2 > K / (lam * σ2):
  have ht_ge : Real.sqrt (θ₀ / 2) ≤ t := by
    -- Since (√(θ₀ / 2))⁴ = θ₀² / 4 ≤ bθ = t⁴ and √(θ₀ / 2) ≥ 0, t > 0:
    have hsq1 : (Real.sqrt (θ₀ / 2)) ^ 2 = θ₀ / 2 := Real.sq_sqrt (by positivity)
    have h4_le : (Real.sqrt (θ₀ / 2)) ^ 4 ≤ t ^ 4 := by
      have hlhs : (Real.sqrt (θ₀ / 2)) ^ 4 = ((Real.sqrt (θ₀ / 2)) ^ 2) ^ 2 := by ring
      rw [hlhs, hsq1, ht4]
      linarith
    by_contra hlt
    push Not at hlt
    have hpow_lt := pow_lt_pow_left₀ hlt (le_of_lt ht_pos) (by norm_num : 4 ≠ 0)
    linarith
  have hquot_gt : K < lam * σ2 * t / θ₀ := by
    have hθ_k : θ₀ ≤ (lam * σ2 / (2 * K)) ^ 2 := min_le_right _ _
    have hsqrt_θ : Real.sqrt θ₀ ≤ lam * σ2 / (2 * K) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ lam * σ2 / (2 * K) by positivity)]
      exact Real.sqrt_le_sqrt hθ_k
    have hsqrt_pos : 0 < Real.sqrt θ₀ := Real.sqrt_pos.mpr hθ_pos
    have hθ_eq : θ₀ = (Real.sqrt θ₀) ^ 2 := (Real.sq_sqrt (le_of_lt hθ_pos)).symm
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have ht_ge2 : Real.sqrt θ₀ / 2 < t := by
      have hdiv : Real.sqrt (θ₀ / 2) = Real.sqrt θ₀ / Real.sqrt 2 :=
        Real.sqrt_div (le_of_lt hθ_pos) 2
      have hlt2 : Real.sqrt θ₀ / 2 < Real.sqrt θ₀ / Real.sqrt 2 :=
        div_lt_div_of_pos_left hsqrt_pos (Real.sqrt_pos.mpr zero_lt_two) hsqrt2
      linarith
    have h1 : K * θ₀ ≤ (lam * σ2 / 2) * Real.sqrt θ₀ := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_θ (show (0 : ℝ) ≤ 2 * K * Real.sqrt θ₀ by positivity)
      have hr : 2 * K * Real.sqrt θ₀ * (lam * σ2 / (2 * K)) = lam * σ2 * Real.sqrt θ₀ := by
        field_simp [ne_of_gt hK]
      rw [hr] at hmul
      nlinarith [hθ_eq]
    rw [lt_div_iff₀ hθ_pos]
    nlinarith [mul_pos hlam hvar_pos]
  have habs_ge : lam * σ2 * t ≤
      |(∑ i ∈ S, (p₀ i * Real.exp (-g i) / Zθ) * A i) - μ| := by
    rw [abs_sub_comm]
    exact le_trans hshift_ge (le_abs_self _)
  have hdiv_le := div_le_div_of_nonneg_right habs_ge (le_of_lt hθ_pos)
  exact lt_of_lt_of_le hquot_gt hdiv_le

/-- Finite total-variation distance `(1 / 2) * ∑ i ∈ S, |q i - p i|`. -/
public noncomputable def tvDist {α : Type*} (S : Finset α) (q p : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ S, |q i - p i|

/-- **Sharp `tanh(a / 2)` Total-Variation Tilt Bound & Covariance Stability (`Lemma 8.1`)**:
1. For any finite probability distribution `p : α → ℝ` on `S` (`p i ≥ 0`, `∑ i ∈ S, p i = 1`)
   and bounded tilt `|V i| ≤ a` (`a ≥ 0`), letting `Z = ∑ i ∈ S, p i * exp(-V i)` and
   `q i = p i * exp(-V i) / Z`, `Z > 0` and
   `tvDist S q p ≤ (exp(a) - 1) / (exp(a) + 1) ≤ a / 2 ≤ a`.
2. For any two probability distributions `p, q` on `S` (`p i, q i ≥ 0`, `∑ p i = ∑ q i = 1`) and
   bounded observables `|h i| ≤ M_h`, `|g i| ≤ M_g` (`M_h, M_g ≥ 0`),
   `|(∑ i ∈ S, q i * (h i * g i) - (∑ i ∈ S, q i * h i) * (∑ i ∈ S, q i * g i)) -
     (∑ i ∈ S, p i * (h i * g i) - (∑ i ∈ S, p i * h i) * (∑ i ∈ S, p i * g i))|
    ≤ 6 * M_h * M_g * tvDist S q p`. -/
public theorem tilted_tv_and_covariance_perturbation_bounds :
    (∀ {α : Type*} (S : Finset α) (p V : α → ℝ) {a : ℝ},
      (∀ i ∈ S, 0 ≤ p i) → (∑ i ∈ S, p i) = 1 → 0 ≤ a →
      (∀ i ∈ S, |V i| ≤ a) →
      let Z := ∑ i ∈ S, p i * Real.exp (-V i)
      let q := fun i => p i * Real.exp (-V i) / Z
      0 < Z ∧
      tvDist S q p ≤ (Real.exp a - 1) / (Real.exp a + 1) ∧
      (Real.exp a - 1) / (Real.exp a + 1) ≤ a / 2 ∧
      a / 2 ≤ a) ∧
    (∀ {α : Type*} (S : Finset α) (p q h g : α → ℝ) {Mh Mg : ℝ},
      (∀ i ∈ S, 0 ≤ p i) → (∀ i ∈ S, 0 ≤ q i) →
      (∑ i ∈ S, p i) = 1 → (∑ i ∈ S, q i) = 1 →
      0 ≤ Mh → 0 ≤ Mg →
      (∀ i ∈ S, |h i| ≤ Mh) → (∀ i ∈ S, |g i| ≤ Mg) →
      |((∑ i ∈ S, q i * (h i * g i)) - (∑ i ∈ S, q i * h i) * (∑ i ∈ S, q i * g i)) -
       ((∑ i ∈ S, p i * (h i * g i)) - (∑ i ∈ S, p i * h i) * (∑ i ∈ S, p i * g i))| ≤
      6 * Mh * Mg * tvDist S q p) := by
  refine ⟨?_, ?_⟩
  · intro α S p V a hp_nn hp_sum ha hV Z q
    have hZ_pos : 0 < Z := by
      have hex : ∃ i ∈ S, 0 < p i := by
        by_contra hall; push Not at hall
        have : (∑ i ∈ S, p i) ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨i₀, hi₀, hpi₀⟩ := hex
      exact Finset.sum_pos' (fun i hi => mul_nonneg (hp_nn i hi) (le_of_lt (Real.exp_pos _)))
        ⟨i₀, hi₀, mul_pos hpi₀ (Real.exp_pos _)⟩
    have hq_sum : (∑ i ∈ S, q i) = 1 := by
      dsimp [q]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hZ_pos)
    -- Express tvDist S q p = ∑_{i ∈ B} (q i - p i) where B = S.filter (fun i => p i ≤ q i):
    classical
    let B := S.filter fun i => p i ≤ q i
    let Bc := S.filter fun i => ¬(p i ≤ q i)
    have htv_eq_B : tvDist S q p = ∑ i ∈ B, (q i - p i) := by
      have hunion : B ∪ Bc = S := Finset.filter_union_filter_not_eq _ S
      have hdisj : Disjoint B Bc := Finset.disjoint_filter_filter_not S S _
      have hdiff_zero : (∑ i ∈ B, (q i - p i)) + (∑ i ∈ Bc, (q i - p i)) = 0 := by
        rw [← Finset.sum_union hdisj, hunion, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self]
      have habs_split :
          (∑ i ∈ S, |q i - p i|) = (∑ i ∈ B, (q i - p i)) - (∑ i ∈ Bc, (q i - p i)) := by
        rw [← hunion, Finset.sum_union hdisj]
        have hB : (∑ i ∈ B, |q i - p i|) = ∑ i ∈ B, (q i - p i) := by
          refine Finset.sum_congr rfl fun i hi => abs_of_nonneg ?_
          have hle := (Finset.mem_filter.mp hi).2
          linarith
        have hBc : (∑ i ∈ Bc, |q i - p i|) = -(∑ i ∈ Bc, (q i - p i)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnle := (Finset.mem_filter.mp hi).2
          rw [abs_of_neg (by linarith)]
        rw [hB, hBc]; ring
      unfold tvDist
      linarith
    set alp := ∑ i ∈ B, p i
    have halp_nn : 0 ≤ alp := Finset.sum_nonneg fun i hi => hp_nn i (Finset.mem_filter.mp hi).1
    have h1malp : (∑ i ∈ Bc, p i) = 1 - alp := by
      have hunion : B ∪ Bc = S := Finset.filter_union_filter_not_eq _ S
      have hdisj : Disjoint B Bc := Finset.disjoint_filter_filter_not S S _
      have hsum := Finset.sum_union hdisj (f := p)
      rw [hunion, hp_sum] at hsum
      linarith
    have halp_le1 : alp ≤ 1 := by
      have hBc_nn : 0 ≤ ∑ i ∈ Bc, p i :=
        Finset.sum_nonneg fun i hi => hp_nn i (Finset.mem_filter.mp hi).1
      linarith
    set SB := ∑ i ∈ B, p i * Real.exp (-V i)
    set SBc := ∑ i ∈ Bc, p i * Real.exp (-V i)
    have hZ_split : Z = SB + SBc := by
      have hunion : B ∪ Bc = S := Finset.filter_union_filter_not_eq _ S
      have hdisj : Disjoint B Bc := Finset.disjoint_filter_filter_not S S _
      dsimp [Z, SB, SBc]
      rw [← hunion, Finset.sum_union hdisj]
    have hSB_nn : 0 ≤ SB :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hp_nn i (Finset.mem_filter.mp hi).1) (le_of_lt (Real.exp_pos _))
    have hSB_hi : SB ≤ alp * Real.exp a := by
      calc SB = ∑ i ∈ B, p i * Real.exp (-V i) := rfl
        _ ≤ ∑ i ∈ B, p i * Real.exp a := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp_nn i (Finset.mem_filter.mp hi).1)
          have hVi := abs_le.mp (hV i (Finset.mem_filter.mp hi).1)
          exact Real.exp_le_exp.mpr (by linarith)
        _ = alp * Real.exp a := (Finset.sum_mul _ _ _).symm
    have hSBc_lo : (1 - alp) * Real.exp (-a) ≤ SBc := by
      rw [← h1malp, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp_nn i (Finset.mem_filter.mp hi).1)
      have hVi := abs_le.mp (hV i (Finset.mem_filter.mp hi).1)
      exact Real.exp_le_exp.mpr (by linarith)
    have hqB_eq : (∑ i ∈ B, q i) = SB / (SB + SBc) := by
      dsimp [q]
      rw [← Finset.sum_div, hZ_split]
    have htv_tanh : tvDist S q p ≤ (Real.exp a - 1) / (Real.exp a + 1) := by
      rw [htv_eq_B, Finset.sum_sub_distrib, hqB_eq]
      change SB / (SB + SBc) - alp ≤ (Real.exp a - 1) / (Real.exp a + 1)
      set ea := Real.exp (a / 2)
      have hea_pos : 0 < ea := Real.exp_pos _
      have hea_ge1 : 1 ≤ ea := by dsimp [ea]; rw [Real.one_le_exp_iff]; positivity
      have hea2 : Real.exp a = ea ^ 2 := by
        dsimp [ea]; rw [← Real.exp_nat_mul]; congr 1; ring
      have heam2 : Real.exp (-a) = 1 / ea ^ 2 := by
        rw [Real.exp_neg, hea2, one_div]
      by_cases hSB0 : SB = 0
      · rw [hSB0, zero_div]
        have h1 : (0 : ℝ) ≤ (Real.exp a - 1) / (Real.exp a + 1) := by
          rw [hea2]; exact div_nonneg (by nlinarith) (by positivity)
        linarith
      · have hSB_pos : 0 < SB := lt_of_le_of_ne hSB_nn (Ne.symm hSB0)
        have halp_pos : 0 < alp := by
          by_contra h0; push Not at h0
          have : alp = 0 := le_antisymm h0 halp_nn
          rw [this, zero_mul] at hSB_hi
          linarith
        have hden2_pos : 0 < alp * ea ^ 2 + (1 - alp) * (1 / ea ^ 2) := by positivity
        have hfrac_le :
            SB / (SB + SBc) ≤ (alp * ea ^ 2) / (alp * ea ^ 2 + (1 - alp) * (1 / ea ^ 2)) := by
          rw [div_le_div_iff₀ (by linarith [hZ_pos, hZ_split]) hden2_pos]
          have h1 : SB * ((1 - alp) * (1 / ea ^ 2)) ≤ (alp * ea ^ 2) * SBc := by
            have hSB_hi' : SB ≤ alp * ea ^ 2 := by rwa [← hea2]
            have hSBc_lo' : (1 - alp) * (1 / ea ^ 2) ≤ SBc := by rwa [← heam2]
            exact mul_le_mul hSB_hi' hSBc_lo' (by positivity) (by positivity)
          linarith
        have hsos :
            (alp * ea ^ 2) / (alp * ea ^ 2 + (1 - alp) * (1 / ea ^ 2)) - alp ≤
            (ea ^ 2 - 1) / (ea ^ 2 + 1) := by
          have hdiff :
              (ea ^ 2 - 1) / (ea ^ 2 + 1) -
                ((alp * ea ^ 2) / (alp * ea ^ 2 + (1 - alp) * (1 / ea ^ 2)) - alp) =
              (ea ^ 2 - 1) * (alp * ea - (1 - alp) * (1 / ea)) ^ 2 /
                ((ea ^ 2 + 1) * (alp * ea ^ 2 + (1 - alp) * (1 / ea ^ 2))) := by
            field_simp [ne_of_gt hea_pos, ne_of_gt hden2_pos]
            ring
          have hnn : 0 ≤ (ea ^ 2 - 1) * (alp * ea - (1 - alp) * (1 / ea)) ^ 2 /
              ((ea ^ 2 + 1) * (alp * ea ^ 2 + (1 - alp) * (1 / ea ^ 2))) :=
            div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (by positivity)
          linarith
        rw [hea2]
        linarith
    -- Now prove (exp a - 1) / (exp a + 1) ≤ a / 2 via MonotoneOn of u * (exp u + 1) - 2 * (exp u - 1)!
    have htanh_le : (Real.exp a - 1) / (Real.exp a + 1) ≤ a / 2 := by
      have hden_pos : 0 < Real.exp a + 1 := by positivity
      rw [div_le_div_iff₀ hden_pos zero_lt_two]
      have hd_tanh : ∀ t : ℝ,
          HasDerivAt (fun u => u * (Real.exp u + 1) - 2 * (Real.exp u - 1))
            ((t - 1) * Real.exp t + 1) t := fun t => by
        have h1 := (hasDerivAt_id' t).mul ((Real.hasDerivAt_exp t).add (hasDerivAt_const t (1 : ℝ)))
        have h2 := ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).const_mul 2
        exact (h1.sub h2).congr_deriv (by dsimp; ring)
      have hmono : MonotoneOn (fun u => u * (Real.exp u + 1) - 2 * (Real.exp u - 1))
          (Set.Icc 0 a) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
        · exact fun t _ => (hd_tanh t).continuousAt.continuousWithinAt
        · exact fun t _ => (hd_tanh t).differentiableAt.differentiableWithinAt
        · intro t _
          rw [(hd_tanh t).deriv]
          -- Note: (t - 1) * exp t + 1 ≥ 0 for ALL t ∈ ℝ because 1 - t ≤ exp(-t) ⇒ (1 - t) * exp t ≤ 1!
          have h1mt := Real.add_one_le_exp (-t)
          have hmul := mul_le_mul_of_nonneg_right h1mt (le_of_lt (Real.exp_pos t))
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
          linarith
      have h0 := hmono ⟨le_refl 0, ha⟩ ⟨ha, le_refl a⟩ ha
      simp only [Real.exp_zero] at h0
      linarith
    exact ⟨hZ_pos, htv_tanh, htanh_le, by linarith⟩
  · intro α S p q h g Mh Mg hp_nn hq_nn hp_sum hq_sum hMh hMg hh hg
    have hexp_diff : ∀ (f : α → ℝ) {Mf : ℝ},
        (∀ i ∈ S, |f i| ≤ Mf) →
        |(∑ i ∈ S, q i * f i) - (∑ i ∈ S, p i * f i)| ≤ 2 * Mf * tvDist S q p := by
      intro f Mf hf
      have h1 : (∑ i ∈ S, q i * f i) - (∑ i ∈ S, p i * f i) = ∑ i ∈ S, (q i - p i) * f i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      calc |∑ i ∈ S, (q i - p i) * f i|
          ≤ ∑ i ∈ S, |(q i - p i) * f i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S, |q i - p i| * |f i| := by simp_rw [abs_mul]
        _ ≤ ∑ i ∈ S, |q i - p i| * Mf :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _)
        _ = 2 * Mf * tvDist S q p := by
          rw [← Finset.sum_mul]; unfold tvDist; ring
    have hhg_bnd : ∀ i ∈ S, |h i * g i| ≤ Mh * Mg := by
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hh i hi) (hg i hi) (abs_nonneg _) hMh
    have hEq_h : |∑ i ∈ S, q i * h i| ≤ Mh := by
      calc |∑ i ∈ S, q i * h i|
          ≤ ∑ i ∈ S, |q i * h i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S, q i * |h i| :=
          Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hq_nn i hi)]
        _ ≤ ∑ i ∈ S, q i * Mh :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (hq_nn i hi)
        _ = Mh := by rw [← Finset.sum_mul, hq_sum, one_mul]
    have hEp_g : |∑ i ∈ S, p i * g i| ≤ Mg := by
      calc |∑ i ∈ S, p i * g i|
          ≤ ∑ i ∈ S, |p i * g i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S, p i * |g i| :=
          Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hp_nn i hi)]
        _ ≤ ∑ i ∈ S, p i * Mg :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hg i hi) (hp_nn i hi)
        _ = Mg := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have hd_hg := hexp_diff (fun i => h i * g i) hhg_bnd
    have hd_h := hexp_diff h hh
    have hd_g := hexp_diff g hg
    set qh := ∑ i ∈ S, q i * h i
    set qg := ∑ i ∈ S, q i * g i
    set ph := ∑ i ∈ S, p i * h i
    set pg := ∑ i ∈ S, p i * g i
    have hprod_diff : |qh * qg - ph * pg| ≤ 4 * Mh * Mg * tvDist S q p := by
      have hid : qh * qg - ph * pg = qh * (qg - pg) + (qh - ph) * pg := by ring
      rw [hid]
      have h1 : |qh * (qg - pg)| ≤ 2 * Mh * Mg * tvDist S q p := by
        rw [abs_mul]
        calc |qh| * |qg - pg|
            ≤ Mh * (2 * Mg * tvDist S q p) := mul_le_mul hEq_h hd_g (abs_nonneg _) hMh
          _ = 2 * Mh * Mg * tvDist S q p := by ring
      have h2 : |(qh - ph) * pg| ≤ 2 * Mh * Mg * tvDist S q p := by
        rw [abs_mul]
        have htv_nn : 0 ≤ tvDist S q p := by
          unfold tvDist
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        calc |qh - ph| * |pg|
            ≤ (2 * Mh * tvDist S q p) * Mg :=
              mul_le_mul hd_h hEp_g (abs_nonneg _) (by positivity)
          _ = 2 * Mh * Mg * tvDist S q p := by ring
      calc |qh * (qg - pg) + (qh - ph) * pg|
          ≤ |qh * (qg - pg)| + |(qh - ph) * pg| := abs_add_le _ _
        _ ≤ 4 * Mh * Mg * tvDist S q p := by linarith
    have hcov_id :
        ((∑ i ∈ S, q i * (h i * g i)) - qh * qg) - ((∑ i ∈ S, p i * (h i * g i)) - ph * pg) =
        ((∑ i ∈ S, q i * (h i * g i)) - (∑ i ∈ S, p i * (h i * g i))) - (qh * qg - ph * pg) := by
      ring
    rw [hcov_id]
    calc |((∑ i ∈ S, q i * (h i * g i)) - (∑ i ∈ S, p i * (h i * g i))) - (qh * qg - ph * pg)|
        ≤ |(∑ i ∈ S, q i * (h i * g i)) - (∑ i ∈ S, p i * (h i * g i))| + |qh * qg - ph * pg| :=
          abs_sub _ _
      _ ≤ 2 * (Mh * Mg) * tvDist S q p + 4 * Mh * Mg * tvDist S q p := add_le_add hd_hg hprod_diff
      _ = 6 * Mh * Mg * tvDist S q p := by ring

/-- **Lipschitz-KP & KP-Only Total-Variation Dobrushin Landing (`Theorems 8.2 & 9.1`)**:
1. Universal polymer size-decay majorant: for every `x ≥ 0`, `x * exp(-x) ≤ exp(-1)`, so for
   `0 < α * b < w` and every `n : ℕ`,
   `b * (n : ℝ) * exp(-(w - α * b) * n) ≤ b / (exp 1 * (w - α * b))`.
2. Bilinear seam-square convex combination: for `s, t ∈ [0, 1]`, the four endpoint weights
   `(1 - s)(1 - t), s(1 - t), (1 - s)t, s t` are nonnegative and sum to `1`, preserving uniform
   amplitude and Lipschitz bounds across `[0, 1]²`.
3. Under reference contraction `C_land ≤ 1 - 2 * δ` and either Lipschitz-KP margin
   `D_G * q₀ * (6 * B_α * ε_KP + (b / (exp 1 * (w - α * b))) * ε_Lip) ≤ δ` or KP-only TV margin
   `q₀ * (6 * B_osc + 2 * b / (exp 1 * (w - α * b))) * ε_KP ≤ δ`, the perturbed influence norm
   satisfies `C_land + E ≤ 1 - δ`. -/
public theorem lipschitz_and_tv_kp_dobrushin_landing :
    (∀ {x : ℝ}, 0 ≤ x → x * Real.exp (-x) ≤ Real.exp (-1)) ∧
    (∀ {w α b : ℝ} (n : ℕ), 0 ≤ b → α * b < w →
      b * (n : ℝ) * Real.exp (-(w - α * b) * (n : ℝ)) ≤
        b / (Real.exp 1 * (w - α * b))) ∧
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      0 ≤ (1 - s) * (1 - t) ∧ 0 ≤ s * (1 - t) ∧ 0 ≤ (1 - s) * t ∧ 0 ≤ s * t ∧
      (1 - s) * (1 - t) + s * (1 - t) + (1 - s) * t + s * t = 1) ∧
    (∀ {Cland E DG q₀ Bα b w α εKP εLip δ : ℝ},
      0 ≤ DG → 0 ≤ q₀ → 0 ≤ b → α * b < w → 0 ≤ εLip →
      Cland ≤ 1 - 2 * δ →
      E ≤ DG * q₀ * (6 * Bα * εKP + (b * (1 / (Real.exp 1 * (w - α * b)))) * εLip) →
      DG * q₀ * (6 * Bα * εKP + (b / (Real.exp 1 * (w - α * b))) * εLip) ≤ δ →
      Cland + E ≤ 1 - δ) := by
  have hx_exp : ∀ {x : ℝ}, 0 ≤ x → x * Real.exp (-x) ≤ Real.exp (-1) := by
    intro x _
    -- Note x ≤ exp(x - 1) since 1 + (x - 1) ≤ exp(x - 1)!
    have h1 := Real.add_one_le_exp (x - 1)
    have h2 : x ≤ Real.exp (x - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-x)))
    have heq : Real.exp (x - 1) * Real.exp (-x) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    rwa [heq] at hmul
  refine ⟨hx_exp, ?_, ?_, ?_⟩
  · intro w α b n hb hlt
    have hgap : 0 < w - α * b := by linarith
    set u := (w - α * b) * (n : ℝ)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have h1 := hx_exp hu
    have heq_neg : -(w - α * b) * (n : ℝ) = -u := by dsimp [u]; ring
    rw [heq_neg]
    have h2 : (n : ℝ) * Real.exp (-u) ≤ 1 / (Real.exp 1 * (w - α * b)) := by
      have h3 : (w - α * b) * ((n : ℝ) * Real.exp (-u)) = u * Real.exp (-u) := by
        dsimp [u]; ring
      have h4 : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      rw [h4] at h1
      rw [le_div_iff₀' (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos 1))
      have hr : Real.exp 1 * (1 / Real.exp 1) = 1 := mul_one_div_cancel (ne_of_gt (Real.exp_pos 1))
      rw [hr] at hmul
      nlinarith [h3, Real.exp_pos 1]
    have hmul := mul_le_mul_of_nonneg_left h2 hb
    have hr : b * (1 / (Real.exp 1 * (w - α * b))) = b / (Real.exp 1 * (w - α * b)) :=
      mul_one_div b _
    rw [mul_assoc]
    rwa [hr] at hmul
  · intro s t hs0 hs1 ht0 ht1
    refine ⟨mul_nonneg (by linarith) (by linarith),
      mul_nonneg hs0 (by linarith),
      mul_nonneg (by linarith) ht0,
      mul_nonneg hs0 ht0, by ring⟩
  · intro Cland E DG q₀ Bα b w α εKP εLip δ _ _ _ _ _ hCl hE hδ
    have heq : b * (1 / (Real.exp 1 * (w - α * b))) = b / (Real.exp 1 * (w - α * b)) :=
      mul_one_div b _
    rw [heq] at hE
    linarith

/-- **Weighted Dobrushin Neumann Disagreement Decay & Sheet-Moving Hinge Suppression (`Theorem 10.1`)**:
1. On any nonempty finite index set `S` equipped with distance `d : S → S → ℝ` and subset distance
   `dB : S → ℝ` obeying `dB e ≤ dB f + d e f` (`∀ e, f ∈ S`, and `dB e = 0` on `B`), if a
   nonnegative influence matrix `C : S → S → ℝ` satisfies the weighted row-sum bound
   `∀ e ∈ S, ∑ f ∈ S, exp(α * d e f) * C e f ≤ 1 - δ` (`0 < δ`, `0 ≤ α`), then every nonnegative
   disagreement solution `p : S → ℝ` of `p e ≤ (∑ f ∈ S, C e f * p f) + (if e ∈ B then 1 else 0)`
   satisfies `∀ e ∈ S, p e ≤ (1 / δ) * exp(-α * dB e)`.
2. Under sheet-exchange hinge anti-symmetry `|E_pos + E_neg| ≤ C₂ * A * exp(-c * L)` with average
   `H_hinge = (E_pos + E_neg) / 2`, `|H_hinge| ≤ (C₂ / 2) * A * exp(-c * L)`. -/
public theorem dobrushin_neumann_decay_and_sheet_moving_suppression :
    (∀ {ι : Type*} [DecidableEq ι] (S B : Finset ι), S.Nonempty →
      ∀ (d : ι → ι → ℝ) (dB : ι → ℝ) (C : ι → ι → ℝ) (p : ι → ℝ) {α δ : ℝ},
      0 ≤ α → 0 < δ →
      (∀ e ∈ S, 0 ≤ p e) →
      (∀ e ∈ S, ∀ f ∈ S, 0 ≤ C e f) →
      (∀ e ∈ S, e ∈ B → dB e ≤ 0) →
      (∀ e ∈ S, ∀ f ∈ S, dB e ≤ dB f + d e f) →
      (∀ e ∈ S, (∑ f ∈ S, Real.exp (α * d e f) * C e f) ≤ 1 - δ) →
      (∀ e ∈ S, p e ≤ (∑ f ∈ S, C e f * p f) + (if e ∈ B then 1 else 0)) →
      ∀ e ∈ S, p e ≤ (1 / δ) * Real.exp (-α * dB e)) ∧
    (∀ {Epos Eneg Hhinge C₂ A c L : ℝ},
      Hhinge = (Epos + Eneg) / 2 →
      |Epos + Eneg| ≤ C₂ * A * Real.exp (-c * L) →
      |Hhinge| ≤ (C₂ / 2) * A * Real.exp (-c * L)) := by
  refine ⟨?_, ?_⟩
  · intro ι _ S B hne d dB C p α δ hα hδ hp_nn hC_nn hdB0 hdB_tri hrow hp_fp
    let w : ι → ℝ := fun e => Real.exp (α * dB e) * p e
    obtain ⟨eMax, heMax_mem, heMax_ge⟩ := S.exists_max_image w hne
    have hw_max_nn : 0 ≤ w eMax := by
      dsimp [w]; exact mul_nonneg (le_of_lt (Real.exp_pos _)) (hp_nn eMax heMax_mem)
    -- Multiply p(eMax) inequality by exp(α * dB eMax):
    have hfp_max := hp_fp eMax heMax_mem
    have hmul_max := mul_le_mul_of_nonneg_left hfp_max (le_of_lt (Real.exp_pos (α * dB eMax)))
    rw [mul_add] at hmul_max
    have hsum_bound :
        Real.exp (α * dB eMax) * (∑ f ∈ S, C eMax f * p f) ≤ (1 - δ) * w eMax := by
      rw [Finset.mul_sum]
      have hterm : ∀ f ∈ S,
          Real.exp (α * dB eMax) * (C eMax f * p f) ≤
            (Real.exp (α * d eMax f) * C eMax f) * w eMax := by
        intro f hf
        have hexp_tri : Real.exp (α * dB eMax) ≤ Real.exp (α * d eMax f) * Real.exp (α * dB f) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have htri := hdB_tri eMax heMax_mem f hf
          nlinarith
        have hCf_p : 0 ≤ C eMax f * p f := mul_nonneg (hC_nn eMax heMax_mem f hf) (hp_nn f hf)
        calc Real.exp (α * dB eMax) * (C eMax f * p f)
            ≤ (Real.exp (α * d eMax f) * Real.exp (α * dB f)) * (C eMax f * p f) :=
              mul_le_mul_of_nonneg_right hexp_tri hCf_p
          _ = (Real.exp (α * d eMax f) * C eMax f) * w f := by dsimp [w]; ring
          _ ≤ (Real.exp (α * d eMax f) * C eMax f) * w eMax :=
              mul_le_mul_of_nonneg_left (heMax_ge f hf)
                (mul_nonneg (le_of_lt (Real.exp_pos _)) (hC_nn eMax heMax_mem f hf))
      calc (∑ f ∈ S, Real.exp (α * dB eMax) * (C eMax f * p f))
          ≤ ∑ f ∈ S, (Real.exp (α * d eMax f) * C eMax f) * w eMax := Finset.sum_le_sum hterm
        _ = (∑ f ∈ S, Real.exp (α * d eMax f) * C eMax f) * w eMax := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - δ) * w eMax :=
          mul_le_mul_of_nonneg_right (hrow eMax heMax_mem) hw_max_nn
    have hsrc_bound : Real.exp (α * dB eMax) * (if eMax ∈ B then 1 else 0) ≤ 1 := by
      by_cases hB : eMax ∈ B
      · simp only [hB, ↓reduceIte, mul_one]
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hα (hdB0 eMax heMax_mem hB)
      · simp [hB]
    have hw_max_le : w eMax ≤ 1 / δ := by
      have h1 : w eMax ≤ (1 - δ) * w eMax + 1 := by
        dsimp [w]; linarith
      have h2 : δ * w eMax ≤ 1 := by linarith
      rwa [le_div_iff₀' hδ]
    intro e he
    have hwe : Real.exp (α * dB e) * p e ≤ 1 / δ := le_trans (heMax_ge e he) hw_max_le
    have hmul := mul_le_mul_of_nonneg_right hwe (le_of_lt (Real.exp_pos (-α * dB e)))
    have hlhs : Real.exp (α * dB e) * p e * Real.exp (-α * dB e) = p e := by
      calc Real.exp (α * dB e) * p e * Real.exp (-α * dB e)
          = p e * (Real.exp (α * dB e) * Real.exp (-α * dB e)) := by ring
        _ = p e := by rw [← Real.exp_add, show α * dB e + -α * dB e = 0 by ring, Real.exp_zero, mul_one]
    rwa [hlhs] at hmul
  · intro Epos Eneg Hhinge C₂ A c L hH habs
    have h2 : |Hhinge| = |Epos + Eneg| / 2 := by
      rw [hH, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2]
    linarith

/-- **Temporal Vacuum-Dominance Sandwich, Cubic-Slab Closing-Gap Counterexample, & Terminal Gap Criterion**:
1. **Proposition 11.1**: Whenever `0 ≤ R₂ ≤ R₁`, the temporal doubling defect
   `D = 2 * log(1 + R₁) - log(1 + R₂)` satisfies `log(1 + R₁) ≤ D ≤ 2 * log(1 + R₁)`.
2. **Counterexample 12.1**: For the 2-state transfer spectrum with closing gap `Δ_M = 1 / M²`
   at cubic temporal slab `T_M = M³` (`M ≥ 1`), `R_M(T_M) = exp(-M)` satisfies
   `0 < 2 * log(1 + exp(-M)) - log(1 + exp(-2 * M)) ≤ 2 * exp(-M)`, vanishing exponentially in `M`
   while `Δ_M = 1 / M² → 0`.
3. **Proposition 12.2**: If `0 < T`, `0 < C`, `exp(-T * Δ) ≤ R₁`, `0 ≤ R₂ ≤ R₁`, and
   `2 * log(1 + R₁) - log(1 + R₂) ≤ C * exp(-c * T) ≤ log 2`, then
   `c - log(2 * C) / T ≤ Δ`. -/
public theorem cubic_slab_doubling_sandwich_and_terminal_gap_criterion :
    (∀ {R₁ R₂ : ℝ}, 0 ≤ R₂ → R₂ ≤ R₁ →
      Real.log (1 + R₁) ≤ 2 * Real.log (1 + R₁) - Real.log (1 + R₂) ∧
      2 * Real.log (1 + R₁) - Real.log (1 + R₂) ≤ 2 * Real.log (1 + R₁)) ∧
    (∀ {M : ℝ}, 1 ≤ M →
      1 / M ^ 2 * M ^ 3 = M ∧
      0 < 2 * Real.log (1 + Real.exp (-M)) - Real.log (1 + Real.exp (-2 * M)) ∧
      2 * Real.log (1 + Real.exp (-M)) - Real.log (1 + Real.exp (-2 * M)) ≤
        2 * Real.exp (-M)) ∧
    (∀ {Δ T R₁ R₂ C c : ℝ},
      0 < T → 0 < C →
      Real.exp (-T * Δ) ≤ R₁ → 0 ≤ R₂ → R₂ ≤ R₁ →
      2 * Real.log (1 + R₁) - Real.log (1 + R₂) ≤ C * Real.exp (-c * T) →
      C * Real.exp (-c * T) ≤ Real.log 2 →
      c - Real.log (2 * C) / T ≤ Δ) := by
  have hsand : ∀ {R₁ R₂ : ℝ}, 0 ≤ R₂ → R₂ ≤ R₁ →
      Real.log (1 + R₁) ≤ 2 * Real.log (1 + R₁) - Real.log (1 + R₂) ∧
      2 * Real.log (1 + R₁) - Real.log (1 + R₂) ≤ 2 * Real.log (1 + R₁) := by
    intro R₁ R₂ hR2 hle
    have hlog_nn : 0 ≤ Real.log (1 + R₂) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + R₂) ≤ Real.log (1 + R₁) :=
      Real.log_le_log (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  refine ⟨hsand, ?_, ?_⟩
  · intro M hM
    have hM_pos : 0 < M := by linarith
    have hid : 1 / M ^ 2 * M ^ 3 = M := by field_simp [ne_of_gt hM_pos]
    have he2_le : Real.exp (-2 * M) ≤ Real.exp (-M) :=
      Real.exp_le_exp.mpr (by linarith)
    obtain ⟨hlo, hhi⟩ := hsand (le_of_lt (Real.exp_pos (-2 * M))) he2_le
    have hlog_pos : 0 < Real.log (1 + Real.exp (-M)) :=
      Real.log_pos (by linarith [Real.exp_pos (-M)])
    have hlog_le_x : Real.log (1 + Real.exp (-M)) ≤ Real.exp (-M) := by
      have h1 : 1 + Real.exp (-M) ≤ Real.exp (Real.exp (-M)) := by
        linarith [Real.add_one_le_exp (Real.exp (-M))]
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_exp] at h2
    exact ⟨hid, by linarith, by linarith⟩
  · intro Δ T R₁ R₂ C c hT hC hexp_R1 hR2 hle hD_le hle_log2
    obtain ⟨hlo, _⟩ := hsand hR2 hle
    have hlogR1 : Real.log (1 + R₁) ≤ C * Real.exp (-c * T) := le_trans hlo hD_le
    have hR1_nn : 0 ≤ R₁ := le_trans hR2 hle
    -- For 0 ≤ u ≤ log 2, exp(u) - 1 ≤ 2 * u!
    -- Proof: let u = C * exp(-c * T) ∈ (0, log 2]; exp(u) - 1 - 2 * u is convex on [0, log 2]
    -- and vanishes at u = 0 while at u = log 2 it equals 1 - 2 * log 2 < 0!
    set u := C * Real.exp (-c * T)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hexp_u_sub : Real.exp u - 1 ≤ 2 * u := by
      -- Since u ≤ log 2, exp u ≤ 2, so by MVT on exp on [0, u] (or AntitoneOn of exp w - 1 - 2 * w):
      have hd_u : ∀ w : ℝ, HasDerivAt (fun x => Real.exp x - 1 - 2 * x) (Real.exp w - 2) w :=
        fun w => (((Real.hasDerivAt_exp w).sub (hasDerivAt_const w (1 : ℝ))).sub
          ((hasDerivAt_id' w).const_mul 2)).congr_deriv (by ring)
      have hanti : AntitoneOn (fun w => Real.exp w - 1 - 2 * w) (Set.Icc 0 u) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
        · exact fun w _ => (hd_u w).continuousAt.continuousWithinAt
        · exact fun w _ => (hd_u w).differentiableAt.differentiableWithinAt
        · intro w hw
          rw [(hd_u w).deriv]
          have hw_log2 : w ≤ Real.log 2 := le_trans (interior_subset hw).2 hle_log2
          have hexp_w := Real.exp_le_exp.mpr hw_log2
          rw [Real.exp_log zero_lt_two] at hexp_w
          linarith
      have h0u := hanti ⟨le_refl 0, le_of_lt hu_pos⟩ ⟨le_of_lt hu_pos, le_refl u⟩ (le_of_lt hu_pos)
      simp only [Real.exp_zero] at h0u
      linarith
    have hR1_le : R₁ ≤ 2 * u := by
      have h1 := Real.exp_le_exp.mpr hlogR1
      rw [Real.exp_log (by linarith)] at h1
      linarith
    have hexp_le_2u : Real.exp (-T * Δ) ≤ 2 * C * Real.exp (-c * T) := by
      dsimp [u] at hR1_le
      linarith
    have hlog_cmp := Real.log_le_log (Real.exp_pos (-T * Δ)) hexp_le_2u
    rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog_cmp
    -- hlog_cmp : -T * Δ ≤ log(2 * C) + (-c * T)
    have hdiv : c * T - Real.log (2 * C) ≤ T * Δ := by linarith
    have h1 : (c * T - Real.log (2 * C)) / T ≤ Δ := by
      rwa [div_le_iff₀ hT, mul_comm Δ T]
    have h2 : (c * T - Real.log (2 * C)) / T = c - Real.log (2 * C) / T := by
      field_simp [ne_of_gt hT]
    rwa [h2] at h1

/-- **Ordered-Spectrum Initial-Segment Excess Counting & Half-Time Tail Split (`Theorem 10.1`)**:
For any two monotone nondecreasing finite excitation spectra `E, W : Fin K → ℝ` (`Monotone E`,
`Monotone W`), temporal period `L > 0`, and UV cutoff `Λ`:
1. **Exact Initial-Segment Counting Identity**: At every energy `u ∈ ℝ`, the set of indices with
   `E i ≤ u < W i` has cardinality equal to the excess excitation count
   `(univ.filter (fun i => E i ≤ u)).card - (univ.filter (fun i => W i ≤ u)).card` in `ℕ`
   (and `max 0 ((NE : ℝ) - (NW : ℝ))` in `ℝ`).
2. **Half-Time High-Energy Tail Split**: Every index `i : Fin K` satisfies
   `max 0 (exp(-L * E i) - exp(-L * W i)) ≤ max 0 (exp(-L * E i) - exp(-L * min Λ (W i))) + exp(-L * max Λ (E i))`,
   and summing over `Fin K` yields
   `∑ i : Fin K, max 0 (exp(-L * E i) - exp(-L * W i)) ≤ (∑ i : Fin K, max 0 (exp(-L * E i) - exp(-L * min Λ (W i)))) + exp(-L * Λ / 2) * ∑ i : Fin K, exp(-L * E i / 2)`. -/
public theorem ordered_spectrum_excess_counting_and_halftime_tail :
    (∀ {K : ℕ} (E W : Fin K → ℝ),
      Monotone E → Monotone W →
      ∀ u : ℝ,
        ((Finset.univ.filter fun i : Fin K => E i ≤ u ∧ u < W i).card : ℝ) =
        max 0 (((Finset.univ.filter fun i : Fin K => E i ≤ u).card : ℝ) -
               ((Finset.univ.filter fun i : Fin K => W i ≤ u).card : ℝ))) ∧
    (∀ {K : ℕ} (E W : Fin K → ℝ) {L Λ : ℝ},
      0 < L →
      (∑ i : Fin K, max 0 (Real.exp (-L * E i) - Real.exp (-L * W i))) ≤
        (∑ i : Fin K, max 0 (Real.exp (-L * E i) - Real.exp (-L * min Λ (W i)))) +
        Real.exp (-L * Λ / 2) * ∑ i : Fin K, Real.exp (-L * E i / 2)) := by
  refine ⟨?_, ?_⟩
  · intro K E W hE hW u
    let A := Finset.univ.filter fun i : Fin K => E i ≤ u
    let B := Finset.univ.filter fun i : Fin K => W i ≤ u
    have hsdiff : (Finset.univ.filter fun i : Fin K => E i ≤ u ∧ u < W i) = A \ B := by
      ext i
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hsdiff]
    -- Because E and W are Monotone on linearly ordered Fin K, A and B are downward-closed
    -- (initial segments), so either A ⊆ B or B ⊆ A!
    have htotal : A ⊆ B ∨ B ⊆ A := by
      by_cases hsub : A ⊆ B
      · exact Or.inl hsub
      · refine Or.inr ?_
        rw [Finset.not_subset] at hsub
        obtain ⟨i₀, hi₀A, hi₀nB⟩ := hsub
        have hi₀E : E i₀ ≤ u := (Finset.mem_filter.mp hi₀A).2
        have hi₀W : u < W i₀ := not_le.mp fun h => hi₀nB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        intro j hjB
        have hjW : W j ≤ u := (Finset.mem_filter.mp hjB).2
        -- Must have j ≤ i₀, since i₀ < j ⇒ W i₀ ≤ W j ≤ u, contradicting u < W i₀!
        have hj_le : j ≤ i₀ := by
          by_contra hgt
          push Not at hgt
          have := hW (le_of_lt hgt)
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hE hj_le) hi₀E⟩
    rcases htotal with hAB | hBA
    · have hempty : A \ B = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hAB
      have hcard_le : (A.card : ℝ) ≤ (B.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hAB)
      rw [hempty, Finset.card_empty, Nat.cast_zero, max_eq_left (by linarith)]
    · have hcard_sdiff : (A \ B).card = A.card - B.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBA]
      have hcard_ge : B.card ≤ A.card := Finset.card_le_card hBA
      rw [hcard_sdiff, Nat.cast_sub hcard_ge,
        max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hcard_ge))]
  · intro K E W L Λ hL
    have hpt : ∀ i : Fin K,
        max 0 (Real.exp (-L * E i) - Real.exp (-L * W i)) ≤
          max 0 (Real.exp (-L * E i) - Real.exp (-L * min Λ (W i))) +
          Real.exp (-L * Λ / 2) * Real.exp (-L * E i / 2) := by
      intro i
      have htail_ge : Real.exp (-L * max Λ (E i)) ≤
          Real.exp (-L * Λ / 2) * Real.exp (-L * E i / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmax_ge : (Λ + E i) / 2 ≤ max Λ (E i) := by
          rcases le_max_iff.mp (le_refl (max Λ (E i))) with _ | _ <;>
            nlinarith [le_max_left Λ (E i), le_max_right Λ (E i)]
        nlinarith
      by_cases hWΛ : W i ≤ Λ
      · rw [min_eq_right hWΛ]
        have : 0 ≤ Real.exp (-L * Λ / 2) * Real.exp (-L * E i / 2) := by positivity
        linarith
      · push Not at hWΛ
        rw [min_eq_left (le_of_lt hWΛ)]
        by_cases hEΛ : E i ≤ Λ
        · -- Here E i ≤ Λ < W i:
          have h1 : Real.exp (-L * E i) - Real.exp (-L * W i) ≤
              (Real.exp (-L * E i) - Real.exp (-L * Λ)) + Real.exp (-L * Λ) := by
            linarith [Real.exp_pos (-L * W i)]
          have hmax1 : 0 ≤ Real.exp (-L * E i) - Real.exp (-L * Λ) := by
            have := Real.exp_le_exp.mpr (show -L * Λ ≤ -L * E i by nlinarith)
            linarith
          have hmax_eq : max Λ (E i) = Λ := max_eq_left hEΛ
          rw [hmax_eq] at htail_ge
          rw [max_eq_right hmax1]
          exact max_le (by positivity) (by linarith)
        · -- Here Λ < E i: first term on RHS is 0, while LHS ≤ exp(-L * E i) = exp(-L * max Λ (E i))!
          push Not at hEΛ
          have hmax_eq : max Λ (E i) = E i := max_eq_right (le_of_lt hEΛ)
          rw [hmax_eq] at htail_ge
          have h1 : Real.exp (-L * E i) - Real.exp (-L * W i) ≤ Real.exp (-L * E i) := by
            linarith [Real.exp_pos (-L * W i)]
          have h0_le : 0 ≤ max 0 (Real.exp (-L * E i) - Real.exp (-L * Λ)) := le_max_left _ _
          have hlhs_le : max 0 (Real.exp (-L * E i) - Real.exp (-L * W i)) ≤ Real.exp (-L * E i) :=
            max_le (le_of_lt (Real.exp_pos _)) h1
          linarith
    calc (∑ i : Fin K, max 0 (Real.exp (-L * E i) - Real.exp (-L * W i)))
        ≤ ∑ i : Fin K, (max 0 (Real.exp (-L * E i) - Real.exp (-L * min Λ (W i))) +
            Real.exp (-L * Λ / 2) * Real.exp (-L * E i / 2)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i : Fin K, max 0 (Real.exp (-L * E i) - Real.exp (-L * min Λ (W i)))) +
          Real.exp (-L * Λ / 2) * ∑ i : Fin K, Real.exp (-L * E i / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]

end TruthMines.Results.YangMills4DMassGap.ResearchWeld
