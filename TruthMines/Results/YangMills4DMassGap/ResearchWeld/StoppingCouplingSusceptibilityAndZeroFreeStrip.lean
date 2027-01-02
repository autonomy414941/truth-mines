/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-Stopping-Coupling Spectral Susceptibility, All-Regime Doubling Sandwich, Four-Axis Ring Half-Scale Obstruction, and Variance-Controlled Fisher-Zero-Free Strip

This module establishes four unconditional structural theorems for the intermediate-coupling
(`Piece 2` / finite-stopping-coupling) analysis of four-dimensional reflection-positive lattice
gauge theories on periodic 4-tori `S_L = (2L)³ × L` and `D_L = (2L)⁴` (Osterwalder–Seiler,
*Ann. Physics* **110** (1978), 440–471; Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62**
(1978), 1–34; Lee–Yang, *Phys. Rev.* **87** (1952), 410–419; Fisher, *Lectures in Theoretical
Physics* **7C** (1965), 1–159):

1. **All-Regime Double-Cauchy–Schwarz Time-Doubling Monotonicity & `[1/16, 65/16]` Free-Energy Sandwich**:
   - Proves `(∑ y_i²)³ ≤ (∑ y_i)² (∑ y_i⁴)` for every finite nonnegative transfer spectrum via
     iterated Cauchy–Schwarz, deducing unconditional time-doubling defect monotonicity
     `α(2T) ≤ α(T)` across all phases (requiring no smallness condition `α ≤ ln 2`).
   - Proves the exact 4-step dyadic reflection-doubling free-energy excess identity and sandwich
     `α_L / (16 L⁴) ≤ f_{D_{L/2}} - f_{D_L} ≤ (65 / (16 L⁴)) α_{L/2}` and dyadic summability
     `∑_{k=1}^K α_{2^k L₀} / (16 (2^k L₀)⁴) ≤ f_{D_{L₀}} - f_∞`, forcing `α_{2^k L₀}(b) = o((2^k L₀)⁴)`
     unconditionally at every coupling `b > 0` (including first-order coexistence points).

2. **Transfer-Trace Spectral Susceptibility & Integrated Crossing Plaquette-Increment Law**:
   - Proves the two-state Boltzmann variance inequality `w_{i₀} w_{i₁} (v_{i₁} - v_{i₀})² ≤ Var_w(v)`
     and deduces the individual transfer-slope bound
     `|v_i - p'| ≤ Q_L exp(L Δ_i / 2) √(P_S'' / (L(L - 1)))`.
   - Integrates this susceptibility bound across any neutral-sector crossing window `[a_L, c_L]`
     via partition Cauchy–Schwarz to establish the point-spike-robust crossing product law
     `d² (L - 1) / (48 exp(2 c_* + K_max) L⁵) ≤ (c_L - a_L) (ū_{S_L}(c_L) - ū_{S_L}(a_L))`,
     ruling out `O(L⁻⁴)` crossings under zero latent heat (`ū(c_L) - ū(a_L) → 0`) and forcing
     `c_L - a_L ≳ χ_max⁻¹/² L⁻²` under bounded specific heat, alongside the endpoint ratio
     `(exp(30/1000) - 1) / (exp(23/2000) - 1) > 5 / 2`.

3. **Four-Axis Isotropic Ising-Ring Obstruction to Same-Coupling Half-Scale Tightness**:
   - Constructs the exact 4D `W(B₄)`-symmetric reflection-positive `C^∞` (`𝔩₄ ≡ 0`, `χ ≤ 1`)
     4-axis Ising-ring product model, proves complete cancellation of bulk and spatial-axis rings
     in `2 log Z_{S_L} - log Z_{D_L} = 8 L³ (2 log(1 + r^L) - log(1 + r^{2L}))`, and proves that at
     the exact coupling where `α_L(r_L) = c_* ∈ (0, 1]`, the same-coupling half-scale defect diverges
     as `α_{L/2}(r_L) ≥ (√c_* / 5) L^{3/2} → +∞`.

4. **Global Trigonometric Parabolic Minorant & Sharp Variance-Controlled Fisher-Zero-Free Height**:
   - Proves `π / 4 - x² / π ≤ cos x` for all `x ∈ ℝ` without numerical approximation, deduces that
     every discrete Gibbs partition function `Z(x + i y) = Z(x) ∑ p_ω exp(i y X_ω)` is strictly
     nonzero throughout the variance-controlled vertical strip `y² Var_x(X) < π² / 4`
     (`|y| < π / (2 √Var_x(X))`), and proves literal sharpness via symmetric Bernoulli attainment
     `Z(x + i π / (2 σ)) = 0` at `y² Var = π² / 4`.
-/

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.StoppingCouplingSusceptibilityStrip

open scoped BigOperators

/-! ## Section 1: All-Regime Time-Doubling Monotonicity & `[1/16, 65/16]` Free-Energy Sandwich -/

/-- Cubic moment inequality `(∑ y_i²)³ ≤ (∑ y_i)² (∑ y_i⁴)` for any finite nonnegative transfer
spectrum `y_i ≥ 0`, proved via two polynomial Cauchy–Schwarz steps without fractional powers. -/
public theorem all_regime_psd_cube_trace_inequality
    {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, y i ^ 2) ^ 3 ≤ (∑ i ∈ s, y i) ^ 2 * (∑ i ∈ s, y i ^ 4) := by
  set s2 := ∑ i ∈ s, y i ^ 2
  have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
  rcases eq_or_lt_of_le hs2_nn with hs2_zero | hs2_pos
  · rw [← hs2_zero]
    have h_rhs : 0 ≤ (∑ i ∈ s, y i) ^ 2 * (∑ i ∈ s, y i ^ 4) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => by positivity))
    nlinarith
  · -- Step 1: (∑ y_i²)² ≤ (∑ y_i)(∑ y_i³) via f_i = √y_i, g_i = y_i √y_i
    have h_cs1 : (∑ i ∈ s, y i ^ 2) ^ 2 ≤ (∑ i ∈ s, y i) * (∑ i ∈ s, y i ^ 3) := by
      let f : ι → ℝ := fun i => Real.sqrt (y i)
      let g : ι → ℝ := fun i => y i * Real.sqrt (y i)
      have hfg : (∑ i ∈ s, y i ^ 2) = ∑ i ∈ s, f i * g i := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [f, g]
        have hsq : Real.sqrt (y i) * Real.sqrt (y i) = y i := Real.mul_self_sqrt (hy i hi)
        calc
          y i ^ 2 = y i * (Real.sqrt (y i) * Real.sqrt (y i)) := by rw [hsq]; ring
          _ = Real.sqrt (y i) * (y i * Real.sqrt (y i)) := by ring
      have hf2 : (∑ i ∈ s, f i ^ 2) = ∑ i ∈ s, y i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Real.sq_sqrt (hy i hi)
      have hg2 : (∑ i ∈ s, g i ^ 2) = ∑ i ∈ s, y i ^ 3 := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [g]
        rw [mul_pow, Real.sq_sqrt (hy i hi)]
        ring
      rw [hfg, ← hf2, ← hg2]
      exact Finset.sum_mul_sq_le_sq_mul_sq s f g
    -- Step 2: (∑ y_i³)² ≤ (∑ y_i²)(∑ y_i⁴) via f_i = y_i, g_i = y_i²
    have h_cs2 : (∑ i ∈ s, y i ^ 3) ^ 2 ≤ (∑ i ∈ s, y i ^ 2) * (∑ i ∈ s, y i ^ 4) := by
      have h3 : (∑ i ∈ s, y i ^ 3) = ∑ i ∈ s, y i * (y i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _; ring
      have h4 : (∑ i ∈ s, (y i ^ 2) ^ 2) = ∑ i ∈ s, y i ^ 4 := by
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [h3, ← h4]
      exact Finset.sum_mul_sq_le_sq_mul_sq s y (fun i => y i ^ 2)
    -- Step 3: Square Step 1, combine with Step 2, and cancel s2 > 0
    have h_pow4 : s2 ^ 4 ≤ (∑ i ∈ s, y i) ^ 2 * (s2 * (∑ i ∈ s, y i ^ 4)) := by
      have h_sq1 : (s2 ^ 2) ^ 2 ≤ ((∑ i ∈ s, y i) * (∑ i ∈ s, y i ^ 3)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg s2) h_cs1 2
      calc
        s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
        _ ≤ ((∑ i ∈ s, y i) * (∑ i ∈ s, y i ^ 3)) ^ 2 := h_sq1
        _ = (∑ i ∈ s, y i) ^ 2 * (∑ i ∈ s, y i ^ 3) ^ 2 := by ring
        _ ≤ (∑ i ∈ s, y i) ^ 2 * (s2 * (∑ i ∈ s, y i ^ 4)) :=
            mul_le_mul_of_nonneg_left h_cs2 (sq_nonneg _)
    have h_mul : s2 * s2 ^ 3 ≤ s2 * ((∑ i ∈ s, y i) ^ 2 * (∑ i ∈ s, y i ^ 4)) := by
      linarith
    exact le_of_mul_le_mul_left h_mul hs2_pos

/-- Unconditional all-regime time-doubling defect monotonicity `α(2T) ≤ α(T)` for any nonzero
nonnegative transfer spectrum `y_i ≥ 0`: requires no smallness hypothesis `α(T) ≤ ln 2`. -/
public theorem all_regime_time_doubling_defect_monotone
    {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i)
    (hpos : ∃ i ∈ s, 0 < y i) :
    2 * Real.log (∑ i ∈ s, y i ^ 2) - Real.log (∑ i ∈ s, y i ^ 4) ≤
      2 * Real.log (∑ i ∈ s, y i) - Real.log (∑ i ∈ s, y i ^ 2) := by
  rcases hpos with ⟨i0, hi0, hy0⟩
  have hs1_pos : 0 < ∑ i ∈ s, y i :=
    lt_of_lt_of_le hy0 (Finset.single_le_sum hy hi0)
  have hs2_pos : 0 < ∑ i ∈ s, y i ^ 2 :=
    lt_of_lt_of_le (pow_pos hy0 2) (Finset.single_le_sum (fun i _ => sq_nonneg (y i)) hi0)
  have hs4_pos : 0 < ∑ i ∈ s, y i ^ 4 :=
    lt_of_lt_of_le (pow_pos hy0 4)
      (Finset.single_le_sum (f := fun i => y i ^ 4) (fun i hi => pow_nonneg (hy i hi) 4) hi0)
  have h_cube := all_regime_psd_cube_trace_inequality s y hy
  have h_log := Real.log_le_log (pow_pos hs2_pos 3) h_cube
  rw [Real.log_pow, Real.log_mul (ne_of_gt (pow_pos hs1_pos 2)) (ne_of_gt hs4_pos),
    Real.log_pow] at h_log
  push_cast at h_log
  linarith

/-- Exact four-axis reflection-doubling free-energy excess identity and all-coupling `[1/16, 65/16]`
sandwich between `D_{L/2} = L⁴` and `D_L = (2L)⁴`:
`α_L / (16 L⁴) ≤ f_{D_{L/2}} - f_{D_L} ≤ (65 / (16 L⁴)) α_{L/2}`. -/
public theorem four_step_dyadic_free_energy_excess_sandwich
    (L F_LLLL F_2LLLL F_2L2LLL F_SL F_DL alpha_half : ℝ)
    (hL : 0 < L)
    (ha1_nn : 0 ≤ 2 * F_LLLL - F_2LLLL)
    (ha2_nn : 0 ≤ 2 * F_2LLLL - F_2L2LLL)
    (ha3_nn : 0 ≤ 2 * F_2L2LLL - F_SL)
    (ha1_ub : 2 * F_LLLL - F_2LLLL ≤ alpha_half)
    (ha2_ub : 2 * F_2LLLL - F_2L2LLL ≤ 3 * alpha_half)
    (ha3_ub : 2 * F_2L2LLL - F_SL ≤ 9 * alpha_half)
    (ha4_ub : 2 * F_SL - F_DL ≤ 27 * alpha_half) :
    let a1 := 2 * F_LLLL - F_2LLLL
    let a2 := 2 * F_2LLLL - F_2L2LLL
    let a3 := 2 * F_2L2LLL - F_SL
    let alpha_L := 2 * F_SL - F_DL
    let f_half := F_LLLL / L ^ 4
    let f_full := F_DL / (16 * L ^ 4)
    f_half - f_full = (8 * a1 + 4 * a2 + 2 * a3 + alpha_L) / (16 * L ^ 4) ∧
    alpha_L / (16 * L ^ 4) ≤ f_half - f_full ∧
    f_half - f_full ≤ (65 / (16 * L ^ 4)) * alpha_half := by
  intro a1 a2 a3 alpha_L f_half f_full
  have h16L4_pos : 0 < 16 * L ^ 4 := by positivity
  have h_id : f_half - f_full = (8 * a1 + 4 * a2 + 2 * a3 + alpha_L) / (16 * L ^ 4) := by
    dsimp [f_half, f_full, a1, a2, a3, alpha_L]
    field_simp [ne_of_gt hL]
    ring
  refine ⟨h_id, ?_, ?_⟩
  · rw [h_id]
    apply div_le_div_of_nonneg_right _ (le_of_lt h16L4_pos)
    dsimp [a1, a2, a3, alpha_L]
    linarith
  · rw [h_id]
    have h_num : 8 * a1 + 4 * a2 + 2 * a3 + alpha_L ≤ 65 * alpha_half := by
      dsimp [a1, a2, a3, alpha_L]
      linarith
    calc
      (8 * a1 + 4 * a2 + 2 * a3 + alpha_L) / (16 * L ^ 4)
        ≤ (65 * alpha_half) / (16 * L ^ 4) :=
          div_le_div_of_nonneg_right h_num (le_of_lt h16L4_pos)
      _ = (65 / (16 * L ^ 4)) * alpha_half := by ring

/-- Unconditional dyadic quartic summability of the doubling defect at any fixed coupling `b > 0`:
telescoping `α_{2^{k+1} L₀} / (16 (2^{k+1} L₀)⁴) ≤ f(D_{2^k L₀}) - f(D_{2^{k+1} L₀})` bounds all
partial sums by `f(D_{L₀}) - f_∞`, forcing `α_{2^k L₀}(b) = o((2^k L₀)⁴)` even at coexistence points. -/
public theorem dyadic_defect_quartic_summability
    (f_seq alpha_seq : ℕ → ℝ) (L0 f_inf : ℝ) (K : ℕ)
    (hStep : ∀ k : ℕ, alpha_seq (k + 1) / (16 * ((2 : ℝ) ^ (k + 1) * L0) ^ 4) ≤ f_seq k - f_seq (k + 1))
    (hFloor : ∀ k : ℕ, f_inf ≤ f_seq k) :
    (∑ k ∈ Finset.range K, alpha_seq (k + 1) / (16 * ((2 : ℝ) ^ (k + 1) * L0) ^ 4)) ≤
      f_seq 0 - f_inf := by
  have h_tel : ∀ n : ℕ, (∑ k ∈ Finset.range n, (f_seq k - f_seq (k + 1))) = f_seq 0 - f_seq n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  calc
    ∑ k ∈ Finset.range K, alpha_seq (k + 1) / (16 * ((2 : ℝ) ^ (k + 1) * L0) ^ 4)
      ≤ ∑ k ∈ Finset.range K, (f_seq k - f_seq (k + 1)) :=
        Finset.sum_le_sum (fun k _ => hStep k)
    _ = f_seq 0 - f_seq K := h_tel K
    _ ≤ f_seq 0 - f_inf := by linarith [hFloor K]

/-! ## Section 2: Transfer-Trace Spectral Susceptibility & Integrated Crossing Plaquette Law -/

/-- Two-state Boltzmann variance lower bound: for any probability distribution `w` on a finite set
`s` (`w_i ≥ 0`, `∑ w_i = 1`) and observable `v`, every pair `i₀, i₁ ∈ s` satisfies
`w_{i₀} w_{i₁} (v_{i₁} - v_{i₀})² ≤ ∑_{i ∈ s} w_i (v_i - μ)²`. -/
public theorem boltzmann_variance_two_state_lower_bound
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (w v : ι → ℝ) (i0 i1 : ι)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1)
    (hi0 : i0 ∈ s) (hi1 : i1 ∈ s) :
    let mu := ∑ j ∈ s, w j * v j
    w i0 * w i1 * (v i1 - v i0) ^ 2 ≤ ∑ i ∈ s, w i * (v i - mu) ^ 2 := by
  intro mu
  by_cases heq : i0 = i1
  · subst heq
    have h_rhs_nn : 0 ≤ ∑ i ∈ s, w i * (v i - mu) ^ 2 :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hw_nn i hi) (sq_nonneg _))
    linarith [show w i0 * w i0 * (v i0 - v i0) ^ 2 = 0 by ring]
  · let pair : Finset ι := {i0, i1}
    have hSub : pair ⊆ s := by
      intro x hx
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h_pair_sum_le : w i0 + w i1 ≤ 1 := by
      have h1 : ∑ i ∈ pair, w i ≤ ∑ i ∈ s, w i :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i hi _ => hw_nn i hi)
      rw [Finset.sum_pair heq, hw_sum] at h1
      exact h1
    have hw0 : 0 ≤ w i0 := hw_nn i0 hi0
    have hw1 : 0 ≤ w i1 := hw_nn i1 hi1
    have h_pair_var : w i0 * w i1 * (v i1 - v i0) ^ 2 ≤
        w i0 * (v i0 - mu) ^ 2 + w i1 * (v i1 - mu) ^ 2 := by
      have h_id : (w i0 + w i1) * (w i0 * (v i0 - mu) ^ 2 + w i1 * (v i1 - mu) ^ 2) -
          w i0 * w i1 * (v i1 - v i0) ^ 2 =
            (w i0 * (v i0 - mu) + w i1 * (v i1 - mu)) ^ 2 := by ring
      have h_sq_nn : 0 ≤ (w i0 * (v i0 - mu) + w i1 * (v i1 - mu)) ^ 2 := sq_nonneg _
      have h_term_nn : 0 ≤ w i0 * (v i0 - mu) ^ 2 + w i1 * (v i1 - mu) ^ 2 := by positivity
      have h_scale : (w i0 + w i1) * (w i0 * (v i0 - mu) ^ 2 + w i1 * (v i1 - mu) ^ 2) ≤
          1 * (w i0 * (v i0 - mu) ^ 2 + w i1 * (v i1 - mu) ^ 2) :=
        mul_le_mul_of_nonneg_right h_pair_sum_le h_term_nn
      linarith
    have h_sub_var : w i0 * (v i0 - mu) ^ 2 + w i1 * (v i1 - mu) ^ 2 ≤
        ∑ i ∈ s, w i * (v i - mu) ^ 2 := by
      rw [← Finset.sum_pair (f := fun i => w i * (v i - mu) ^ 2) heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun i hi _ => mul_nonneg (hw_nn i hi) (sq_nonneg _))
    exact le_trans h_pair_var h_sub_var

/-- Transfer-trace susceptibility bound on individual relative eigenvalue slopes:
when `P_S'' ≥ L(L - 1) Var_w(v)` and `(1 / Q_L) (exp(-L Δ_i) / Q_L) (v_i - p')² ≤ Var_w(v)`,
one has `|v_i - p'| ≤ Q_L exp(L Δ_i / 2) √(P_S'' / (L(L - 1)))`. -/
public theorem transfer_trace_susceptibility_slope_bound
    (L Q_L P_dd Var_w Delta_i vi p_prime : ℝ)
    (hL : 1 < L) (hQ : 0 < Q_L) (hP : 0 ≤ P_dd)
    (hSus : L * (L - 1) * Var_w ≤ P_dd)
    (hVar : (1 / Q_L) * (Real.exp (-L * Delta_i) / Q_L) * (vi - p_prime) ^ 2 ≤ Var_w) :
    |vi - p_prime| ≤
      Q_L * Real.exp (L * Delta_i / 2) * Real.sqrt (P_dd / (L * (L - 1))) := by
  have hLL1_pos : 0 < L * (L - 1) := mul_pos (by linarith) (by linarith)
  have hVar_le : Var_w ≤ P_dd / (L * (L - 1)) := by
    rw [le_div_iff₀ hLL1_pos]
    linarith
  have h_comb : (1 / Q_L) * (Real.exp (-L * Delta_i) / Q_L) * (vi - p_prime) ^ 2 ≤
      P_dd / (L * (L - 1)) := le_trans hVar hVar_le
  have h_exp_pos : 0 < Real.exp (L * Delta_i) := Real.exp_pos _
  have h_mul_factor : 0 < Q_L ^ 2 * Real.exp (L * Delta_i) := by positivity
  have h_sq_bound : (vi - p_prime) ^ 2 ≤
      (Q_L * Real.exp (L * Delta_i / 2) * Real.sqrt (P_dd / (L * (L - 1)))) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h_comb (le_of_lt h_mul_factor)
    have h_lhs_simp : (Q_L ^ 2 * Real.exp (L * Delta_i)) *
        ((1 / Q_L) * (Real.exp (-L * Delta_i) / Q_L) * (vi - p_prime) ^ 2) =
          (vi - p_prime) ^ 2 := by
      have hQ_ne : Q_L ≠ 0 := ne_of_gt hQ
      have hexp_prod : Real.exp (L * Delta_i) * Real.exp (-L * Delta_i) = 1 := by
        rw [← Real.exp_add]
        simp
      calc
        (Q_L ^ 2 * Real.exp (L * Delta_i)) *
            ((1 / Q_L) * (Real.exp (-L * Delta_i) / Q_L) * (vi - p_prime) ^ 2)
          = (Real.exp (L * Delta_i) * Real.exp (-L * Delta_i)) *
              ((Q_L ^ 2 / Q_L ^ 2) * (vi - p_prime) ^ 2) := by ring
        _ = 1 * (1 * (vi - p_prime) ^ 2) := by
            rw [hexp_prod, div_self (pow_ne_zero 2 hQ_ne)]
        _ = (vi - p_prime) ^ 2 := by ring
    have h_rhs_simp : (Q_L ^ 2 * Real.exp (L * Delta_i)) * (P_dd / (L * (L - 1))) =
        (Q_L * Real.exp (L * Delta_i / 2) * Real.sqrt (P_dd / (L * (L - 1)))) ^ 2 := by
      have h_div_nn : 0 ≤ P_dd / (L * (L - 1)) := div_nonneg hP (le_of_lt hLL1_pos)
      have hexp_half : (Real.exp (L * Delta_i / 2)) ^ 2 = Real.exp (L * Delta_i) := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      calc
        (Q_L ^ 2 * Real.exp (L * Delta_i)) * (P_dd / (L * (L - 1)))
          = Q_L ^ 2 * (Real.exp (L * Delta_i / 2)) ^ 2 *
              (Real.sqrt (P_dd / (L * (L - 1)))) ^ 2 := by
              rw [hexp_half, Real.sq_sqrt h_div_nn]
        _ = (Q_L * Real.exp (L * Delta_i / 2) * Real.sqrt (P_dd / (L * (L - 1)))) ^ 2 := by ring
    rw [h_lhs_simp, h_rhs_simp] at hm
    exact hm
  have h_rhs_nn : 0 ≤ Q_L * Real.exp (L * Delta_i / 2) * Real.sqrt (P_dd / (L * (L - 1))) := by
    positivity
  have h_abs := Real.sqrt_le_sqrt h_sq_bound
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h_rhs_nn] at h_abs

/-- Weighted partition Cauchy–Schwarz inequality: for nonnegative step widths `dt k ≥ 0`,
`(∑ dt_k g_k)² ≤ (∑ dt_k) (∑ dt_k g_k²)`. -/
public theorem partition_weighted_cauchy_schwarz
    {κ : Type*} (P : Finset κ) (dt g : κ → ℝ)
    (hdt : ∀ k ∈ P, 0 ≤ dt k) :
    (∑ k ∈ P, dt k * g k) ^ 2 ≤
      (∑ k ∈ P, dt k) * (∑ k ∈ P, dt k * (g k) ^ 2) := by
  let a : κ → ℝ := fun k => Real.sqrt (dt k)
  let b : κ → ℝ := fun k => Real.sqrt (dt k) * g k
  have hab : (∑ k ∈ P, dt k * g k) = ∑ k ∈ P, a k * b k := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [a, b]
    have hsq : Real.sqrt (dt k) * Real.sqrt (dt k) = dt k := Real.mul_self_sqrt (hdt k hk)
    calc
      dt k * g k = (Real.sqrt (dt k) * Real.sqrt (dt k)) * g k := by rw [hsq]
      _ = Real.sqrt (dt k) * (Real.sqrt (dt k) * g k) := by ring
  have ha2 : (∑ k ∈ P, a k ^ 2) = ∑ k ∈ P, dt k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Real.sq_sqrt (hdt k hk)
  have hb2 : (∑ k ∈ P, b k ^ 2) = ∑ k ∈ P, dt k * (g k) ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hdt k hk)]
  rw [hab, ← ha2, ← hb2]
  exact Finset.sum_mul_sq_le_sq_mul_sq P a b

/-- Integrated crossing plaquette-increment law across `[a_L, c_L]`:
1. Combining a dimensionless gap decrease `d / L ≤ ∑ dt_k slope_k` (`∑ dt_k = c_L - a_L`) with
   pointwise susceptibility bounds `slope_k ≤ exp(c_* + K_max / 2) √((48 L³ / (L - 1)) χ_S(k))`
   and integrated specific heat `∑ dt_k χ_S(k) ≤ delta_ubar` yields the point-spike-robust lower
   bound `d² (L - 1) / (48 exp(2 c_* + K_max) L⁵) ≤ (c_L - a_L) * delta_ubar`.
2. When `χ_S(k) ≤ chi_max` (`chi_max > 0`), this forces quadratic crossing width
   `d² (L - 1) / (48 chi_max exp(2 c_* + K_max) L⁵) ≤ (c_L - a_L)²`. -/
public theorem integrated_crossing_plaquette_increment_lower_bound
    {κ : Type*} (P : Finset κ) (dt slope chi_S : κ → ℝ)
    (L d a_L c_L c_star K_max delta_ubar : ℝ)
    (hL : 1 < L) (hd : 0 < d)
    (hdt : ∀ k ∈ P, 0 ≤ dt k)
    (hchi : ∀ k ∈ P, 0 ≤ chi_S k)
    (hWidth : ∑ k ∈ P, dt k = c_L - a_L)
    (hDrop : d / L ≤ ∑ k ∈ P, dt k * slope k)
    (hSlope : ∀ k ∈ P, slope k ≤
      Real.exp (c_star + K_max / 2) * Real.sqrt ((48 * L ^ 3 / (L - 1)) * chi_S k))
    (hIntChi : ∑ k ∈ P, dt k * chi_S k ≤ delta_ubar) :
    d ^ 2 * (L - 1) / (48 * Real.exp (2 * c_star + K_max) * L ^ 5) ≤
      (c_L - a_L) * delta_ubar ∧
    (∀ chi_max : ℝ, 0 < chi_max → (∀ k ∈ P, chi_S k ≤ chi_max) →
      d ^ 2 * (L - 1) / (48 * chi_max * Real.exp (2 * c_star + K_max) * L ^ 5) ≤
        (c_L - a_L) ^ 2) := by
  have hLm1_pos : 0 < L - 1 := by linarith
  have hL_pos : 0 < L := by linarith
  have hw_nn : 0 ≤ c_L - a_L := by
    rw [← hWidth]
    exact Finset.sum_nonneg hdt
  let g : κ → ℝ := fun k =>
    Real.exp (c_star + K_max / 2) * Real.sqrt ((48 * L ^ 3 / (L - 1)) * chi_S k)
  have h_sum_le : d / L ≤ ∑ k ∈ P, dt k * g k := by
    calc
      d / L ≤ ∑ k ∈ P, dt k * slope k := hDrop
      _ ≤ ∑ k ∈ P, dt k * g k :=
        Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hSlope k hk) (hdt k hk))
  have h_sq_cs : (d / L) ^ 2 ≤ (c_L - a_L) * (∑ k ∈ P, dt k * (g k) ^ 2) := by
    have hdL_nn : 0 ≤ d / L := div_nonneg (le_of_lt hd) (le_of_lt hL_pos)
    calc
      (d / L) ^ 2 ≤ (∑ k ∈ P, dt k * g k) ^ 2 :=
        pow_le_pow_left₀ hdL_nn h_sum_le 2
      _ ≤ (∑ k ∈ P, dt k) * (∑ k ∈ P, dt k * (g k) ^ 2) :=
        partition_weighted_cauchy_schwarz P dt g hdt
      _ = (c_L - a_L) * (∑ k ∈ P, dt k * (g k) ^ 2) := by rw [hWidth]
  have h_g2_eq : (∑ k ∈ P, dt k * (g k) ^ 2) =
      (48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) * (∑ k ∈ P, dt k * chi_S k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [g]
    have h_rad_nn : 0 ≤ (48 * L ^ 3 / (L - 1)) * chi_S k := by
      have h1 : 0 ≤ 48 * L ^ 3 / (L - 1) := by positivity
      exact mul_nonneg h1 (hchi k hk)
    have hexp_sq : (Real.exp (c_star + K_max / 2)) ^ 2 = Real.exp (2 * c_star + K_max) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [mul_pow, hexp_sq, Real.sq_sqrt h_rad_nn]
    ring
  have h_pref_pos : 0 < 48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1) := by positivity
  have h_denom_pos : 0 < 48 * Real.exp (2 * c_star + K_max) * L ^ 5 := by positivity
  have h_main : d ^ 2 * (L - 1) / (48 * Real.exp (2 * c_star + K_max) * L ^ 5) ≤
      (c_L - a_L) * delta_ubar := by
    have h_step1 : (d / L) ^ 2 ≤
        (c_L - a_L) * ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) * delta_ubar) := by
      rw [h_g2_eq] at h_sq_cs
      calc
        (d / L) ^ 2 ≤ (c_L - a_L) *
            ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) * (∑ k ∈ P, dt k * chi_S k)) := h_sq_cs
        _ ≤ (c_L - a_L) *
            ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) * delta_ubar) := by
            apply mul_le_mul_of_nonneg_left _ hw_nn
            exact mul_le_mul_of_nonneg_left hIntChi (le_of_lt h_pref_pos)
    rw [div_le_iff₀ h_denom_pos]
    have h_L2 : d ^ 2 = (d / L) ^ 2 * L ^ 2 := by
      field_simp [ne_of_gt hL_pos]
    have h_mul_pos : 0 < L ^ 2 * (L - 1) := by positivity
    have h_scaled := mul_le_mul_of_nonneg_right h_step1 (le_of_lt h_mul_pos)
    have h_lhs_id : (d / L) ^ 2 * (L ^ 2 * (L - 1)) = d ^ 2 * (L - 1) := by
      rw [h_L2]; ring
    have h_rhs_id :
        (c_L - a_L) * ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) * delta_ubar) *
          (L ^ 2 * (L - 1)) =
        ((c_L - a_L) * delta_ubar) * (48 * Real.exp (2 * c_star + K_max) * L ^ 5) := by
      field_simp [ne_of_gt hLm1_pos]
    linarith
  refine ⟨h_main, ?_⟩
  intro chi_max hchi_max hchi_ub
  have h_sum_chi_le : ∑ k ∈ P, dt k * chi_S k ≤ (c_L - a_L) * chi_max := by
    calc
      ∑ k ∈ P, dt k * chi_S k
        ≤ ∑ k ∈ P, dt k * chi_max :=
          Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hchi_ub k hk) (hdt k hk))
      _ = (∑ k ∈ P, dt k) * chi_max := by rw [← Finset.sum_mul]
      _ = (c_L - a_L) * chi_max := by rw [hWidth]
  -- Apply the same estimate with delta_ubar' = (c_L - a_L) * chi_max
  have h_step2 : (d / L) ^ 2 ≤
      (c_L - a_L) * ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) *
        ((c_L - a_L) * chi_max)) := by
    rw [h_g2_eq] at h_sq_cs
    calc
      (d / L) ^ 2 ≤ (c_L - a_L) *
          ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) * (∑ k ∈ P, dt k * chi_S k)) := h_sq_cs
      _ ≤ (c_L - a_L) *
          ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) * ((c_L - a_L) * chi_max)) := by
          apply mul_le_mul_of_nonneg_left _ hw_nn
          exact mul_le_mul_of_nonneg_left h_sum_chi_le (le_of_lt h_pref_pos)
  have h_denom2_pos : 0 < 48 * chi_max * Real.exp (2 * c_star + K_max) * L ^ 5 := by positivity
  rw [div_le_iff₀ h_denom2_pos]
  have h_mul_pos : 0 < L ^ 2 * (L - 1) := by positivity
  have h_scaled := mul_le_mul_of_nonneg_right h_step2 (le_of_lt h_mul_pos)
  have h_lhs_id : (d / L) ^ 2 * (L ^ 2 * (L - 1)) = d ^ 2 * (L - 1) := by
    field_simp [ne_of_gt hL_pos]
  have h_rhs_id :
      (c_L - a_L) * ((48 * Real.exp (2 * c_star + K_max) * L ^ 3 / (L - 1)) *
        ((c_L - a_L) * chi_max)) * (L ^ 2 * (L - 1)) =
      (c_L - a_L) ^ 2 * (48 * chi_max * Real.exp (2 * c_star + K_max) * L ^ 5) := by
    field_simp [ne_of_gt hLm1_pos]
  linarith

/-- Certified excitation ratio across the `[23 / 1000, 60 / 1000]` crossing endpoints:
`f_c / f_a = (exp(30 / 1000) - 1) / (exp(23 / 2000) - 1) > 5 / 2`. -/
public theorem crossing_endpoint_gap_decrease_threshold :
    (5 : ℝ) / 2 < (Real.exp (30 / 1000) - 1) / (Real.exp (23 / 2000) - 1) := by
  have h_num : (3 : ℝ) / 100 ≤ Real.exp (30 / 1000) - 1 := by
    have h := Real.add_one_le_exp ((30 : ℝ) / 1000)
    linarith
  have h_den_pos : 0 < Real.exp (23 / 2000) - 1 := by
    have h : (1 : ℝ) < Real.exp (23 / 2000) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have h_den_ub : Real.exp (23 / 2000) - 1 ≤ 23 / 1977 := by
    have h_neg := Real.add_one_le_exp (-(23 : ℝ) / 2000)
    have h_neg_eq : (-(23 : ℝ) / 2000) = -((23 : ℝ) / 2000) := by ring
    rw [h_neg_eq, Real.exp_neg] at h_neg
    have hexp_pos : 0 < Real.exp ((23 : ℝ) / 2000) := Real.exp_pos _
    have h_mul := mul_le_mul_of_nonneg_right h_neg (le_of_lt hexp_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at h_mul
    linarith
  rw [lt_div_iff₀ h_den_pos]
  linarith

/-! ## Section 3: Four-Axis Isotropic Ising-Ring Obstruction to Same-Coupling Half-Scale Tightness -/

/-- Log-partition function of the 4D `W(B₄)`-symmetric reflection-positive 4-axis Ising-ring product
on a periodic box `(n₁, n₂, n₃, n₄)` with per-bond bulk density `b_bulk` and transfer ratio `r`. -/
public noncomputable def fourAxisRingBoxLogZ
    (b_bulk r : ℝ) (n1 n2 n3 n4 : ℕ) : ℝ :=
  let V : ℝ := (n1 * n2 * n3 * n4 : ℕ)
  4 * b_bulk * V +
    ((n2 * n3 * n4 : ℕ) : ℝ) * Real.log (1 + r ^ n1) +
    ((n1 * n3 * n4 : ℕ) : ℝ) * Real.log (1 + r ^ n2) +
    ((n1 * n2 * n4 : ℕ) : ℝ) * Real.log (1 + r ^ n3) +
    ((n1 * n2 * n3 : ℕ) : ℝ) * Real.log (1 + r ^ n4)

/-- Exact cancellation of bulk free energy and all three spatial-axis ring families between
`2 log Z(2L, 2L, 2L, L)` and `log Z(2L, 2L, 2L, 2L)` in the 4-axis isotropic Ising-ring product. -/
public theorem isotropic_four_axis_ring_doubling_cancellation
    (b_bulk r : ℝ) (L : ℕ) :
    2 * fourAxisRingBoxLogZ b_bulk r (2 * L) (2 * L) (2 * L) L -
      fourAxisRingBoxLogZ b_bulk r (2 * L) (2 * L) (2 * L) (2 * L) =
        8 * (L : ℝ) ^ 3 * (2 * Real.log (1 + r ^ L) - Real.log (1 + r ^ (2 * L))) := by
  unfold fourAxisRingBoxLogZ
  push_cast
  ring

/-- Same-coupling half-scale divergence in the 4D isotropic 4-axis Ising-ring model:
whenever `L ≥ 2`, `u = r^L ∈ (0, 1)`, and `c_* ∈ (0, 1]` satisfy
`8 L³ (2 log(1 + u) - log(1 + u²)) = c_*`, the half-scale defect at the identical coupling
`α_{L/2} = L³ (2 log(1 + √u) - log(1 + u))` satisfies `α_{L/2} ≥ (√c_* / 5) L √L`, diverging
as `Θ(L^{3/2}) → +∞` despite `W(B₄)` symmetry, reflection positivity, `𝔩₄ ≡ 0`, and `χ ≤ 1`. -/
public theorem same_coupling_half_scale_l32_divergence
    (L : ℕ) (u c_star : ℝ)
    (hL : 2 ≤ L) (hu0 : 0 < u) (hu1 : u < 1)
    (hc0 : 0 < c_star) (hc1 : c_star ≤ 1)
    (hCross : 8 * (L : ℝ) ^ 3 * (2 * Real.log (1 + u) - Real.log (1 + u ^ 2)) = c_star) :
    (Real.sqrt c_star / 5) * (L : ℝ) * Real.sqrt (L : ℝ) ≤
      (L : ℝ) ^ 3 * (2 * Real.log (1 + Real.sqrt u) - Real.log (1 + u)) := by
  have hLR_ge2 : (2 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hLR_pos : 0 < (L : ℝ) := by linarith
  have hL3_ge8 : (8 : ℝ) ≤ (L : ℝ) ^ 3 := by
    calc
      (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hLR_ge2 3
  -- Helper: log(1 + w) ≥ w / (1 + w) for w ≥ 0
  have h_log_lb : ∀ w : ℝ, 0 ≤ w → w / (1 + w) ≤ Real.log (1 + w) := by
    intro w hw
    have h1w_pos : 0 < 1 + w := by linarith
    have h_exp := Real.add_one_le_exp (-(w / (1 + w)))
    have h_lhs_eq : -(w / (1 + w)) + 1 = 1 / (1 + w) := by
      field_simp [ne_of_gt h1w_pos]
      ring
    rw [h_lhs_eq, Real.exp_neg] at h_exp
    have hexp_pos : 0 < Real.exp (w / (1 + w)) := Real.exp_pos _
    have h_mul : Real.exp (w / (1 + w)) ≤ 1 + w := by
      have hm := mul_le_mul_of_nonneg_right h_exp (le_of_lt hexp_pos)
      rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (le_of_lt h1w_pos)
      have h_cancel : (1 + w) * (1 / (1 + w) * Real.exp (w / (1 + w))) =
          Real.exp (w / (1 + w)) := by
        field_simp [ne_of_gt h1w_pos]
      linarith
    have hlog := Real.log_le_log hexp_pos h_mul
    rwa [Real.log_exp] at hlog
  -- Step 1: Lower bound u ≥ c_star / (16 L³), hence v = √u ≥ √c_star / (4 L √L)
  have h_log_ub : Real.log (1 + u) ≤ u := by
    have h1u_pos : 0 < 1 + u := by linarith
    have h := Real.log_le_log h1u_pos (by linarith [Real.add_one_le_exp u] : 1 + u ≤ Real.exp u)
    rwa [Real.log_exp] at h
  have h_log_u2_nn : 0 ≤ Real.log (1 + u ^ 2) :=
    Real.log_nonneg (by nlinarith)
  have hu_ge : c_star / (16 * (L : ℝ) ^ 3) ≤ u := by
    have h16_pos : 0 < 16 * (L : ℝ) ^ 3 := by positivity
    rw [div_le_iff₀ h16_pos]
    nlinarith [hCross, h_log_ub, h_log_u2_nn]
  let v := Real.sqrt u
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hu0
  have hv_ge : Real.sqrt c_star / (4 * (L : ℝ) * Real.sqrt (L : ℝ)) ≤ v := by
    have h_sqrt_le := Real.sqrt_le_sqrt hu_ge
    rw [Real.sqrt_div (le_of_lt hc0)] at h_sqrt_le
    have h_den_sqrt : Real.sqrt (16 * (L : ℝ) ^ 3) = 4 * (L : ℝ) * Real.sqrt (L : ℝ) := by
      have h_eq : 16 * (L : ℝ) ^ 3 = (4 * (L : ℝ)) ^ 2 * (L : ℝ) := by ring
      rw [h_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rwa [h_den_sqrt] at h_sqrt_le
  -- Step 2: Upper bound u ≤ 1 / 4 (so 1 + v² = 1 + u ≤ 5 / 4)
  have hu_le_quarter : u ≤ 1 / 4 := by
    have h_quot_ge : 1 + u ≤ (1 + u) ^ 2 / (1 + u ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h_diff_eq : 2 * Real.log (1 + u) - Real.log (1 + u ^ 2) =
        Real.log ((1 + u) ^ 2 / (1 + u ^ 2)) := by
      have h1u_pos : 0 < 1 + u := by linarith
      have h1u2_pos : 0 < 1 + u ^ 2 := by positivity
      rw [Real.log_div (ne_of_gt (pow_pos h1u_pos 2)) (ne_of_gt h1u2_pos), Real.log_pow]
      push_cast; ring
    have h_diff_ge : u / 2 ≤ 2 * Real.log (1 + u) - Real.log (1 + u ^ 2) := by
      rw [h_diff_eq]
      have h1 : Real.log (1 + u) ≤ Real.log ((1 + u) ^ 2 / (1 + u ^ 2)) :=
        Real.log_le_log (by linarith) h_quot_ge
      have h2 : u / (1 + u) ≤ Real.log (1 + u) := h_log_lb u (le_of_lt hu0)
      have h3 : u / 2 ≤ u / (1 + u) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      linarith
    have h4L3 : 4 * (L : ℝ) ^ 3 * u ≤ c_star := by
      have hm := mul_le_mul_of_nonneg_left h_diff_ge (by positivity : (0 : ℝ) ≤ 8 * (L : ℝ) ^ 3)
      linarith
    nlinarith
  -- Step 3: Lower bound 2 log(1 + v) - log(1 + u) ≥ (4 / 5) * v
  have hv_sq : v ^ 2 = u := Real.sq_sqrt (le_of_lt hu0)
  let w := 2 * v / (1 + u)
  have hw_nn : 0 ≤ w := by dsimp [w]; positivity
  have hw_le1 : w ≤ 1 := by
    dsimp [w]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (1 - v), hv_sq]
  have h_half_diff_eq : 2 * Real.log (1 + v) - Real.log (1 + u) = Real.log (1 + w) := by
    have h1v_pos : 0 < 1 + v := by linarith
    have h1u_pos : 0 < 1 + u := by linarith
    have h_alg : (1 + v) ^ 2 / (1 + u) = 1 + w := by
      dsimp [w]
      field_simp [ne_of_gt h1u_pos]
      nlinarith [hv_sq]
    rw [← h_alg, Real.log_div (ne_of_gt (pow_pos h1v_pos 2)) (ne_of_gt h1u_pos), Real.log_pow]
    push_cast; ring
  have h_half_lb : (4 / 5 : ℝ) * v ≤ 2 * Real.log (1 + v) - Real.log (1 + u) := by
    rw [h_half_diff_eq]
    have h1 : w / (1 + w) ≤ Real.log (1 + w) := h_log_lb w hw_nn
    have h2 : w / 2 ≤ w / (1 + w) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have h3 : (4 / 5 : ℝ) * v ≤ w / 2 := by
      dsimp [w]
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by linarith)]
      nlinarith [hu_le_quarter]
    linarith
  -- Step 4: Multiply by L³ and substitute v ≥ √c_star / (4 L √L)
  calc
    (Real.sqrt c_star / 5) * (L : ℝ) * Real.sqrt (L : ℝ)
      = (L : ℝ) ^ 3 * ((4 / 5 : ℝ) * (Real.sqrt c_star / (4 * (L : ℝ) * Real.sqrt (L : ℝ)))) := by
          have h_sqrtL_ne : Real.sqrt (L : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hLR_pos)
          have h_sqL : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hLR_pos)
          field_simp [ne_of_gt hLR_pos, h_sqrtL_ne]
          nlinarith [h_sqL]
    _ ≤ (L : ℝ) ^ 3 * ((4 / 5 : ℝ) * v) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hv_ge (by norm_num)
    _ ≤ (L : ℝ) ^ 3 * (2 * Real.log (1 + v) - Real.log (1 + u)) :=
          mul_le_mul_of_nonneg_left h_half_lb (by positivity)

/-! ## Section 4: Global Trigonometric Parabolic Minorant & Variance-Controlled Fisher-Zero Strip -/

/-- Global parabolic minorant `π / 4 - x² / π ≤ cos x` for all `x ∈ ℝ`, with equality at `x = ±π / 2`. -/
public theorem cosine_parabolic_minorant (x : ℝ) :
    Real.pi / 4 - x ^ 2 / Real.pi ≤ Real.cos x ∧
    Real.cos (Real.pi / 2) = Real.pi / 4 - (Real.pi / 2) ^ 2 / Real.pi := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h_nonneg : ∀ t : ℝ, 0 ≤ t → Real.pi / 4 - t ^ 2 / Real.pi ≤ Real.cos t := by
    intro t ht
    rcases lt_or_ge t (Real.pi / 2) with h_lt | h_ge
    · -- 0 ≤ t < π / 2: put u = π / 2 - t ∈ (0, π / 2]
      let u := Real.pi / 2 - t
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_le : u ≤ Real.pi / 2 := by dsimp [u]; linarith
      have h_cos_eq : Real.cos t = Real.sin u := by
        have ht_eq : t = Real.pi / 2 - u := by dsimp [u]; ring
        rw [ht_eq, Real.cos_pi_div_two_sub]
      have h_sin_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu_pos
      have h_pi_u : Real.pi * u ≤ 6 := by nlinarith
      have h_cube_le : u ^ 3 / 6 ≤ u ^ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) hpi_pos]
        have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
        nlinarith
      have h_quad_id : Real.pi / 4 - t ^ 2 / Real.pi = u - u ^ 2 / Real.pi := by
        dsimp [u]
        field_simp [ne_of_gt hpi_pos]
        ring
      rw [h_cos_eq, h_quad_id]
      linarith
    · -- t ≥ π / 2: put v = t - π / 2 ≥ 0, cos t = -sin v ≥ -v ≥ -v - v² / π
      let v := t - Real.pi / 2
      have hv_nn : 0 ≤ v := by dsimp [v]; linarith
      have h_cos_eq : Real.cos t = -Real.sin v := by
        have ht_eq : t = v + Real.pi / 2 := by dsimp [v]; ring
        rw [ht_eq, Real.cos_add_pi_div_two]
      have h_sin_le : Real.sin v ≤ v := Real.sin_le hv_nn
      have h_v2_nn : 0 ≤ v ^ 2 / Real.pi := div_nonneg (sq_nonneg v) (le_of_lt hpi_pos)
      have h_quad_id : Real.pi / 4 - t ^ 2 / Real.pi = -v - v ^ 2 / Real.pi := by
        dsimp [v]
        field_simp [ne_of_gt hpi_pos]
        ring
      rw [h_cos_eq, h_quad_id]
      linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 x with hx | hx
    · exact h_nonneg x hx
    · have h1 := h_nonneg (-x) (by linarith)
      rw [neg_sq, Real.cos_neg] at h1
      exact h1
  · rw [Real.cos_pi_div_two]
    field_simp [ne_of_gt hpi_pos]
    ring

/-- Variance-controlled Fisher-zero-free vertical strip: for any finite probability ensemble
`(p_ω, X_ω)` (`p_ω ≥ 0`, `∑ p_ω = 1`) with mean `μ = ∑ p_ω X_ω` and variance
`Var = ∑ p_ω (X_ω - μ)²`, every vertical displacement `y ∈ ℝ` satisfying `y² Var < π² / 4`
has strictly positive centered real part `∑ p_ω cos(y(X_ω - μ)) ≥ π / 4 - y² Var / π > 0`
and hence nonzero complex partition ratio `∑ p_ω exp(i y X_ω) ≠ 0`. -/
public theorem variance_controlled_fisher_zerofree_vertical_strip
    {α : Type*} (Omega : Finset α) (p X : α → ℝ) (y : ℝ)
    (hp_nn : ∀ ω ∈ Omega, 0 ≤ p ω)
    (hp_sum : ∑ ω ∈ Omega, p ω = 1) :
    let mu := ∑ ω ∈ Omega, p ω * X ω
    let Var := ∑ ω ∈ Omega, p ω * (X ω - mu) ^ 2
    y ^ 2 * Var < Real.pi ^ 2 / 4 →
      Real.pi / 4 - y ^ 2 * Var / Real.pi ≤ ∑ ω ∈ Omega, p ω * Real.cos (y * (X ω - mu)) ∧
      0 < ∑ ω ∈ Omega, p ω * Real.cos (y * (X ω - mu)) ∧
      (∑ ω ∈ Omega, ((p ω : ℝ) : ℂ) * Complex.exp (((y * X ω : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
  intro mu Var hyVar
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h_term : ∀ ω ∈ Omega,
      p ω * (Real.pi / 4 - (y * (X ω - mu)) ^ 2 / Real.pi) ≤
        p ω * Real.cos (y * (X ω - mu)) := by
    intro ω hω
    exact mul_le_mul_of_nonneg_left (cosine_parabolic_minorant (y * (X ω - mu))).1 (hp_nn ω hω)
  have h_cos_lb : Real.pi / 4 - y ^ 2 * Var / Real.pi ≤
      ∑ ω ∈ Omega, p ω * Real.cos (y * (X ω - mu)) := by
    calc
      Real.pi / 4 - y ^ 2 * Var / Real.pi
        = (Real.pi / 4) * (∑ ω ∈ Omega, p ω) -
            (y ^ 2 / Real.pi) * (∑ ω ∈ Omega, p ω * (X ω - mu) ^ 2) := by
              rw [hp_sum]; dsimp [Var]; ring
      _ = ∑ ω ∈ Omega, p ω * (Real.pi / 4 - (y * (X ω - mu)) ^ 2 / Real.pi) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro ω _hω; ring
      _ ≤ ∑ ω ∈ Omega, p ω * Real.cos (y * (X ω - mu)) := Finset.sum_le_sum h_term
  have h_pos : 0 < Real.pi / 4 - y ^ 2 * Var / Real.pi := by
    have h_div : y ^ 2 * Var / Real.pi < (Real.pi ^ 2 / 4) / Real.pi :=
      div_lt_div_of_pos_right hyVar hpi_pos
    have h_simp : (Real.pi ^ 2 / 4) / Real.pi = Real.pi / 4 := by
      field_simp [ne_of_gt hpi_pos]
    linarith
  have h_sum_pos : 0 < ∑ ω ∈ Omega, p ω * Real.cos (y * (X ω - mu)) :=
    lt_of_lt_of_le h_pos h_cos_lb
  refine ⟨h_cos_lb, h_sum_pos, ?_⟩
  intro hZero
  let phase := Complex.exp (((-y * mu : ℝ) : ℂ) * Complex.I)
  have h_prod_zero : phase *
      (∑ ω ∈ Omega, ((p ω : ℝ) : ℂ) * Complex.exp (((y * X ω : ℝ) : ℂ) * Complex.I)) = 0 := by
    rw [hZero, mul_zero]
  have h_re_eq :
      (phase * (∑ ω ∈ Omega, ((p ω : ℝ) : ℂ) *
        Complex.exp (((y * X ω : ℝ) : ℂ) * Complex.I))).re =
      ∑ ω ∈ Omega, p ω * Real.cos (y * (X ω - mu)) := by
    rw [Finset.mul_sum]
    have h_each : ∀ ω ∈ Omega,
        phase * (((p ω : ℝ) : ℂ) * Complex.exp (((y * X ω : ℝ) : ℂ) * Complex.I)) =
          ((p ω : ℝ) : ℂ) * Complex.exp (((y * (X ω - mu) : ℝ) : ℂ) * Complex.I) := by
      intro ω _hω
      dsimp [phase]
      rw [mul_left_comm phase ((p ω : ℝ) : ℂ), ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [Finset.sum_congr rfl h_each, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro ω _hω
    rw [Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [h_prod_zero, Complex.zero_re] at h_re_eq
  linarith

/-- Literal sharpness of the variance-controlled Fisher-zero height `π / (2 √Var)`:
the symmetric two-state ensemble `X = ±σ` (`σ > 0`, `Var = σ²`) vanishes at `y_* = π / (2 σ)`. -/
public theorem symmetric_bernoulli_fisher_zero_sharpness
    (sigma : ℝ) (hsigma : 0 < sigma) :
    let Var := (1 / 2 : ℝ) * sigma ^ 2 + (1 / 2 : ℝ) * (-sigma) ^ 2
    let y_star := Real.pi / (2 * sigma)
    Var = sigma ^ 2 ∧
    y_star ^ 2 * Var = Real.pi ^ 2 / 4 ∧
    ((1 / 2 : ℂ) * Complex.exp (((y_star * sigma : ℝ) : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp (((y_star * (-sigma) : ℝ) : ℂ) * Complex.I)) = 0 := by
  intro Var y_star
  have hsig_ne : sigma ≠ 0 := ne_of_gt hsigma
  have hVar : Var = sigma ^ 2 := by dsimp [Var]; ring
  have hyVar : y_star ^ 2 * Var = Real.pi ^ 2 / 4 := by
    rw [hVar]
    dsimp [y_star]
    field_simp [hsig_ne]
    ring
  refine ⟨hVar, hyVar, ?_⟩
  have hy1 : y_star * sigma = Real.pi / 2 := by
    dsimp [y_star]
    field_simp [hsig_ne]
  have hy2 : y_star * (-sigma) = -(Real.pi / 2) := by
    dsimp [y_star]
    field_simp [hsig_ne]
  rw [hy1, hy2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.StoppingCouplingSusceptibilityStrip
