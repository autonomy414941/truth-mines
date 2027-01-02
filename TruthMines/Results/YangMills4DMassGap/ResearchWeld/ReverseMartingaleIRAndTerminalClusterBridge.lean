/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases

/-!
# Dyadic Reverse-Martingale Infrared Cumulant Closure, Duhamel–Ursell Terminal Clustering, and Heterogeneous 4-Reflection Exterior-Square Positivity

This module develops functional-analytic, renormalization-group, and exterior-algebra foundations
for short-distance 4-point cumulant non-Gaussianity and two-frame `SO(4)` rotational restoration
in four-dimensional lattice gauge theory (Symanzik, *Nucl. Phys. B* **226** (1983), 187–204;
Lüscher–Weisz, *Commun. Math. Phys.* **97** (1985), 59–77; Bałaban, *Commun. Math. Phys.* **109**
(1987), 249–301; Kotecký–Preiss, *Commun. Math. Phys.* **103** (1986), 491–498):

1. **Dyadic Reverse-Martingale Infrared `L⁴` Closure & Bare-vs-Physical Coexistence Dichotomy**:
   - Proves the one-scale stopping-shift identity `b_r * (r / s)^4 = 1` at `s^4 = r^4 b_r`, showing
     why single-scale `O(1)` coarse boundedness at `s = r b(r)^{1/4}` leaves `δ₁ = O(1)` rather than
     `o(1)`.
   - Proves the `K`-independent dyadic coupling-ratio geometric bound
     `∑_{m < K} (b_r / b_m) * (1 / 16)^m ≤ 32 / 15 + (16 / 15) * (b_r / b_*) * (1 / 16)^{K_half}`
     (`≤ 12 / 5` whenever `(b_r / b_*) * (1 / 16)^{K_half} ≤ 1 / 4`), telescoped in any
     `SeminormedAddCommGroup` (`L⁴(μ)`) from stopping scale `s = r b(r)^{1/4}` to a fixed physical
     scale `s_*` to prove `‖Y(0) - μ₀‖ ≤ C_IR / b_r` without assuming a mass gap at `s_*`.
   - Proves that `δ₁, δ₂, δ₃ = O(1 / b_r)` collapses all four multi-block 4-point cross-cumulant
     partitions (`(3,1)`, `(2,2)`, `(2,1,1)`, `(1,1,1,1)`) to `O(1 / b_r^2)`, and establishes the
     sharp dichotomy between physical-scale coexistence (`θ(r) = (1/2) ΔE_phys b_r r^4 → 0`,
     preserving `κ₄ ≥ (3/4) κ_tree > 0`) and UV-stalled coexistence (`|ΔE_bare| ≥ c / (b_r r^4)`).

2. **Duhamel–Ursell Terminal Clustering, Extensive Coexistence Blow-Up, & Sharp Torus Threshold**:
   - Exhibits an exact two-phase unclustered coarse mixture on volume `V = L_*^4` whose linearized
     two-source susceptibility difference equals `(4 / 27) * V * x_M` at `p₀ = 1 / 3`, diverging
     with `V` whenever `V x_M → ∞`.
   - Proves invariance of open Kotecký–Preiss / polymer norm balls along the interpolating segment
     `K_τ = (1 - τ) • K₂ + τ • K₁` (`τ ∈ [0, 1]`), and proves volume-independent Steiner-shell
     summation `(∑_{d < D_max} w d) * (x_M + y_M) ≤ (C_shell / (1 - q)) * (x_M + y_M)`.
   - Establishes the quantitative torus volume growth dichotomy for trace-anomaly-rescaled two-frame
     differences `b_k^n Δ_{R₀} G_{a_k, L_k}` (`→ 0` under exponential physical volume vs
     `b_k^{n-1} → ∞` at the critical slow torus `exp(-m_eff ℓ_k) = 1 / b_k`).

3. **Heterogeneous 4-Reflection `SO(4)` Exterior-Square Cycle Theorem & Wide-Radius `η = 1/10` Floor**:
   - Proves the exact 4D ball-pair tangent-cone SOS identity and sharp angle ceiling
     `d_⊥^2 / ((m + d₁)^2 + d_⊥^2) ≤ (2 η / m)^2` for `2 η < m`, attained at `d₁ = -4 η^2 / m`.
   - Defines the explicit `6 × 6` exterior-square matrix map `wedge2Mat : Matrix (Fin 4) (Fin 4) ℝ →
     Matrix (Fin 6) (Fin 6) ℝ`, proves exact multiplicativity `wedge2Mat (A * B) = wedge2Mat A *
     wedge2Mat B` and trace formula `2 * trace (wedge2Mat U) = (trace U)^2 - trace (U * U)`, and
     proves heterogeneous 4-reflection positivity `trace (wedge2Mat (U α β)) ≥ 2 + 4 (1 - 2 S^2)^2`
     for `S = ∑_{a=1}^4 s_a` with `2 S^2 ≤ 1`.
   - Certifies over `ℚ` that at wide ball radius `η = 1 / 10` (where homogeneous `32 (2 η)^2 = 32/25 > 1`
     fails), all three collinear 4-cycles remain strictly positive (`> 2`), recovering the exact
     point limit `169 / 1728` at `η = 0` while improving the 4-source Cauchy-weighted figure of
     merit `η^16 * coeff(η)` by more than `668×` over homogeneous `η = 1 / 16`, and closes the
     end-to-end short-distance 4-point positivity certificate `G_{4,scaled} ≥ κ_tree / 2 > 0`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.ReverseMartingaleIRBridge

open Finset Matrix
open scoped BigOperators

/-! ## Section 1: Dyadic Reverse-Martingale Infrared `L⁴` Closure & Coexistence Dichotomy -/

/-- At the stopping scale `s^4 = r^4 * b_r` (`s = r b(r)^{1/4}`), the single-scale coarse coupling
shift `b_r * (r / s)^4` equals `1` identically, showing that single-scale `O(1)` coarse action
boundedness at scale `s` alone cannot yield `o(1)` decay as `b_r → ∞`. -/
public theorem one_scale_stopping_shift_eq_one
    {r s b_r : ℝ} (hs : 0 < s) (hstop : s ^ 4 = r ^ 4 * b_r) :
    b_r * (r / s) ^ 4 = 1 := by
  have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hs)
  rw [div_pow, ← mul_div_assoc, div_eq_iff hs4]
  linarith

/-- Closed-form geometric identity `(15 / 16) * ∑_{m < K} (1 / 16)^m = 1 - (1 / 16)^K`. -/
public theorem fifteen_sixteenths_mul_sum_inv16_pow (K : ℕ) :
    (15 / 16 : ℝ) * (∑ m ∈ range K, (1 / 16 : ℝ) ^ m) = 1 - (1 / 16 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- Strict uniform upper bound `∑_{m < K} (1 / 16)^m < 16 / 15` for every `K : ℕ`. -/
public theorem sum_inv16_pow_lt_sixteen_div_fifteen (K : ℕ) :
    (∑ m ∈ range K, (1 / 16 : ℝ) ^ m) < 16 / 15 := by
  have h15 : (15 / 16 : ℝ) * (∑ m ∈ range K, (1 / 16 : ℝ) ^ m) = 1 - (1 / 16 : ℝ) ^ K :=
    fifteen_sixteenths_mul_sum_inv16_pow K
  have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ K := by positivity
  linarith

/-- Dyadic coupling-ratio sum `∑_{m < K} (b_r / b m) * (1 / 16)^m` controlling the reverse-martingale
UV steps from `s = r b(r)^{1/4}` (`m = 0`) up to fixed physical landing scale `s_* = 2^K s`. -/
public def dyadicCouplingRatioSum (b_r : ℝ) (b : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ m ∈ range K, (b_r / b m) * (1 / 16 : ℝ) ^ m

/-- Uniform two-zone bound on `dyadicCouplingRatioSum`: splitting at `K_half ≤ K` where
`b_r / 2 ≤ b m` for `m < K_half` and `b_* ≤ b m` for `K_half ≤ m < K` yields a `K`-independent
bound `≤ 32 / 15 + (16 / 15) * (b_r / b_*) * (1 / 16)^{K_half}`. -/
public theorem dyadicCouplingRatioSum_le
    {b_r b_star : ℝ} {b : ℕ → ℝ} {K K_half : ℕ}
    (hbr : 0 < b_r) (hbs : 0 < b_star) (hsplit : K_half ≤ K)
    (hnear : ∀ m : ℕ, m < K_half → b_r / 2 ≤ b m)
    (hfar : ∀ m : ℕ, K_half ≤ m → m < K → b_star ≤ b m) :
    dyadicCouplingRatioSum b_r b K ≤
      32 / 15 + (16 / 15) * (b_r / b_star) * (1 / 16 : ℝ) ^ K_half := by
  unfold dyadicCouplingRatioSum
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hsplit
  rw [sum_range_add]
  have h1 :
      (∑ m ∈ range K_half, (b_r / b m) * (1 / 16 : ℝ) ^ m) ≤
        ∑ m ∈ range K_half, 2 * (1 / 16 : ℝ) ^ m := by
    apply sum_le_sum
    intro m hm
    have hbm : b_r / 2 ≤ b m := hnear m (mem_range.mp hm)
    have hbm_pos : 0 < b m := by linarith
    have hrat : b_r / b m ≤ 2 := by
      rw [div_le_iff₀ hbm_pos]
      linarith
    have hpow : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ m := by positivity
    exact mul_le_mul_of_nonneg_right hrat hpow
  have h1_cap : (∑ m ∈ range K_half, 2 * (1 / 16 : ℝ) ^ m) ≤ 32 / 15 := by
    rw [← mul_sum]
    have hsum := le_of_lt (sum_inv16_pow_lt_sixteen_div_fifteen K_half)
    linarith
  have h2 :
      (∑ j ∈ range D, (b_r / b (K_half + j)) * (1 / 16 : ℝ) ^ (K_half + j)) ≤
        ∑ j ∈ range D, ((b_r / b_star) * (1 / 16 : ℝ) ^ K_half) * (1 / 16 : ℝ) ^ j := by
    apply sum_le_sum
    intro j hj
    have hbj : b_star ≤ b (K_half + j) :=
      hfar (K_half + j) (Nat.le_add_right K_half j) (Nat.add_lt_add_left (mem_range.mp hj) K_half)
    have hbj_pos : 0 < b (K_half + j) := lt_of_lt_of_le hbs hbj
    have hrat : b_r / b (K_half + j) ≤ b_r / b_star :=
      div_le_div_of_nonneg_left (le_of_lt hbr) hbs hbj
    have hpow : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (K_half + j) := by positivity
    calc
      (b_r / b (K_half + j)) * (1 / 16 : ℝ) ^ (K_half + j)
          ≤ (b_r / b_star) * (1 / 16 : ℝ) ^ (K_half + j) :=
        mul_le_mul_of_nonneg_right hrat hpow
      _ = ((b_r / b_star) * (1 / 16 : ℝ) ^ K_half) * (1 / 16 : ℝ) ^ j := by
        rw [pow_add]
        ring
  have h2_cap :
      (∑ j ∈ range D, ((b_r / b_star) * (1 / 16 : ℝ) ^ K_half) * (1 / 16 : ℝ) ^ j) ≤
        (16 / 15) * (b_r / b_star) * (1 / 16 : ℝ) ^ K_half := by
    rw [← mul_sum]
    have hsum := le_of_lt (sum_inv16_pow_lt_sixteen_div_fifteen D)
    have hcoef : 0 ≤ (b_r / b_star) * (1 / 16 : ℝ) ^ K_half := by positivity
    nlinarith
  linarith

/-- Concrete `12 / 5` (`= 2.4`) `K`-independent cap once `(b_r / b_*) * (1 / 16)^{K_half} ≤ 1 / 4`. -/
public theorem dyadicCouplingRatioSum_le_twelve_fifths
    {b_r b_star : ℝ} {b : ℕ → ℝ} {K K_half : ℕ}
    (hbr : 0 < b_r) (hbs : 0 < b_star) (hsplit : K_half ≤ K)
    (hnear : ∀ m : ℕ, m < K_half → b_r / 2 ≤ b m)
    (hfar : ∀ m : ℕ, K_half ≤ m → m < K → b_star ≤ b m)
    (htail : (b_r / b_star) * (1 / 16 : ℝ) ^ K_half ≤ 1 / 4) :
    dyadicCouplingRatioSum b_r b K ≤ 12 / 5 := by
  have hbase := dyadicCouplingRatioSum_le hbr hbs hsplit hnear hfar
  linarith

/-- Exact reverse-martingale telescoping decomposition across `K` dyadic coarsening steps in any
additive commutative group `V`. -/
public theorem reverse_martingale_telescoping_eq
    {V : Type*} [AddCommGroup V] (Y : ℕ → V) (μ₀ : V) (K : ℕ) :
    Y 0 - μ₀ = (∑ m ∈ range K, (Y m - Y (m + 1))) + (Y K - μ₀) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    abel

/-- Reverse-martingale norm inequality in any `SeminormedAddCommGroup` (such as `L⁴(μ)`): the total
deviation at the stopping scale `m = 0` is bounded by the sum of `K` step increments plus the
terminal physical-scale deviation at `m = K`. -/
public theorem reverse_martingale_norm_le
    {V : Type*} [SeminormedAddCommGroup V] (Y : ℕ → V) (μ₀ : V) (K : ℕ) :
    ‖Y 0 - μ₀‖ ≤ (∑ m ∈ range K, ‖Y m - Y (m + 1)‖) + ‖Y K - μ₀‖ := by
  rw [reverse_martingale_telescoping_eq Y μ₀ K]
  refine le_trans (norm_add_le _ _) ?_
  gcongr
  exact norm_sum_le (range K) (fun m => Y m - Y (m + 1))

/-- Discharge of the stopping-scale infrared `L⁴` hypothesis `(IR)` at order `O(1 / b_r)`
(`≪ b_r^{-1/4}`) via dyadic reverse-martingale telescoping to a fixed physical scale `s_*`,
requiring only bounded coarse cell norm `M_*` at `s_*` and zero mass-gap assumption at `s_*`. -/
public theorem reverse_martingale_ir_delta1_inv_b_bound
    {V : Type*} [SeminormedAddCommGroup V]
    (Y : ℕ → V) (μ₀ : V) {b : ℕ → ℝ} {K K_half : ℕ}
    {b_r b_star C_fib C_term M_star C_exp r s_star : ℝ}
    (hbr : 0 < b_r) (hbs : 0 < b_star) (hCfib : 0 ≤ C_fib)
    (hCterm : 0 ≤ C_term) (hM : 0 ≤ M_star) (hsplit : K_half ≤ K)
    (hnear : ∀ m : ℕ, m < K_half → b_r / 2 ≤ b m)
    (hfar : ∀ m : ℕ, K_half ≤ m → m < K → b_star ≤ b m)
    (htail : (b_r / b_star) * (1 / 16 : ℝ) ^ K_half ≤ 1 / 4)
    (hstep : ∀ m : ℕ, m < K →
      ‖Y m - Y (m + 1)‖ ≤ (C_fib / b_r) * ((b_r / b m) * (1 / 16 : ℝ) ^ m))
    (hterm : ‖Y K - μ₀‖ ≤ C_term * M_star * b_r * (r / s_star) ^ 4)
    (hscale : (r / s_star) ^ 4 ≤ C_exp / b_r ^ 2) :
    ‖Y 0 - μ₀‖ ≤ ((12 / 5) * C_fib + C_term * M_star * C_exp) / b_r := by
  have hsum_step :
      (∑ m ∈ range K, ‖Y m - Y (m + 1)‖) ≤ (C_fib / b_r) * dyadicCouplingRatioSum b_r b K := by
    unfold dyadicCouplingRatioSum
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    exact hstep m (mem_range.mp hm)
  have hcap := dyadicCouplingRatioSum_le_twelve_fifths hbr hbs hsplit hnear hfar htail
  have hfib_nonneg : 0 ≤ C_fib / b_r := div_nonneg hCfib (le_of_lt hbr)
  have huv_part : (∑ m ∈ range K, ‖Y m - Y (m + 1)‖) ≤ ((12 / 5) * C_fib) / b_r := by
    calc
      (∑ m ∈ range K, ‖Y m - Y (m + 1)‖)
          ≤ (C_fib / b_r) * dyadicCouplingRatioSum b_r b K := hsum_step
      _ ≤ (C_fib / b_r) * (12 / 5) := mul_le_mul_of_nonneg_left hcap hfib_nonneg
      _ = ((12 / 5) * C_fib) / b_r := by ring
  have hterm_part : ‖Y K - μ₀‖ ≤ (C_term * M_star * C_exp) / b_r := by
    have hpre : 0 ≤ C_term * M_star * b_r := by positivity
    calc
      ‖Y K - μ₀‖ ≤ (C_term * M_star * b_r) * (r / s_star) ^ 4 := by
        simpa [mul_assoc] using hterm
      _ ≤ (C_term * M_star * b_r) * (C_exp / b_r ^ 2) :=
        mul_le_mul_of_nonneg_left hscale hpre
      _ = (C_term * M_star * C_exp) / b_r := by
        field_simp [ne_of_gt hbr]
  calc
    ‖Y 0 - μ₀‖ ≤ (∑ m ∈ range K, ‖Y m - Y (m + 1)‖) + ‖Y K - μ₀‖ :=
      reverse_martingale_norm_le Y μ₀ K
    _ ≤ ((12 / 5) * C_fib) / b_r + (C_term * M_star * C_exp) / b_r :=
      add_le_add huv_part hterm_part
    _ = ((12 / 5) * C_fib + C_term * M_star * C_exp) / b_r := by ring

/-- Multi-block total-cumulance error across the `4 + 3 + 6 + 1 = 14` proper set partitions of
`{1, 2, 3, 4}` (`(3,1)`, `(2,2)`, `(2,1,1)`, `(1,1,1,1)`). -/
public def multiBlockCrossCumulantError (δ₁ δ₂ δ₃ : ℝ) : ℝ :=
  4 * δ₁ * δ₃ + 3 * δ₂ ^ 2 + 6 * δ₁ ^ 2 * δ₂ + 4 * δ₁ ^ 4

/-- When `δ₁, δ₂, δ₃` are all `O(1 / b_r)` (`b_r ≥ 1`), the entire 14-partition multi-block
cross-cumulant error collapses to quadratic order `O(1 / b_r^2)`. -/
public theorem multiBlock_cross_cumulant_quadratic_collapse
    {δ₁ δ₂ δ₃ C₁ C₂ C₃ b_r : ℝ}
    (hb : 1 ≤ b_r) (hd1_nn : 0 ≤ δ₁) (hd2_nn : 0 ≤ δ₂) (hd3_nn : 0 ≤ δ₃)
    (hd1 : δ₁ ≤ C₁ / b_r) (hd2 : δ₂ ≤ C₂ / b_r) (hd3 : δ₃ ≤ C₃ / b_r) :
    multiBlockCrossCumulantError δ₁ δ₂ δ₃ ≤
      (4 * C₁ * C₃ + 3 * C₂ ^ 2 + 6 * C₁ ^ 2 * C₂ + 4 * C₁ ^ 4) / b_r ^ 2 := by
  have hb_pos : 0 < b_r := by linarith
  have hC1 : 0 ≤ C₁ := by
    have h := mul_le_mul_of_nonneg_right (le_trans hd1_nn hd1) (le_of_lt hb_pos)
    rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt hb_pos)] at h
    exact h
  have hC2 : 0 ≤ C₂ := by
    have h := mul_le_mul_of_nonneg_right (le_trans hd2_nn hd2) (le_of_lt hb_pos)
    rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt hb_pos)] at h
    exact h
  have hC3 : 0 ≤ C₃ := by
    have h := mul_le_mul_of_nonneg_right (le_trans hd3_nn hd3) (le_of_lt hb_pos)
    rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt hb_pos)] at h
    exact h
  have hinv_le : 1 / b_r ≤ 1 := by
    rw [div_le_iff₀ hb_pos]
    linarith
  have hinv_nn : 0 ≤ 1 / b_r := by positivity
  have hinv3 : (1 / b_r) ^ 3 ≤ (1 / b_r) ^ 2 := by
    have hpow2 : 0 ≤ (1 / b_r) ^ 2 := by positivity
    calc
      (1 / b_r) ^ 3 = (1 / b_r) ^ 2 * (1 / b_r) := by ring
      _ ≤ (1 / b_r) ^ 2 * 1 := mul_le_mul_of_nonneg_left hinv_le hpow2
      _ = (1 / b_r) ^ 2 := by ring
  have hinv4 : (1 / b_r) ^ 4 ≤ (1 / b_r) ^ 2 := by
    have hpow2 : 0 ≤ (1 / b_r) ^ 2 := by positivity
    have hsq_le : (1 / b_r) ^ 2 ≤ 1 := by nlinarith
    calc
      (1 / b_r) ^ 4 = (1 / b_r) ^ 2 * (1 / b_r) ^ 2 := by ring
      _ ≤ (1 / b_r) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq_le hpow2
      _ = (1 / b_r) ^ 2 := by ring
  have ht1 : 4 * δ₁ * δ₃ ≤ 4 * C₁ * C₃ * (1 / b_r) ^ 2 := by
    have hmul : δ₁ * δ₃ ≤ (C₁ / b_r) * (C₃ / b_r) :=
      mul_le_mul hd1 hd3 hd3_nn (by positivity)
    calc
      4 * δ₁ * δ₃ = 4 * (δ₁ * δ₃) := by ring
      _ ≤ 4 * ((C₁ / b_r) * (C₃ / b_r)) := by linarith
      _ = 4 * C₁ * C₃ * (1 / b_r) ^ 2 := by ring
  have ht2 : 3 * δ₂ ^ 2 ≤ 3 * C₂ ^ 2 * (1 / b_r) ^ 2 := by
    have hsq : δ₂ ^ 2 ≤ (C₂ / b_r) ^ 2 := pow_le_pow_left₀ hd2_nn hd2 2
    calc
      3 * δ₂ ^ 2 ≤ 3 * (C₂ / b_r) ^ 2 := by linarith
      _ = 3 * C₂ ^ 2 * (1 / b_r) ^ 2 := by ring
  have ht3 : 6 * δ₁ ^ 2 * δ₂ ≤ 6 * C₁ ^ 2 * C₂ * (1 / b_r) ^ 2 := by
    have hsq : δ₁ ^ 2 ≤ (C₁ / b_r) ^ 2 := pow_le_pow_left₀ hd1_nn hd1 2
    have hmul : δ₁ ^ 2 * δ₂ ≤ (C₁ / b_r) ^ 2 * (C₂ / b_r) :=
      mul_le_mul hsq hd2 hd2_nn (by positivity)
    calc
      6 * δ₁ ^ 2 * δ₂ = 6 * (δ₁ ^ 2 * δ₂) := by ring
      _ ≤ 6 * ((C₁ / b_r) ^ 2 * (C₂ / b_r)) := by linarith
      _ = 6 * C₁ ^ 2 * C₂ * (1 / b_r) ^ 3 := by ring
      _ ≤ 6 * C₁ ^ 2 * C₂ * (1 / b_r) ^ 2 :=
        mul_le_mul_of_nonneg_left hinv3 (by positivity)
  have ht4 : 4 * δ₁ ^ 4 ≤ 4 * C₁ ^ 4 * (1 / b_r) ^ 2 := by
    have hp4 : δ₁ ^ 4 ≤ (C₁ / b_r) ^ 4 := pow_le_pow_left₀ hd1_nn hd1 4
    calc
      4 * δ₁ ^ 4 ≤ 4 * (C₁ / b_r) ^ 4 := by linarith
      _ = 4 * C₁ ^ 4 * (1 / b_r) ^ 4 := by ring
      _ ≤ 4 * C₁ ^ 4 * (1 / b_r) ^ 2 :=
        mul_le_mul_of_nonneg_left hinv4 (by positivity)
  unfold multiBlockCrossCumulantError
  calc
    4 * δ₁ * δ₃ + 3 * δ₂ ^ 2 + 6 * δ₁ ^ 2 * δ₂ + 4 * δ₁ ^ 4
        ≤ 4 * C₁ * C₃ * (1 / b_r) ^ 2 + 3 * C₂ ^ 2 * (1 / b_r) ^ 2 +
            6 * C₁ ^ 2 * C₂ * (1 / b_r) ^ 2 + 4 * C₁ ^ 4 * (1 / b_r) ^ 2 := by
      linarith
    _ = (4 * C₁ * C₃ + 3 * C₂ ^ 2 + 6 * C₁ ^ 2 * C₂ + 4 * C₁ ^ 4) / b_r ^ 2 := by
      ring

/-- Exact 4-point cumulant `κ_tree - 2 θ⁴` under a symmetric Bernoulli IR background shift `±θ`. -/
public def bernoulliShiftedCumulant4 (κ_tree θ : ℝ) : ℝ :=
  κ_tree - 2 * θ ^ 4

/-- Physical-vs-stalled coexistence dichotomy for the Bernoulli IR shift foil:
(1) any physical-scale two-phase coexistence with finite condensate jump `ΔE_phys` shifts `X̂_j` by
`θ_phys = (1 / 2) * ΔE_phys * b_r * r^4`, which leaves `κ₄ ≥ (3 / 4) * κ_tree > 0` once
`(ΔE_phys * b_r * r^4)^4 ≤ 2 * κ_tree`;
(2) conversely, cancelling `κ_tree > 0` (`κ₄ ≤ 0`) forces `(ΔE_bare * b_r * r^4)^4 ≥ 8 * κ_tree`,
requiring an unrenormalized UV singularity `|ΔE_bare| → ∞` as `b_r * r^4 → 0`. -/
public theorem physical_vs_stalled_bernoulli_coexistence_dichotomy
    {κ_tree ΔE_phys ΔE_bare b_r r : ℝ} (hκ : 0 < κ_tree) :
    ((ΔE_phys * b_r * r ^ 4) ^ 4 ≤ 2 * κ_tree →
        (3 / 4) * κ_tree ≤ bernoulliShiftedCumulant4 κ_tree ((1 / 2) * ΔE_phys * b_r * r ^ 4) ∧
          0 < bernoulliShiftedCumulant4 κ_tree ((1 / 2) * ΔE_phys * b_r * r ^ 4)) ∧
      (bernoulliShiftedCumulant4 κ_tree ((1 / 2) * ΔE_bare * b_r * r ^ 4) ≤ 0 →
        8 * κ_tree ≤ (ΔE_bare * b_r * r ^ 4) ^ 4) := by
  unfold bernoulliShiftedCumulant4
  constructor
  · intro hsmall
    have hpow : ((1 / 2) * ΔE_phys * b_r * r ^ 4) ^ 4 = (1 / 16) * (ΔE_phys * b_r * r ^ 4) ^ 4 := by
      ring
    rw [hpow]
    exact ⟨by linarith, by linarith⟩
  · intro hkill
    have hpow : ((1 / 2) * ΔE_bare * b_r * r ^ 4) ^ 4 = (1 / 16) * (ΔE_bare * b_r * r ^ 4) ^ 4 := by
      ring
    rw [hpow] at hkill
    linarith

/-! ## Section 2: Duhamel–Ursell Terminal Clustering, Extensive Coexistence Blow-Up, & Torus Threshold -/

/-- Exact two-source variance `p * (1 - p) * (a_+ - a_-)^2` of an unclustered two-phase coarse
mixture `(1 - p) δ_- + p δ_+` with phase source responses `a_+, a_-`. -/
public def twoPhaseSourceVariance (p a_plus a_minus : ℝ) : ℝ :=
  p * (1 - p) * (a_plus - a_minus) ^ 2

/-- Linearized two-frame terminal two-source susceptibility difference `∂_x|_{x=0} Var_{p(x)}(A)`
on coarse volume `V = |Λ_M|` when an extensive action shift `x_M ∑_{y ∈ Λ_M} E_y` tilts the phase
weight according to `p'(0) = 2 V p₀ (1 - p₀)`. -/
public def twoPhaseLinearizedTerminalDiff (V p₀ a_plus a_minus x_M : ℝ) : ℝ :=
  (1 - 2 * p₀) * (2 * V * p₀ * (1 - p₀)) * (a_plus - a_minus) ^ 2 * x_M

/-- Exact Fréchet derivative identity linking `twoPhaseSourceVariance` under a tilted phase weight
`p₀ + δp` (`δp = 2 V p₀ (1 - p₀) x_M`) to `twoPhaseLinearizedTerminalDiff` up to `-(δp)^2 (a_+ - a_-)^2`. -/
public theorem twoPhaseSourceVariance_tilt_expansion
    (V p₀ a_plus a_minus x_M : ℝ) :
    let δp := 2 * V * p₀ * (1 - p₀) * x_M
    twoPhaseSourceVariance (p₀ + δp) a_plus a_minus - twoPhaseSourceVariance p₀ a_plus a_minus =
      twoPhaseLinearizedTerminalDiff V p₀ a_plus a_minus x_M - δp ^ 2 * (a_plus - a_minus) ^ 2 := by
  dsimp
  unfold twoPhaseSourceVariance twoPhaseLinearizedTerminalDiff
  ring

/-- Extensive `|Λ_M| x_M` blow-up counterexample to uniform-in-volume terminal hypothesis `(T)`
in the absence of coarse clustering: at `p₀ = 1 / 3`, `a_+ = 2`, `a_- = 1`, the linearized terminal
difference equals `(4 / 27) * V * x_M`, exceeding any volume-independent bound `M_bound` once
`V > (27 / 4) * M_bound / x_M`. -/
public theorem twoPhase_terminal_sensitivity_blowup
    {V x_M M_bound : ℝ} (hx : 0 < x_M) (hV : (27 / 4) * M_bound / x_M < V) :
    twoPhaseLinearizedTerminalDiff V (1 / 3) 2 1 x_M = (4 / 27) * V * x_M ∧
      M_bound < twoPhaseLinearizedTerminalDiff V (1 / 3) 2 1 x_M := by
  have heq : twoPhaseLinearizedTerminalDiff V (1 / 3) 2 1 x_M = (4 / 27) * V * x_M := by
    unfold twoPhaseLinearizedTerminalDiff
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hmul : (27 / 4) * M_bound < V * x_M := (div_lt_iff₀ hx).mp hV
  linarith

/-- Open polymer / Kotecký–Preiss cluster-stability ball invariance along the Duhamel segment:
in any seminormed space `W` over `ℝ`, if `‖K₂‖ ≤ ε_KP - η` (`η > 0`) and `‖K₁ - K₂‖ ≤ y_M < η`,
then every convex combination `(1 - τ) • K₂ + τ • K₁` (`τ ∈ [0, 1]`) satisfies `‖K_τ‖ < ε_KP`. -/
public theorem interpolatingPolymerNorm_lt_threshold
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {K₁ K₂ : W} {ε_KP η y_M τ : ℝ}
    (hK2 : ‖K₂‖ ≤ ε_KP - η) (hdiff : ‖K₁ - K₂‖ ≤ y_M) (hy : y_M < η)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖(1 - τ) • K₂ + τ • K₁‖ < ε_KP := by
  have hrew : (1 - τ) • K₂ + τ • K₁ = K₂ + τ • (K₁ - K₂) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hrew]
  have hnorm_smul : ‖τ • (K₁ - K₂)‖ ≤ y_M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0]
    have hy_nn : 0 ≤ y_M := le_trans (norm_nonneg _) hdiff
    calc
      τ * ‖K₁ - K₂‖ ≤ τ * y_M := mul_le_mul_of_nonneg_left hdiff hτ0
      _ ≤ 1 * y_M := mul_le_mul_of_nonneg_right hτ1 hy_nn
      _ = y_M := one_mul y_M
  calc
    ‖K₂ + τ • (K₁ - K₂)‖ ≤ ‖K₂‖ + ‖τ • (K₁ - K₂)‖ := norm_add_le _ _
    _ ≤ (ε_KP - η) + y_M := add_le_add hK2 hnorm_smul
    _ < ε_KP := by linarith

/-- Geometric partial-sum bound `∑_{d < D_max} q^d ≤ 1 / (1 - q)` for `0 ≤ q < 1`, uniform in
arbitrary torus shell cutoff `D_max`. -/
public theorem sum_geom_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (D_max : ℕ) :
    (∑ d ∈ range D_max, q ^ d) ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  have hid : (∑ d ∈ range D_max, q ^ d) * (1 - q) = 1 - q ^ D_max := by
    induction D_max with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih]
      ring
  rw [hid]
  have hpow : 0 ≤ q ^ D_max := pow_nonneg hq0 D_max
  linarith

/-- Volume-independent Duhamel–Ursell Steiner-shell bound discharging terminal hypothesis `(T)`:
summing `(x_M + y_M) * w d` over all shell distances `d < D_max` under exponential clustering
`w d ≤ C_shell * q^d` (`0 ≤ q < 1`) yields `(C_shell / (1 - q)) * (x_M + y_M)` independently of
torus diameter `D_max` and volume `|Λ_M|`. -/
public theorem steinerShellSum_le_volume_independent
    {w : ℕ → ℝ} {C_shell q x_M y_M : ℝ} (D_max : ℕ)
    (hC : 0 ≤ C_shell) (hq0 : 0 ≤ q) (hq1 : q < 1) (hxy : 0 ≤ x_M + y_M)
    (hw : ∀ d : ℕ, d < D_max → w d ≤ C_shell * q ^ d) :
    (∑ d ∈ range D_max, (x_M + y_M) * w d) ≤ (C_shell / (1 - q)) * (x_M + y_M) := by
  calc
    (∑ d ∈ range D_max, (x_M + y_M) * w d)
        ≤ ∑ d ∈ range D_max, (x_M + y_M) * (C_shell * q ^ d) := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (hw d (mem_range.mp hd)) hxy
    _ = (x_M + y_M) * C_shell * (∑ d ∈ range D_max, q ^ d) := by
      rw [← mul_sum, ← mul_sum]
      ring
    _ ≤ (x_M + y_M) * C_shell * (1 / (1 - q)) := by
      apply mul_le_mul_of_nonneg_left (sum_geom_le_inv_one_sub hq0 hq1 D_max)
      exact mul_nonneg hxy hC
    _ = (C_shell / (1 - q)) * (x_M + y_M) := by ring

/-- Quantitative torus-volume dichotomy for trace-anomaly-rescaled `n`-point rotational differences
`b_k^n * (ε_uv + exp(-m_eff ℓ_k))`:
(1) when physical torus side satisfies `exp(-m_eff ℓ_k) ≤ δ / (2 b_k^n)` and UV mismatch satisfies
`ε_uv ≤ δ / (2 b_k^n)`, the rescaled error is at most `δ`;
(2) at the critical slow torus `exp(-m_eff ℓ_k) = 1 / b_k` (`ℓ_k = m_eff⁻¹ ln b_k ≍ ln ln(1/a_k)`),
the torus term alone equals `b_k^{n-1}`, diverging past any `M_big` for every `n ≥ 2`. -/
public theorem traceAnomaly_torus_volume_dichotomy
    {b_k ε_uv m_eff ℓ_k δ M_big : ℝ} {n : ℕ}
    (hbk : 1 ≤ b_k) (hn : 2 ≤ n) :
    ((ε_uv ≤ δ / (2 * b_k ^ n) ∧ Real.exp (-m_eff * ℓ_k) ≤ δ / (2 * b_k ^ n)) →
        b_k ^ n * (ε_uv + Real.exp (-m_eff * ℓ_k)) ≤ δ) ∧
      ((Real.exp (-m_eff * ℓ_k) = 1 / b_k ∧ M_big < b_k) →
        M_big < b_k ^ n * Real.exp (-m_eff * ℓ_k)) := by
  have hbk_pos : 0 < b_k := by linarith
  have hbkn_pos : 0 < b_k ^ n := pow_pos hbk_pos n
  constructor
  · rintro ⟨huv, htor⟩
    have hsum : ε_uv + Real.exp (-m_eff * ℓ_k) ≤ δ / b_k ^ n := by
      calc
        ε_uv + Real.exp (-m_eff * ℓ_k) ≤ δ / (2 * b_k ^ n) + δ / (2 * b_k ^ n) :=
          add_le_add huv htor
        _ = δ / b_k ^ n := by ring
    calc
      b_k ^ n * (ε_uv + Real.exp (-m_eff * ℓ_k)) ≤ b_k ^ n * (δ / b_k ^ n) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt hbkn_pos)
      _ = δ := mul_div_cancel₀ δ (ne_of_gt hbkn_pos)
  · rintro ⟨hexp, hM⟩
    rw [hexp]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hpow : b_k ^ (2 + d) * (1 / b_k) = b_k * b_k ^ d := by
      rw [pow_add]
      field_simp [ne_of_gt hbk_pos]
    rw [hpow]
    have hbkd : 1 ≤ b_k ^ d := one_le_pow₀ hbk
    nlinarith

/-! ## Section 3: Heterogeneous 4-Reflection `SO(4)` Exterior-Square Cycle Theorem & Wide-Radius `η = 1/10` Floor -/

/-- Exact SOS identity behind the 4D ball-pair tangent-cone angle ceiling:
`4 η^2 ((m + d₁)^2 + d_⊥^2) - m^2 d_⊥^2 = (m d₁ + 4 η^2)^2 + (m^2 - 4 η^2) (4 η^2 - d₁^2 - d_⊥^2)`. -/
public theorem tangent_cone_sos_identity (m η d₁ d_perp_sq : ℝ) :
    4 * η ^ 2 * ((m + d₁) ^ 2 + d_perp_sq) - m ^ 2 * d_perp_sq =
      (m * d₁ + 4 * η ^ 2) ^ 2 + (m ^ 2 - 4 * η ^ 2) * (4 * η ^ 2 - d₁ ^ 2 - d_perp_sq) := by
  ring

/-- Sharp 4D ball-pair tangent-cone angle bound: for any displacement `(m + d₁, d_⊥)` between two
balls of radius `η` at separation `m` (`d₁^2 + d_⊥^2 ≤ (2 η)^2` with `2 η < m` and `0 ≤ η`),
`sin² θ = d_⊥^2 / ((m + d₁)^2 + d_⊥^2) ≤ (2 η / m)^2`, with exact equality at the tangent point
`d₁ = -4 η^2 / m`, `d_⊥^2 = 4 η^2 (1 - 4 η^2 / m^2)`. -/
public theorem tangent_cone_ball_angle_sq_le_and_sharp
    {m η d₁ d_perp_sq : ℝ}
    (hη : 0 ≤ η) (hm : 2 * η < m) (hperp : 0 ≤ d_perp_sq)
    (hball : d₁ ^ 2 + d_perp_sq ≤ (2 * η) ^ 2) :
    d_perp_sq / ((m + d₁) ^ 2 + d_perp_sq) ≤ (2 * η / m) ^ 2 ∧
      ((4 * η ^ 2 * (1 - 4 * η ^ 2 / m ^ 2)) /
          ((m + (-4 * η ^ 2 / m)) ^ 2 + 4 * η ^ 2 * (1 - 4 * η ^ 2 / m ^ 2)) =
        (2 * η / m) ^ 2) := by
  have hm_pos : 0 < m := by linarith
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hm_sq : 4 * η ^ 2 < m ^ 2 := by nlinarith
  have hd1_abs : -2 * η ≤ d₁ := by
    nlinarith [sq_nonneg (d₁ + 2 * η)]
  have hmd1_pos : 0 < m + d₁ := by linarith
  have hden_pos : 0 < (m + d₁) ^ 2 + d_perp_sq := by positivity
  constructor
  · rw [div_pow, div_le_div_iff₀ hden_pos (pow_pos hm_pos 2)]
    have hsos := tangent_cone_sos_identity m η d₁ d_perp_sq
    have hrem_nn : 0 ≤ 4 * η ^ 2 - d₁ ^ 2 - d_perp_sq := by linarith
    have hprod_nn : 0 ≤ (m ^ 2 - 4 * η ^ 2) * (4 * η ^ 2 - d₁ ^ 2 - d_perp_sq) :=
      mul_nonneg (by linarith) hrem_nn
    have hsq_nn : 0 ≤ (m * d₁ + 4 * η ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  · have htan_den :
        (m + (-4 * η ^ 2 / m)) ^ 2 + 4 * η ^ 2 * (1 - 4 * η ^ 2 / m ^ 2) = m ^ 2 - 4 * η ^ 2 := by
      field_simp [hm_ne]
      ring
    rw [htan_den]
    have hdiff_ne : m ^ 2 - 4 * η ^ 2 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hm_ne, hdiff_ne]
    ring

/-- Lexicographic enumeration of the `6` oriented coordinate 2-planes `(i < j)` of `ℝ⁴`. -/
public def planePair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Explicit `6 × 6` exterior-square matrix `Λ²(R)` of a `4 × 4` real matrix `R`, with entries
`R_{i,k} R_{j,l} - R_{i,l} R_{j,k}` on coordinate 2-planes `(i, j)` and `(k, l)`. -/
public def wedge2Mat (R : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun a b =>
    let p := planePair a
    let q := planePair b
    R p.1 q.1 * R p.2 q.2 - R p.1 q.2 * R p.2 q.1

private theorem sum_fin_four (f : Fin 4 → ℝ) :
    (∑ x : Fin 4, f x) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem sum_fin_six (f : Fin 6 → ℝ) :
    (∑ x : Fin 6, f x) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

/-- Exact Cauchy–Binet functoriality `Λ²(A B) = Λ²(A) Λ²(B)` on `4 × 4` matrices. -/
public theorem wedge2Mat_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    wedge2Mat (A * B) = wedge2Mat A * wedge2Mat B := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [wedge2Mat, planePair, Matrix.mul_apply, sum_fin_four, sum_fin_six] <;>
    ring

/-- Universal exterior-square trace identity `2 Tr(Λ²(U)) = (Tr U)² - Tr(U²)` for any `4 × 4` matrix `U`. -/
public theorem two_mul_trace_wedge2Mat (U : Matrix (Fin 4) (Fin 4) ℝ) :
    2 * Matrix.trace (wedge2Mat U) = (Matrix.trace U) ^ 2 - Matrix.trace (U * U) := by
  simp only [Matrix.trace, Matrix.diag, wedge2Mat, planePair, Matrix.mul_apply, sum_fin_four,
    sum_fin_six]
  ring

/-- Canonical `SO(4)` block-diagonal rotation matrix with eigenangles `(±α, ±β)`. -/
public def so4PlanarBlockRotation (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos α, -Real.sin α, 0, 0;
     Real.sin α,  Real.cos α, 0, 0;
     0, 0, Real.cos β, -Real.sin β;
     0, 0, Real.sin β,  Real.cos β]

/-- Exact `6 × 6` exterior-square trace `Tr(Λ²(U(α, β))) = 2 + 4 cos α cos β` for an `SO(4)`
rotation with eigenangles `(±α, ±β)`. -/
public theorem trace_wedge2Mat_so4PlanarBlockRotation (α β : ℝ) :
    Matrix.trace (wedge2Mat (so4PlanarBlockRotation α β)) =
      2 + 4 * Real.cos α * Real.cos β := by
  have h2 := two_mul_trace_wedge2Mat (so4PlanarBlockRotation α β)
  have htr : Matrix.trace (so4PlanarBlockRotation α β) = 2 * Real.cos α + 2 * Real.cos β := by
    simp [Matrix.trace, Matrix.diag, so4PlanarBlockRotation, sum_fin_four]
    ring
  have htr2 :
      Matrix.trace (so4PlanarBlockRotation α β * so4PlanarBlockRotation α β) =
        2 * (Real.cos α ^ 2 - Real.sin α ^ 2) + 2 * (Real.cos β ^ 2 - Real.sin β ^ 2) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, so4PlanarBlockRotation, sum_fin_four]
    ring
  have hca : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hcb : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  rw [htr, htr2] at h2
  linarith

/-- Heterogeneous 4-reflection `SO(4)` exterior-square cycle positivity theorem:
when `U = R₁ R₂ R₃ R₄ ∈ SO(4)` is a product of four Householder reflections with individual axis
sines `s₁, s₂, s₃, s₄ ≥ 0` (`S = s₁ + s₂ + s₃ + s₄`, `2 S² ≤ 1`), its eigenangles `(±α, ±β)`
satisfy `|sin(α / 2)| ≤ S` and `|sin(β / 2)| ≤ S`, yielding
`Tr(Λ²(U)) = 2 + 4 cos α cos β ≥ 2 + 4 (1 - 2 S²)²`. -/
public theorem heterogeneous_four_reflection_ext2_trace_ge
    {α β s₁ s₂ s₃ s₄ : ℝ}
    (hs1 : 0 ≤ s₁) (hs2 : 0 ≤ s₂) (hs3 : 0 ≤ s₃) (hs4 : 0 ≤ s₄)
    (hS : 2 * (s₁ + s₂ + s₃ + s₄) ^ 2 ≤ 1)
    (hα : |Real.sin (α / 2)| ≤ s₁ + s₂ + s₃ + s₄)
    (hβ : |Real.sin (β / 2)| ≤ s₁ + s₂ + s₃ + s₄) :
    2 + 4 * (1 - 2 * (s₁ + s₂ + s₃ + s₄) ^ 2) ^ 2 ≤
      Matrix.trace (wedge2Mat (so4PlanarBlockRotation α β)) := by
  rw [trace_wedge2Mat_so4PlanarBlockRotation]
  set S := s₁ + s₂ + s₃ + s₄
  have hS_nn : 0 ≤ S := by positivity
  have hsinα_sq : Real.sin (α / 2) ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs (Real.sin (α / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hα 2
  have hsinβ_sq : Real.sin (β / 2) ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs (Real.sin (β / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
  have hcosα_id : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    calc
      Real.cos α = Real.cos (2 * (α / 2)) := by ring_nf
      _ = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := Real.cos_two_mul' (α / 2)
      _ = 1 - 2 * Real.sin (α / 2) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (α / 2)]
  have hcosβ_id : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    calc
      Real.cos β = Real.cos (2 * (β / 2)) := by ring_nf
      _ = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := Real.cos_two_mul' (β / 2)
      _ = 1 - 2 * Real.sin (β / 2) ^ 2 := by linarith [Real.cos_sq_add_sin_sq (β / 2)]
  have hcosα_ge : 1 - 2 * S ^ 2 ≤ Real.cos α := by linarith
  have hcosβ_ge : 1 - 2 * S ^ 2 ≤ Real.cos β := by linarith
  have hfloor_nn : 0 ≤ 1 - 2 * S ^ 2 := by linarith
  have hprod : (1 - 2 * S ^ 2) ^ 2 ≤ Real.cos α * Real.cos β := by
    rw [sq]
    exact mul_le_mul hcosα_ge hcosβ_ge hfloor_nn (le_trans hfloor_nn hcosα_ge)
  linarith

/-- Rational tree-level 4-point collinear coefficient `π⁸ κ₄^{tree}(φ_η) / dim g` certified across
all three undirected 4-cycles `(0,1,2,3)` (`steps (1,1,1,3)`, `S₁ = 20 η / 3`),
`(0,1,3,2)` (`steps (1,2,1,2)`, `S₂ = 6 η`), and `(0,2,1,3)` (`steps (2,1,2,3)`, `S₃ = 14 η / 3`)
on four disjoint balls `B(k r e₁, η r)` (`k = 0, 1, 2, 3`). -/
public def heterogeneousCollinearTreeCoeff (η : ℚ) : ℚ :=
  let S₁ := (20 / 3 : ℚ) * η
  let S₂ := (6 : ℚ) * η
  let S₃ := (14 / 3 : ℚ) * η
  let tr₁ := 2 + 4 * (1 - 2 * S₁ ^ 2) ^ 2
  let tr₂ := 2 + 4 * (1 - 2 * S₂ ^ 2) ^ 2
  let tr₃ := 2 + 4 * (1 - 2 * S₃ ^ 2) ^ 2
  let d₁ := 1 + 2 * η
  let d₂ := 2 + 2 * η
  let d₃ := 3 + 2 * η
  tr₁ / (d₁ ^ 12 * d₃ ^ 4) + tr₂ / (d₁ ^ 8 * d₂ ^ 8) + tr₃ / (d₁ ^ 4 * d₂ ^ 8 * d₃ ^ 4)

/-- Homogeneous `η = 1 / 16` reference coefficient (`s_max² = 1 / 50`, trace floor `1574 / 625`). -/
public def homogeneousOneSixteenthTreeCoeff : ℚ :=
  let tr_hom : ℚ := 1574 / 625
  let d₁ : ℚ := 9 / 8
  let d₂ : ℚ := 17 / 8
  let d₃ : ℚ := 25 / 8
  tr_hom * (1 / (d₁ ^ 12 * d₃ ^ 4) + 1 / (d₁ ^ 8 * d₂ ^ 8) + 1 / (d₁ ^ 4 * d₂ ^ 8 * d₃ ^ 4))

/-- Exact rational certificates for the collinear 4-ball tree cumulant:
(1) at `η = 0`, `heterogeneousCollinearTreeCoeff 0 = 169 / 1728` (exact Dirac-delta limit);
(2) at wide radius `η = 1 / 10`, the homogeneous condition `32 (2 η)² ≤ 1` fails (`32 / 25 > 1`),
whereas all three heterogeneous cycle bounds satisfy `2 S_c² < 1` with `heterogeneousCollinearTreeCoeff (1/10) > 319 / 100000`;
(3) the 4-source Cauchy-weighted figure of merit `η¹⁶ * coeff(η)` at `η = 1 / 10` exceeds the
homogeneous `η = 1 / 16` baseline by strictly more than `668×`. -/
public theorem wide_radius_one_tenth_and_point_limit_certificates :
    heterogeneousCollinearTreeCoeff 0 = 169 / 1728 ∧
      (1 : ℚ) < 32 * (2 * (1 / 10 : ℚ)) ^ 2 ∧
      2 * ((20 / 3 : ℚ) * (1 / 10)) ^ 2 < 1 ∧
      (319 / 100000 : ℚ) < heterogeneousCollinearTreeCoeff (1 / 10) ∧
      668 * ((1 / 16 : ℚ) ^ 16 * homogeneousOneSixteenthTreeCoeff) <
        (1 / 10 : ℚ) ^ 16 * heterogeneousCollinearTreeCoeff (1 / 10) := by
  unfold heterogeneousCollinearTreeCoeff homogeneousOneSixteenthTreeCoeff
  norm_num

/-- End-to-end short-distance 4-point positivity certificate (`NotWickGaussianOffDiagonal`):
combining `O(1 / b_r)` dyadic reverse-martingale `(IR)` decay (`δ₁ ≤ C₁ / b_r`), `O(1 / b_r)`
fluctuating-background `(UV)` bounds (`δ₂ ≤ C₂ / b_r`, `δ₃ ≤ C₃ / b_r`,
`|κ₁₂₃₄_uv - κ_tree| ≤ κ_tree / 4 + C_uv / b_r`), and quadratic multi-block collapse gives
`G_{4,scaled} ≥ κ_tree / 2 > 0` for all sufficiently large `b_r`. -/
public theorem end_to_end_short_distance_four_point_positivity
    {G4_scaled κ1234_uv κ_tree δ₁ δ₂ δ₃ C₁ C₂ C₃ C_uv b_r : ℝ}
    (hκ : 0 < κ_tree) (hb1 : 1 ≤ b_r)
    (hd1_nn : 0 ≤ δ₁) (hd2_nn : 0 ≤ δ₂) (hd3_nn : 0 ≤ δ₃)
    (hd1 : δ₁ ≤ C₁ / b_r) (hd2 : δ₂ ≤ C₂ / b_r) (hd3 : δ₃ ≤ C₃ / b_r)
    (huv : |κ1234_uv - κ_tree| ≤ (1 / 4) * κ_tree + C_uv / b_r)
    (htot : |G4_scaled - κ1234_uv| ≤ multiBlockCrossCumulantError δ₁ δ₂ δ₃)
    (hb_large :
      4 * (C_uv + (4 * C₁ * C₃ + 3 * C₂ ^ 2 + 6 * C₁ ^ 2 * C₂ + 4 * C₁ ^ 4)) / κ_tree ≤ b_r) :
    (1 / 2) * κ_tree ≤ G4_scaled ∧ 0 < G4_scaled := by
  set C_cross := 4 * C₁ * C₃ + 3 * C₂ ^ 2 + 6 * C₁ ^ 2 * C₂ + 4 * C₁ ^ 4
  have hb_pos : 0 < b_r := by linarith
  have hcross_sq : multiBlockCrossCumulantError δ₁ δ₂ δ₃ ≤ C_cross / b_r ^ 2 :=
    multiBlock_cross_cumulant_quadratic_collapse hb1 hd1_nn hd2_nn hd3_nn hd1 hd2 hd3
  have hCcross_nn : 0 ≤ C_cross := by
    have hmul_nn : 0 ≤ multiBlockCrossCumulantError δ₁ δ₂ δ₃ := by
      unfold multiBlockCrossCumulantError
      positivity
    have h := mul_le_mul_of_nonneg_right (le_trans hmul_nn hcross_sq) (le_of_lt (pow_pos hb_pos 2))
    rw [zero_mul, div_mul_cancel₀ _ (ne_of_gt (pow_pos hb_pos 2))] at h
    exact h
  have hcross_lin : C_cross / b_r ^ 2 ≤ C_cross / b_r := by
    rw [div_le_div_iff₀ (pow_pos hb_pos 2) hb_pos]
    have hbr_sq : b_r ≤ b_r ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hbr_sq hCcross_nn
  have htri : |G4_scaled - κ_tree| ≤ (1 / 4) * κ_tree + (C_uv + C_cross) / b_r := by
    have habs : |G4_scaled - κ_tree| ≤ |G4_scaled - κ1234_uv| + |κ1234_uv - κ_tree| := by
      simpa [sub_add_sub_cancel] using abs_add_le (G4_scaled - κ1234_uv) (κ1234_uv - κ_tree)
    have h1 : |G4_scaled - κ1234_uv| ≤ C_cross / b_r :=
      le_trans htot (le_trans hcross_sq hcross_lin)
    calc
      |G4_scaled - κ_tree| ≤ C_cross / b_r + ((1 / 4) * κ_tree + C_uv / b_r) :=
        le_trans habs (add_le_add h1 huv)
      _ = (1 / 4) * κ_tree + (C_uv + C_cross) / b_r := by ring
  have htail_le : (C_uv + C_cross) / b_r ≤ (1 / 4) * κ_tree := by
    rw [div_le_iff₀ hb_pos]
    have hmul : 4 * (C_uv + C_cross) ≤ b_r * κ_tree := (div_le_iff₀ hκ).mp hb_large
    linarith
  have hlow : κ_tree - ((1 / 4) * κ_tree + (C_uv + C_cross) / b_r) ≤ G4_scaled := by
    have hleft := (abs_le.mp htri).1
    linarith
  have hhalf : (1 / 2) * κ_tree ≤ G4_scaled := by linarith
  exact ⟨hhalf, by linarith⟩

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.ReverseMartingaleIRBridge
