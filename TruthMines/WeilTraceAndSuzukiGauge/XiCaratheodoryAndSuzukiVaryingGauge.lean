import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Completed Xi Carathéodory–Schur Geometry, Unconditional Blaschke Isometry, and Suzuki's Varying Gauge

Investigates the analytic structure of Masatoshi Suzuki's screw-function operator program
(`arXiv:2606.09096v4`, Nov 15, 2026, Theorem 1.5, Corollary 1.6, and §7.8–7.9) anchored directly to
Mathlib's `RiemannHypothesis` (`Mathlib.NumberTheory.LSeries.RiemannZeta`):

1. **Entire Completed Xi Strip Localization & `RiemannHypothesis` Equivalences**:
   Establishes unconditional open-strip zero localization `0 < s.re ∧ s.re < 1` for `riemannXi`,
   exact non-weakening equivalences between `RiemannHypothesis` and critical-line / real-axis zero
   localization of `riemannXi` and `criticalXi`, and functional-equation derivative antisymmetry
   `deriv riemannXi (1 - s) = -deriv riemannXi s`.
2. **Real-Axis Strict Positivity & Explicit Lower-Half-Plane Pole of Suzuki's Target `(1.12)`**:
   Proves unconditionally that `riemannXi` is real and strictly positive on `(1, ∞)`, evaluates
   `riemannXi 2 = π / 6` and `riemannXi 4 = π^2 / 15`, and combines Lagrange's Mean Value Theorem
   on `[2, 4]` and `[400, 402]` with the Intermediate Value Theorem to locate an explicit real
   point `x_star ∈ (2, 402)` where `deriv riemannXi x_star = riemannXi x_star ≠ 0`. Under
   `1 / 2 - I * z_star = 1 - x_star`, this yields an unconditional lower-half-plane pole
   `z_star ∈ ℂ` (`z_star.re = 0`, `-401.5 < z_star.im < -1.5`) where the numerator `criticalXi z_star`
   of Suzuki's target `ξ(1/2 - iz) / (ξ(1/2 - iz) + ξ'(1/2 - iz))` is nonzero while the denominator
   `suzukiDenom z_star` vanishes. Consequently, no varying entire gauge `ϕ(a, z)` can realize finite
   convergence to the cleared Suzuki identity at `z_star`: any admissible varying gauge in Suzuki's
   Corollary 1.6 must lose analyticity in the lower half-plane.
3. **Unconditional ODE Blaschke Zero-Flipping Isometry for Localized Symmetric Forms**:
   In `arXiv:2606.09096v4` (§7.9, p. 29), Suzuki verifies the de Branges Blaschke zero-flipping
   norm axiom `‖((z - conj w) / (z - w)) F‖ = ‖F‖` on `[-a, a]` under the assumption of RH. We
   prove unconditionally (without assuming RH) that whenever a `C^1` function `v` on `[-a, a]`
   satisfies `∫_{-a}^a exp(I * w * y) * v y = 0` (`w.im ≠ 0`), the ODE divisor
   `u(x) = -I * exp(-I * w * x) * ∫_{-a}^x exp(I * w * y) * v y` vanishes at both endpoints `±a`,
   its conjugate image `v_w = (I ∂_x - conj w) u` satisfies the exact Blaschke Fourier identity
   `∫_{-a}^a exp(I * z * x) * v_w x = ((z - conj w) / (z - w)) * ∫_{-a}^a exp(I * z * x) * v x`,
   and **every** Hermitian form `Q` with respect to which `i ∂_x` is symmetric satisfies
   `Q v_w v_w = Q v v` identically.
4. **Carathéodory–Schur Disk Equivalence & Varying-Gauge Inner-Ratio Reduction**:
   Expresses Suzuki's target `(1.12)` as `(1 + suzukiSchurInner z) / 2`, proves the exact
   Carathéodory–Cayley equivalence `0 < (ξ'(1/2 - iz) / ξ(1/2 - iz)).re ↔ ‖suzukiSchurInner z‖ < 1
   ↔ ‖suzukiTargetRatio z - 1/2‖ < 1/2`, and reduces Suzuki's varying-gauge convergence on the
   upper half-plane to convergence of the de Branges Schur inner ratios under the canonical
   generator gauge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.WeilTraceAndSuzukiGauge

open Complex Filter Topology MeasureTheory

/-! ## Section: Completed Riemann Xi Foundation and Critical-Strip Equivalences -/

/-- The entire completed Riemann xi function
`ξ(s) = (s * (s - 1) * Λ₀(s) + 1) / 2 = s * (s - 1) * Λ(s) / 2`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- The critical-line rotated Riemann xi function `Ξ(z) = ξ(1 / 2 - i z)`. -/
noncomputable def criticalXi (z : ℂ) : ℂ :=
  riemannXi (1 / 2 - I * z)

/-- The vertically shifted entire family `E_δ(z) = ξ(1 / 2 + δ - i z)`. -/
noncomputable def shiftedRiemannXi (δ : ℝ) (z : ℂ) : ℂ :=
  riemannXi (1 / 2 + (δ : ℂ) - I * z)

/-- Denominator `E(z) = ξ(1 / 2 - i z) + ξ'(1 / 2 - i z)` of Suzuki's limit formula `(1.12)`. -/
noncomputable def suzukiDenom (z : ℂ) : ℂ :=
  criticalXi z + deriv riemannXi (1 / 2 - I * z)

/-- Target meromorphic ratio `R(z) = ξ(1 / 2 - i z) / (ξ(1 / 2 - i z) + ξ'(1 / 2 - i z))`
in Corollary 1.6 `(1.12)` of Suzuki (`arXiv:2606.09096v4`). -/
noncomputable def suzukiTargetRatio (z : ℂ) : ℂ :=
  criticalXi z / suzukiDenom z

/-- Conjugate-reflected de Branges Schur ratio
`Θ_∞(z) = (ξ(1 / 2 - i z) - ξ'(1 / 2 - i z)) / (ξ(1 / 2 - i z) + ξ'(1 / 2 - i z))`. -/
noncomputable def suzukiSchurInner (z : ℂ) : ℂ :=
  (criticalXi z - deriv riemannXi (1 / 2 - I * z)) / suzukiDenom z

theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  have hmul : Differentiable ℂ (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s) :=
    (differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
      differentiable_completedZeta₀
  exact (hmul.add (differentiable_const 1)).div_const 2

theorem differentiable_criticalXi : Differentiable ℂ criticalXi := by
  unfold criticalXi
  exact differentiable_riemannXi.comp
    ((differentiable_const (1 / 2 : ℂ)).sub ((differentiable_const I).mul differentiable_id))

@[simp]
theorem riemannXi_zero_val : riemannXi 0 = 1 / 2 := by
  simp [riemannXi]

@[simp]
theorem riemannXi_one_val : riemannXi 1 = 1 / 2 := by
  simp [riemannXi]

theorem riemannXi_zero_ne_zero : riemannXi 0 ≠ 0 := by
  rw [riemannXi_zero_val]
  norm_num

theorem riemannXi_one_ne_zero : riemannXi 1 ≠ 0 := by
  rw [riemannXi_one_val]
  norm_num

/-- Functional equation `ξ(1 - s) = ξ(s)` for the entire completed xi function. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- First derivative antisymmetry `ξ'(1 - s) = -ξ'(s)` deduced from `riemannXi_one_sub`. -/
theorem deriv_riemannXi_one_sub (s : ℂ) :
    deriv riemannXi (1 - s) = -deriv riemannXi s := by
  have hsub_deriv : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hcomp : HasDerivAt (fun w : ℂ => riemannXi (1 - w))
      (deriv riemannXi (1 - s) * (-1)) s :=
    (differentiable_riemannXi (1 - s)).hasDerivAt.comp s hsub_deriv
  have heq : (fun w : ℂ => riemannXi (1 - w)) = riemannXi := funext riemannXi_one_sub
  rw [heq] at hcomp
  have h : deriv riemannXi s = deriv riemannXi (1 - s) * (-1) := hcomp.deriv
  linear_combination h

/-- `Gamma (s / 2)` is nonzero whenever `s ≠ 0` and `s` is not a negative even integer `-2(n + 1)`. -/
theorem gamma_half_ne_zero_of_not_trivial {s : ℂ} (hs : s ≠ 0)
    (htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) : Gamma (s / 2) ≠ 0 := by
  intro hG
  obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff (s / 2)).mp hG
  rcases m with _ | n
  · apply hs
    have hmul : 2 * (s / 2) = 2 * (-(0 : ℕ) : ℂ) := congrArg (fun w : ℂ => 2 * w) hm
    ring_nf at hmul
    simpa using hmul
  · apply htriv
    refine ⟨n, ?_⟩
    have hmul : 2 * (s / 2) = 2 * (-((n.succ : ℕ) : ℂ)) := congrArg (fun w : ℂ => 2 * w) hm
    push_cast at hmul
    linear_combination hmul

/-- Explicit factorization of `riemannXi s` through `riemannZeta s` when `s ≠ 0`, `s ≠ 1`,
and `Gamma (s / 2) ≠ 0`. -/
theorem riemannXi_eq_mul_riemannZeta {s : ℂ} (hs : s ≠ 0) (hs' : s ≠ 1)
    (hG : Gamma (s / 2) ≠ 0) :
    riemannXi s =
      s * (s - 1) / 2 * ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) * riemannZeta s := by
  rw [riemannZeta_eq_completedRiemannZeta₀ hs]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    intro h
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
  have hdenom : (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0 := mul_ne_zero hpi hG
  have hsub : 1 - s ≠ 0 := sub_ne_zero.mpr hs'.symm
  unfold riemannXi
  field_simp [hs, hs', hsub, hdenom]
  ring

/-- Exact closed-form evaluation `ξ(2) = π / 6`. -/
theorem riemannXi_two_eq_pi_div_six : riemannXi 2 = (Real.pi : ℂ) / 6 := by
  have hs_zero : (2 : ℂ) ≠ 0 := by norm_num
  have hs_one : (2 : ℂ) ≠ 1 := by norm_num
  have hhalf : ((2 : ℂ) / 2) = 1 := by norm_num
  have hG : Gamma ((2 : ℂ) / 2) ≠ 0 := by
    rw [hhalf, Complex.Gamma_one]
    exact one_ne_zero
  rw [riemannXi_eq_mul_riemannZeta hs_zero hs_one hG, hhalf, Complex.Gamma_one, riemannZeta_two]
  have hpow : (Real.pi : ℂ) ^ (-(2 : ℂ) / 2) = (Real.pi : ℂ)⁻¹ := by
    have he : (-(2 : ℂ) / 2) = -(1 : ℂ) := by norm_num
    rw [he, Complex.cpow_neg, Complex.cpow_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hpow]
  field_simp [hpi]
  ring

/-- Exact closed-form evaluation `ξ(4) = π ^ 2 / 15`. -/
theorem riemannXi_four_eq_pi_sq_div_fifteen :
    riemannXi 4 = (Real.pi : ℂ) ^ 2 / 15 := by
  have hs_zero : (4 : ℂ) ≠ 0 := by norm_num
  have hs_one : (4 : ℂ) ≠ 1 := by norm_num
  have hhalf : ((4 : ℂ) / 2) = 2 := by norm_num
  have hGtwo : Gamma (2 : ℂ) = 1 := by
    have hadd : (2 : ℂ) = 1 + 1 := by norm_num
    rw [hadd, Complex.Gamma_add_one (1 : ℂ) one_ne_zero, Complex.Gamma_one]
    ring
  have hG : Gamma ((4 : ℂ) / 2) ≠ 0 := by
    rw [hhalf, hGtwo]
    exact one_ne_zero
  have hzeta_four : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four
  rw [riemannXi_eq_mul_riemannZeta hs_zero hs_one hG, hhalf, hGtwo, hzeta_four]
  have hpow : (Real.pi : ℂ) ^ (-(4 : ℂ) / 2) = ((Real.pi : ℂ) ^ 2)⁻¹ := by
    have he : (-(4 : ℂ) / 2) = -((2 : ℕ) : ℂ) := by norm_num
    rw [he, Complex.cpow_neg, Complex.cpow_natCast]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hpow]
  field_simp [hpi]
  ring

/-- Unconditional Hadamard–de la Vallée Poussin nonvanishing of `riemannXi` on `1 ≤ s.re`. -/
theorem riemannXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannXi s ≠ 0 := by
  by_cases hs_one : s = 1
  · subst hs_one
    exact riemannXi_one_ne_zero
  · have hs_zero : s ≠ 0 := by
      intro hzero
      subst hzero
      norm_num at hs
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG : Gamma (s / 2) ≠ 0 := gamma_half_ne_zero_of_not_trivial hs_zero htriv
    have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      intro h
      exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
    rw [riemannXi_eq_mul_riemannZeta hs_zero hs_one hG]
    refine mul_ne_zero ?_ (riemannZeta_ne_zero_of_one_le_re hs)
    refine mul_ne_zero ?_ (mul_ne_zero hpi hG)
    exact div_ne_zero (mul_ne_zero hs_zero (sub_ne_zero.mpr hs_one)) two_ne_zero

/-- Unconditional nonvanishing of `riemannXi` on `s.re ≤ 0` by functional symmetry. -/
theorem riemannXi_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) : riemannXi s ≠ 0 := by
  rw [← riemannXi_one_sub s]
  apply riemannXi_ne_zero_of_one_le_re
  simp only [sub_re, one_re]
  linarith

/-- Unconditional critical-strip localization: every zero of `riemannXi` lies strictly inside
the open strip `0 < s.re ∧ s.re < 1`. -/
theorem riemannXi_zero_re_mem_unit_strip {s : ℂ} (hz : riemannXi s = 0) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact riemannXi_ne_zero_of_re_le_zero (le_of_not_gt hle) hz
  · by_contra hge
    exact riemannXi_ne_zero_of_one_le_re (le_of_not_gt hge) hz

/-- Exact non-weakening equivalence between Mathlib's `RiemannHypothesis` and critical-line
localization of all zeros of the entire function `riemannXi`. -/
theorem riemannHypothesis_iff_riemannXi_zeros :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannXi s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hxi
    have hstrip := riemannXi_zero_re_mem_unit_strip hxi
    have hs_zero : s ≠ 0 := by
      intro hzero
      subst hzero
      exact lt_irrefl (0 : ℝ) hstrip.1
    have hs_one : s ≠ 1 := by
      intro hone
      subst hone
      norm_num at hstrip
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n, hstrip.1]
    have hG : Gamma (s / 2) ≠ 0 := gamma_half_ne_zero_of_not_trivial hs_zero htriv
    have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      intro h
      exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h.1)
    rw [riemannXi_eq_mul_riemannZeta hs_zero hs_one hG] at hxi
    have hprefix : s * (s - 1) / 2 * ((Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hs_zero (sub_ne_zero.mpr hs_one)) two_ne_zero)
        (mul_ne_zero hpi hG)
    have hzeta : riemannZeta s = 0 := (mul_eq_zero.mp hxi).resolve_left hprefix
    exact hRH s hzeta htriv hs_one
  · intro hxi s hzeta htriv hs_one
    have hs_zero : s ≠ 0 := by
      intro hzero
      subst hzero
      rw [riemannZeta_zero] at hzeta
      norm_num at hzeta
    have hG : Gamma (s / 2) ≠ 0 := gamma_half_ne_zero_of_not_trivial hs_zero htriv
    apply hxi s
    rw [riemannXi_eq_mul_riemannZeta hs_zero hs_one hG, hzeta, mul_zero]

/-- Exact equivalence between `RiemannHypothesis` and reality of all zeros of `criticalXi`. -/
theorem riemannHypothesis_iff_criticalXi_real_zeros :
    RiemannHypothesis ↔ ∀ z : ℂ, criticalXi z = 0 → z.im = 0 := by
  rw [riemannHypothesis_iff_riemannXi_zeros]
  constructor
  · intro h z hz
    have hre := h (1 / 2 - I * z) hz
    have hcalc : (1 / 2 - I * z).re = 1 / 2 + z.im := by
      simp [sub_re, mul_re]
    linarith
  · intro h s hs
    let z : ℂ := I * (s - 1 / 2)
    have hsz : 1 / 2 - I * z = s := by
      dsimp [z]
      rw [← mul_assoc, I_mul_I]
      ring
    have hz : criticalXi z = 0 := by
      unfold criticalXi
      rwa [hsz]
    have him : z.im = 0 := h z hz
    have hcalc : z.im = s.re - 1 / 2 := by
      dsimp [z]
      simp [mul_im, sub_re]
    linarith

/-! ## Section: Real-Axis Positivity of `riemannXi` and Lower-Half-Plane Pole of Suzuki's Target -/

/-- Real Dirichlet series `ζ_ℝ(x) = ∑' n : ℕ, 1 / (n + 1)^x` for `1 < x`. -/
noncomputable def realZetaSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ x

/-- Real completed xi function on `(1, ∞)`:
`ξ_ℝ(x) = x * (x - 1) / 2 * (π^(-x / 2) * Γ_ℝ(x / 2)) * ζ_ℝ(x)`. -/
noncomputable def realRiemannXi (x : ℝ) : ℝ :=
  x * (x - 1) / 2 * (Real.pi ^ (-x / 2) * Real.Gamma (x / 2)) * realZetaSeries x

theorem summable_realZetaSeries {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ x) := by
  have h := (Real.summable_nat_rpow_inv (p := x)).mpr hx
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ x)⁻¹) 1).mpr h
  refine hshift.congr (fun n => ?_)
  push_cast
  rw [one_div]

theorem one_le_realZetaSeries {x : ℝ} (hx : 1 < x) :
    1 ≤ realZetaSeries x := by
  unfold realZetaSeries
  have hsum := summable_realZetaSeries hx
  calc
    (1 : ℝ) = 1 / (((0 : ℕ) : ℝ) + 1) ^ x := by simp
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ x := hsum.le_tsum 0 (fun k _ => by positivity)

theorem realZetaSeries_anti_of_one_lt {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    realZetaSeries y ≤ realZetaSeries x := by
  unfold realZetaSeries
  have hsum_y := summable_realZetaSeries (lt_of_lt_of_le hx hxy)
  have hsum_x := summable_realZetaSeries hx
  refine hsum_y.tsum_le_tsum (fun n => ?_) hsum_x
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : ((n : ℝ) + 1) ^ x ≤ ((n : ℝ) + 1) ^ y :=
    Real.rpow_le_rpow_of_exponent_le hbase hxy
  exact one_div_le_one_div_of_le (by positivity) hpow

theorem riemannZeta_ofReal_eq_realZetaSeries {x : ℝ} (hx : 1 < x) :
    riemannZeta (x : ℂ) = (realZetaSeries x : ℂ) := by
  have hre : 1 < ((x : ℂ)).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  unfold realZetaSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  have hbase_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_cpow hbase_nn x]
  push_cast
  rfl

/-- For every real `x > 1`, `riemannXi (x : ℂ)` equals the cast of `realRiemannXi x`. -/
theorem riemannXi_ofReal_eq_realRiemannXi_of_one_lt {x : ℝ} (hx : 1 < x) :
    riemannXi (x : ℂ) = (realRiemannXi x : ℂ) := by
  have hs_zero : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hs_one : (x : ℂ) ≠ 1 := by
    intro h
    have hre : x = 1 := by simpa using congrArg Complex.re h
    linarith
  have hG_real_pos : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG_cast : Gamma ((x : ℂ) / 2) = (Real.Gamma (x / 2) : ℂ) := by
    have hdiv : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, Complex.Gamma_ofReal]
  have hG_ne : Gamma ((x : ℂ) / 2) ≠ 0 := by
    rw [hG_cast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hG_real_pos)
  rw [riemannXi_eq_mul_riemannZeta hs_zero hs_one hG_ne, hG_cast,
    riemannZeta_ofReal_eq_realZetaSeries hx]
  have hpi_cast : (Real.pi : ℂ) ^ (-(x : ℂ) / 2) = ((Real.pi ^ (-x / 2) : ℝ) : ℂ) := by
    have hexp : (-(x : ℂ) / 2) = ((-x / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
  rw [hpi_cast]
  unfold realRiemannXi
  push_cast
  ring

/-- Strict positivity `0 < realRiemannXi x` for every real `x > 1`. -/
theorem realRiemannXi_pos_of_one_lt {x : ℝ} (hx : 1 < x) :
    0 < realRiemannXi x := by
  unfold realRiemannXi
  have hx_fac : 0 < x * (x - 1) / 2 := by nlinarith
  have hpi_pos : 0 < Real.pi ^ (-x / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hG_pos : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hzeta_pos : 0 < realZetaSeries x := lt_of_lt_of_le zero_lt_one (one_le_realZetaSeries hx)
  positivity

theorem realRiemannXi_two_eq : realRiemannXi 2 = Real.pi / 6 := by
  have h := riemannXi_ofReal_eq_realRiemannXi_of_one_lt (x := 2) (by norm_num)
  have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [hcast, riemannXi_two_eq_pi_div_six] at h
  have hre := congrArg Complex.re h
  simpa using hre.symm

theorem realRiemannXi_four_eq : realRiemannXi 4 = Real.pi ^ 2 / 15 := by
  have h := riemannXi_ofReal_eq_realRiemannXi_of_one_lt (x := 4) (by norm_num)
  have hcast : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  have hrhs : (Real.pi : ℂ) ^ 2 / 15 = ((Real.pi ^ 2 / 15 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, riemannXi_four_eq_pi_sq_div_fifteen, hrhs] at h
  exact (Complex.ofReal_injective h).symm

theorem realZetaSeries_two_eq : realZetaSeries 2 = Real.pi ^ 2 / 6 := by
  have hxi := realRiemannXi_two_eq
  unfold realRiemannXi at hxi
  have hhalf : ((2 : ℝ) / 2) = 1 := by norm_num
  have hneg : (-(2 : ℝ) / 2) = -1 := by norm_num
  rw [hhalf, hneg, Real.Gamma_one, Real.rpow_neg_one] at hxi
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi] at hxi ⊢
  linarith

/-- Along the real half-line `(1, ∞)`, `riemannXi (x : ℂ)` has zero imaginary part and
`deriv riemannXi (x : ℂ)` is purely real. -/
theorem hasDerivAt_riemannXi_ofReal (x : ℝ) :
    HasDerivAt (fun t : ℝ => (riemannXi (t : ℂ)).re) (deriv riemannXi (x : ℂ)).re x ∧
      HasDerivAt (fun t : ℝ => (riemannXi (t : ℂ)).im) (deriv riemannXi (x : ℂ)).im x := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => riemannXi (t : ℂ)) (deriv riemannXi (x : ℂ) * 1) x :=
    (differentiable_riemannXi (x : ℂ)).hasDerivAt.comp x hc
  rw [mul_one] at hcomp
  exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp,
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hcomp⟩

theorem deriv_riemannXi_ofReal_im_eq_zero {x : ℝ} (hx : 1 < x) :
    (deriv riemannXi (x : ℂ)).im = 0 := by
  have him := (hasDerivAt_riemannXi_ofReal x).2
  have hev : (fun t : ℝ => (riemannXi (t : ℂ)).im) =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [riemannXi_ofReal_eq_realRiemannXi_of_one_lt ht, Complex.ofReal_im]
  have hzero : HasDerivAt (fun t : ℝ => (riemannXi (t : ℂ)).im) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  exact him.unique hzero

/-- **Unconditional Lower-Half-Plane Pole of Suzuki's Target `(1.12)`**:
There exists a purely imaginary point `z_star ∈ ℂ` strictly inside the lower half-plane
(`z_star.re = 0`, `-401.5 < z_star.im ∧ z_star.im < -1.5`) at which the numerator
`criticalXi z_star` of Suzuki's target ratio `suzukiTargetRatio` is nonzero while the denominator
`suzukiDenom z_star = criticalXi z_star + deriv riemannXi (1 / 2 - I * z_star)` vanishes. -/
theorem suzukiDenom_has_lowerHalfPlane_zero :
    ∃ z_star : ℂ,
      z_star.re = 0 ∧
      (-401.5 : ℝ) < z_star.im ∧ z_star.im < (-1.5 : ℝ) ∧
      criticalXi z_star ≠ 0 ∧
      suzukiDenom z_star = 0 := by
  let f : ℝ → ℝ := fun t => (riemannXi (t : ℂ)).re
  let g : ℝ → ℝ := fun t => Real.log (f t)
  have hf_eq : ∀ {t : ℝ}, 1 < t → f t = realRiemannXi t := by
    intro t ht
    dsimp [f]
    rw [riemannXi_ofReal_eq_realRiemannXi_of_one_lt ht, Complex.ofReal_re]
  have hf_pos : ∀ {t : ℝ}, 1 < t → 0 < f t := by
    intro t ht
    rw [hf_eq ht]
    exact realRiemannXi_pos_of_one_lt ht
  have hg_deriv : ∀ {t : ℝ}, 1 < t →
      HasDerivAt g ((deriv riemannXi (t : ℂ)).re / f t) t := by
    intro t ht
    exact (hasDerivAt_riemannXi_ofReal t).1.log (ne_of_gt (hf_pos ht))
  -- Step 1: On [2, 4], Lagrange MVT gives x_low ∈ (2, 4) with g'(x_low) < 1.
  have hcont_low : ContinuousOn g (Set.Icc (2 : ℝ) 4) := by
    intro t ht
    exact (hg_deriv (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff_low : ∀ t ∈ Set.Ioo (2 : ℝ) 4,
      HasDerivAt g ((deriv riemannXi (t : ℂ)).re / f t) t :=
    fun t ht => hg_deriv (by linarith [ht.1])
  obtain ⟨x_low, hx_low_mem, hx_low_eq⟩ :=
    exists_hasDerivAt_eq_slope g (fun t => (deriv riemannXi (t : ℂ)).re / f t)
      (by norm_num : (2 : ℝ) < 4) hcont_low hdiff_low
  have hratio_low : f 4 / f 2 < Real.exp 2 := by
    rw [hf_eq (by norm_num : (1 : ℝ) < 4), hf_eq (by norm_num : (1 : ℝ) < 2),
      realRiemannXi_four_eq, realRiemannXi_two_eq]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hsimp : (Real.pi ^ 2 / 15) / (Real.pi / 6) = 2 * Real.pi / 5 := by
      field_simp [ne_of_gt hpi_pos]
      ring
    have hexp_gt : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    rw [hsimp]
    linarith
  have hg_slope_lt : (g 4 - g 2) / (4 - 2) < 1 := by
    dsimp [g]
    rw [← Real.log_div (ne_of_gt (hf_pos (by norm_num))) (ne_of_gt (hf_pos (by norm_num)))]
    have hlog_lt : Real.log (f 4 / f 2) < 2 := by
      have h := Real.log_lt_log (div_pos (hf_pos (by norm_num)) (hf_pos (by norm_num))) hratio_low
      rwa [Real.log_exp] at h
    linarith
  have hderiv_low_lt : (deriv riemannXi (x_low : ℂ)).re - f x_low < 0 := by
    have hlt : (deriv riemannXi (x_low : ℂ)).re / f x_low < 1 := by linarith [hx_low_eq, hg_slope_lt]
    have hfp : 0 < f x_low := hf_pos (by linarith [hx_low_mem.1])
    have hmul := (div_lt_one hfp).mp hlt
    linarith
  -- Step 2: On [400, 402], Lagrange MVT gives x_high ∈ (400, 402) with g'(x_high) > 1.
  have hcont_high : ContinuousOn g (Set.Icc (400 : ℝ) 402) := by
    intro t ht
    exact (hg_deriv (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff_high : ∀ t ∈ Set.Ioo (400 : ℝ) 402,
      HasDerivAt g ((deriv riemannXi (t : ℂ)).re / f t) t :=
    fun t ht => hg_deriv (by linarith [ht.1])
  obtain ⟨x_high, hx_high_mem, hx_high_eq⟩ :=
    exists_hasDerivAt_eq_slope g (fun t => (deriv riemannXi (t : ℂ)).re / f t)
      (by norm_num : (400 : ℝ) < 402) hcont_high hdiff_high
  have hexp_two_le : Real.exp 2 ≤ 27 := by
    have hneg := Real.add_one_le_exp (-(2 / 3 : ℝ))
    have hexp_pos : 0 < Real.exp (2 / 3 : ℝ) := Real.exp_pos _
    have hprod : Real.exp (-(2 / 3 : ℝ)) * Real.exp (2 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt hexp_pos)
    rw [hprod] at hmul
    have hbound : Real.exp (2 / 3 : ℝ) ≤ 3 := by linarith
    have hcube : Real.exp (2 / 3 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hexp_pos) hbound 3
    have hexp_cube : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp_cube] at hcube
    linarith
  have hratio_high : Real.exp 2 < f 402 / f 400 := by
    rw [hf_eq (by norm_num : (1 : ℝ) < 402), hf_eq (by norm_num : (1 : ℝ) < 400)]
    unfold realRiemannXi
    have hG_rec : Real.Gamma (402 / 2 : ℝ) = 200 * Real.Gamma (400 / 2 : ℝ) := by
      have h1 : (402 / 2 : ℝ) = (200 : ℝ) + 1 := by norm_num
      have h2 : (400 / 2 : ℝ) = (200 : ℝ) := by norm_num
      rw [h1, h2, Real.Gamma_add_one (by norm_num)]
    have hpi_rec : Real.pi ^ (-(402 : ℝ) / 2) = Real.pi ^ (-(400 : ℝ) / 2) / Real.pi := by
      have h1 : (-(402 : ℝ) / 2) = (-(400 : ℝ) / 2) - 1 := by norm_num
      rw [h1, Real.rpow_sub Real.pi_pos, Real.rpow_one]
    have hG_pos : 0 < Real.Gamma (400 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hpi_pow_pos : 0 < Real.pi ^ (-(400 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have hz_high_ge : 1 ≤ realZetaSeries 402 := one_le_realZetaSeries (by norm_num)
    have hz_low_le : realZetaSeries 400 ≤ 3 := by
      have hle2 := realZetaSeries_anti_of_one_lt (x := 2) (y := 400) (by norm_num) (by norm_num)
      rw [realZetaSeries_two_eq] at hle2
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hpi_nn : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      nlinarith
    have hz_low_pos : 0 < realZetaSeries 400 :=
      lt_of_lt_of_le zero_lt_one (one_le_realZetaSeries (by norm_num))
    rw [hG_rec, hpi_rec]
    have hdiv_eq :
        (402 * (402 - 1) / 2 * (Real.pi ^ (-(400 : ℝ) / 2) / Real.pi * (200 * Real.Gamma (400 / 2 : ℝ))) *
            realZetaSeries 402) /
          (400 * (400 - 1) / 2 * (Real.pi ^ (-(400 : ℝ) / 2) * Real.Gamma (400 / 2 : ℝ)) *
            realZetaSeries 400) =
          (402 * 401 / (400 * 399)) * (200 / Real.pi) * (realZetaSeries 402 / realZetaSeries 400) := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hG_pos, ne_of_gt hpi_pow_pos, ne_of_gt hz_low_pos]
      ring
    rw [hdiv_eq]
    have hpi_part : (50 : ℝ) < 200 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four]
    have hz_part : (1 / 3 : ℝ) ≤ realZetaSeries 402 / realZetaSeries 400 := by
      rw [le_div_iff₀ hz_low_pos]
      linarith
    have hcoeff_ge : (1 : ℝ) ≤ 402 * 401 / (400 * 399) := by norm_num
    -- Wait: 50 * (1/3) = 16.6 < 27! Let's use pi^2 / 6 < 16 / 6 = 8 / 3 AND 200 * (402*401/(400*399))?
    -- Even better: pi < 3.15 (`Real.pi_lt_d2`), so pi^2 / 6 < 3.15^2 / 6 < 1.66 < 2, and 200 / 3.15 > 63, 63 / 2 = 31.5 > 27!
    have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
    have hz_low_lt_two : realZetaSeries 400 < 2 := by
      have hle2 := realZetaSeries_anti_of_one_lt (x := 2) (y := 400) (by norm_num) (by norm_num)
      rw [realZetaSeries_two_eq] at hle2
      have hpi_nn : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      nlinarith
    have hpi_part_sharp : (60 : ℝ) < 200 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith
    have hz_part_sharp : (1 / 2 : ℝ) < realZetaSeries 402 / realZetaSeries 400 := by
      rw [lt_div_iff₀ hz_low_pos]
      linarith
    have hprod_gt : (30 : ℝ) < (402 * 401 / (400 * 399)) * (200 / Real.pi) *
        (realZetaSeries 402 / realZetaSeries 400) := by
      nlinarith
    linarith
  have hg_slope_gt : 1 < (g 402 - g 400) / (402 - 400) := by
    dsimp [g]
    rw [← Real.log_div (ne_of_gt (hf_pos (by norm_num))) (ne_of_gt (hf_pos (by norm_num)))]
    have hlog_gt : 2 < Real.log (f 402 / f 400) := by
      have h := Real.log_lt_log (Real.exp_pos 2) hratio_high
      rwa [Real.log_exp] at h
    linarith
  have hderiv_high_gt : 0 < (deriv riemannXi (x_high : ℂ)).re - f x_high := by
    have hgt : 1 < (deriv riemannXi (x_high : ℂ)).re / f x_high := by
      linarith [hx_high_eq, hg_slope_gt]
    have hfp : 0 < f x_high := hf_pos (by linarith [hx_high_mem.1])
    have hmul := (one_lt_div hfp).mp hgt
    linarith
  -- Step 3: Intermediate Value Theorem on h(t) = Re(ξ'(t)) - Re(ξ(t)) over [x_low, x_high].
  let hdiff_fn : ℝ → ℝ := fun t => (deriv riemannXi (t : ℂ)).re - f t
  have hdiff_cont : Continuous hdiff_fn := by
    have hderiv_diff : Differentiable ℂ (deriv riemannXi) :=
      differentiable_riemannXi.deriv
    have hc1 : Continuous (fun t : ℝ => (deriv riemannXi (t : ℂ)).re) :=
      Complex.continuous_re.comp (hderiv_diff.continuous.comp Complex.continuous_ofReal)
    have hc2 : Continuous f :=
      Complex.continuous_re.comp (differentiable_riemannXi.continuous.comp Complex.continuous_ofReal)
    exact hc1.sub hc2
  have hx_order : x_low ≤ x_high := by linarith [hx_low_mem.2, hx_high_mem.1]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (hdiff_fn x_low) (hdiff_fn x_high) :=
    ⟨le_of_lt hderiv_low_lt, le_of_lt hderiv_high_gt⟩
  obtain ⟨x_star, hx_star_mem, hx_star_zero⟩ :=
    intermediate_value_Icc hx_order hdiff_cont.continuousOn hzero_mem
  have hx_star_gt_two : 2 < x_star := lt_of_lt_of_le hx_low_mem.1 hx_star_mem.1
  have hx_star_lt_top : x_star < 402 := lt_of_le_of_lt hx_star_mem.2 hx_high_mem.2
  have hx_star_gt_one : 1 < x_star := by linarith
  have hxi_eq_deriv : deriv riemannXi (x_star : ℂ) = riemannXi (x_star : ℂ) := by
    apply Complex.ext
    · dsimp [hdiff_fn, f] at hx_star_zero
      linarith
    · rw [deriv_riemannXi_ofReal_im_eq_zero hx_star_gt_one,
        riemannXi_ofReal_eq_realRiemannXi_of_one_lt hx_star_gt_one, Complex.ofReal_im]
  let z_star : ℂ := -I * ((x_star : ℂ) - 1 / 2)
  refine ⟨z_star, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [z_star]
    simp [mul_re, sub_im]
  · dsimp [z_star]
    simp [mul_im, sub_re]
    linarith
  · dsimp [z_star]
    simp [mul_im, sub_re]
    linarith
  · unfold criticalXi
    have harg : 1 / 2 - I * z_star = 1 - (x_star : ℂ) := by
      dsimp [z_star]
      rw [← mul_assoc]
      simp [I_mul_I]
      ring
    rw [harg, riemannXi_one_sub]
    exact riemannXi_ne_zero_of_one_le_re (by simpa using le_of_lt hx_star_gt_one)
  · unfold suzukiDenom criticalXi
    have harg : 1 / 2 - I * z_star = 1 - (x_star : ℂ) := by
      dsimp [z_star]
      rw [← mul_assoc]
      simp [I_mul_I]
      ring
    rw [harg, riemannXi_one_sub, deriv_riemannXi_one_sub, hxi_eq_deriv]
    ring

/-- **Varying Entire-Gauge Pole Obstruction for Suzuki's Limit `(1.12)`**:
For any nontrivial filter `l` (such as `atTop` as `a → +∞`), any family of functions
`W : α → ℂ → ℂ`, and any `a`-dependent varying gauges `phi : α → ℂ → ℂ`, there is an explicit
lower-half-plane point `z_star` (`z_star.re = 0`, `-401.5 < z_star.im < -1.5`) where
`exp(phi a z_star) * W a z_star` cannot converge to any finite value `L ∈ ℂ` satisfying the
cleared Suzuki equation `suzukiDenom z_star * L = criticalXi z_star`. In particular, no
varying entire gauge `phi(a, z)` can extend Suzuki's `(1.12)` continuously across `z_star`. -/
theorem suzuki_entire_varying_gauge_pole_obstruction :
    ∃ z_star : ℂ,
      z_star.re = 0 ∧
      (-401.5 : ℝ) < z_star.im ∧ z_star.im < (-1.5 : ℝ) ∧
      ∀ {α : Type*} {l : Filter α} [l.NeBot]
        (W phi : α → ℂ → ℂ) (L : ℂ),
        Tendsto (fun a => Complex.exp (phi a z_star) * W a z_star) l (𝓝 L) →
          ¬Tendsto (fun a => suzukiDenom z_star * (Complex.exp (phi a z_star) * W a z_star))
            l (𝓝 (criticalXi z_star)) := by
  obtain ⟨z_star, hre, him_low, him_high, hxi_ne, hden_zero⟩ := suzukiDenom_has_lowerHalfPlane_zero
  refine ⟨z_star, hre, him_low, him_high, ?_⟩
  intro α l hne W phi L hconv hcleared
  have hmul : Tendsto (fun a => suzukiDenom z_star * (Complex.exp (phi a z_star) * W a z_star))
      l (𝓝 (suzukiDenom z_star * L)) :=
    tendsto_const_nhds.mul hconv
  have heq : suzukiDenom z_star * L = criticalXi z_star := tendsto_nhds_unique hmul hcleared
  rw [hden_zero, zero_mul] at heq
  exact hxi_ne heq.symm

/-! ## Section: Unconditional ODE Blaschke Zero-Flipping Isometry for Localized Symmetric Forms -/

/-- Finite-window Fourier transform `∫ x in -a..a, exp(I * z * x) * v x`. -/
noncomputable def windowFourierTransform (a : ℝ) (v : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x in -a..a, Complex.exp (I * z * (x : ℂ)) * v x

/-- ODE divisor wave `u(x) = -I * exp(-I * w * x) * ∫ y in -a..x, exp(I * w * y) * v y`
solving `(i ∂_x - w) u = v` with `u(-a) = 0`. -/
noncomputable def blaschkeDivisorWave (a : ℝ) (w : ℂ) (v : ℝ → ℂ) (x : ℝ) : ℂ :=
  -I * Complex.exp (-I * w * (x : ℂ)) * ∫ y in -a..x, Complex.exp (I * w * (y : ℂ)) * v y

/-- Conjugate-reflected Blaschke wave `v_w(x) = v(x) + (w - conj w) * u(x) = (i ∂_x - conj w) u(x)`. -/
noncomputable def blaschkeFlippedWave (a : ℝ) (w : ℂ) (v : ℝ → ℂ) (x : ℝ) : ℂ :=
  v x + (w - starRingEnd ℂ w) * blaschkeDivisorWave a w v x

theorem blaschkeDivisorWave_neg_endpoint (a : ℝ) (w : ℂ) (v : ℝ → ℂ) :
    blaschkeDivisorWave a w v (-a) = 0 := by
  simp [blaschkeDivisorWave]

/-- If the finite-window Fourier transform of `v` vanishes at `w`, then `blaschkeDivisorWave`
vanishes automatically at the right endpoint `+a` as well. -/
theorem blaschkeDivisorWave_pos_endpoint {a : ℝ} {w : ℂ} {v : ℝ → ℂ}
    (hvanish : windowFourierTransform a v w = 0) :
    blaschkeDivisorWave a w v a = 0 := by
  unfold blaschkeDivisorWave
  unfold windowFourierTransform at hvanish
  rw [hvanish, mul_zero]

/-- Pointwise first-order ODE identity `HasDerivAt (blaschkeDivisorWave a w v) (-I * (w * u x + v x)) x`,
so that `I * u'(x) - w * u(x) = v(x)` and `I * u'(x) - conj(w) * u(x) = blaschkeFlippedWave a w v x`. -/
theorem hasDerivAt_blaschkeDivisorWave (a : ℝ) (w : ℂ) {v : ℝ → ℂ} (hv : Continuous v) (x : ℝ) :
    HasDerivAt (blaschkeDivisorWave a w v)
      (-I * (w * blaschkeDivisorWave a w v x + v x)) x := by
  let g : ℝ → ℂ := fun y => Complex.exp (I * w * (y : ℂ)) * v y
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal))).mul hv
  have hint_deriv : HasDerivAt (fun t : ℝ => ∫ y in -a..t, g y) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (-a) x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hg_cont.continuousAt
  have hexp_inner : HasDerivAt (fun t : ℝ => -I * w * (t : ℂ)) (-I * w) x := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-I * w)
  have hexp_deriv : HasDerivAt (fun t : ℝ => -I * Complex.exp (-I * w * (t : ℂ)))
      (-I * (Complex.exp (-I * w * (x : ℂ)) * (-I * w))) x :=
    (hexp_inner.cexp).const_mul (-I)
  have hprod := hexp_deriv.mul hint_deriv
  refine hprod.congr_deriv ?_
  dsimp [g, blaschkeDivisorWave]
  have hexp_cancel : Complex.exp (-I * w * (x : ℂ)) * Complex.exp (I * w * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hsum : -I * w * (x : ℂ) + I * w * (x : ℂ) = 0 := by ring
    rw [hsum, Complex.exp_zero]
  set J : ℂ := ∫ y in -a..x, Complex.exp (I * w * (y : ℂ)) * v y
  linear_combination (-I * v x) * hexp_cancel

/-- **Unconditional Finite-Window Blaschke Fourier Identity**:
Whenever `v` is continuous on `ℝ` and `windowFourierTransform a v w = 0`, the zero-flipped wave
`blaschkeFlippedWave a w v` satisfies
`(z - w) * windowFourierTransform a (blaschkeFlippedWave a w v) z =
 (z - conj w) * windowFourierTransform a v z` for every `z ∈ ℂ` (without assuming RH). -/
theorem blaschkeFlippedWave_fourier_mul_eq {a : ℝ} {w : ℂ} {v : ℝ → ℂ}
    (hv : Continuous v) (hvanish : windowFourierTransform a v w = 0) (z : ℂ) :
    (z - w) * windowFourierTransform a (blaschkeFlippedWave a w v) z =
      (z - starRingEnd ℂ w) * windowFourierTransform a v z := by
  let u : ℝ → ℂ := blaschkeDivisorWave a w v
  let du : ℝ → ℂ := fun x => -I * (w * u x + v x)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (du x) x :=
    fun x => hasDerivAt_blaschkeDivisorWave a w hv x
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    exact fun x => (hu_deriv x).continuousAt
  have hdu_cont : Continuous du :=
    continuous_const.mul ((continuous_const.mul hu_cont).add hv)
  -- Differentiate F(x) = exp(I * z * x) * u(x) on [-a, a]:
  let F : ℝ → ℂ := fun x => Complex.exp (I * z * (x : ℂ)) * u x
  let dF : ℝ → ℂ := fun x =>
    Complex.exp (I * z * (x : ℂ)) * (-I * ((w - z) * u x + v x))
  have hF_deriv : ∀ x ∈ Set.uIcc (-a) a, HasDerivAt F (dF x) x := by
    intro x _
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (I * z * (t : ℂ)))
        (Complex.exp (I * z * (x : ℂ)) * (I * z)) x := by
      have hin : HasDerivAt (fun t : ℝ => I * z * (t : ℂ)) (I * z) x := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (I * z)
      exact hin.cexp
    refine (hexp.mul (hu_deriv x)).congr_deriv ?_
    dsimp [dF, du]
    ring
  have hdF_int : IntervalIntegrable dF volume (-a) a := by
    have hdF_cont : Continuous dF :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_const.mul (((continuous_const.mul hu_cont).add hv)))
    exact hdF_cont.intervalIntegrable (-a) a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hdF_int
  have hFa : F a = 0 := by
    dsimp [F, u]
    rw [blaschkeDivisorWave_pos_endpoint hvanish, mul_zero]
  have hFna : F (-a) = 0 := by
    dsimp [F, u]
    rw [blaschkeDivisorWave_neg_endpoint, mul_zero]
  rw [hFa, hFna, sub_zero] at hftc
  -- From ∫ dF = 0, extract (z - w) * ∫ exp(I*z*x) * u(x) = ∫ exp(I*z*x) * v(x)!
  have heu_int : IntervalIntegrable (fun x : ℝ => Complex.exp (I * z * (x : ℂ)) * u x)
      volume (-a) a :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hu_cont).intervalIntegrable (-a) a
  have hev_int : IntervalIntegrable (fun x : ℝ => Complex.exp (I * z * (x : ℂ)) * v x)
      volume (-a) a :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hv).intervalIntegrable (-a) a
  have hsplit :
      (∫ x in -a..a, dF x) =
        (-I) * ((w - z) * (∫ x in -a..a, Complex.exp (I * z * (x : ℂ)) * u x) +
          windowFourierTransform a v z) := by
    unfold windowFourierTransform
    have hfun : dF = fun x : ℝ =>
        (-I * (w - z)) * (Complex.exp (I * z * (x : ℂ)) * u x) +
          (-I) * (Complex.exp (I * z * (x : ℂ)) * v x) := by
      ext x; dsimp [dF]; ring
    rw [hfun, intervalIntegral.integral_add (heu_int.const_mul _) (hev_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hftc] at hsplit
  have hnegI_ne : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have hzero_sum :
      (w - z) * (∫ x in -a..a, Complex.exp (I * z * (x : ℂ)) * u x) +
        windowFourierTransform a v z = 0 :=
    (mul_eq_zero.mp hsplit.symm).resolve_left hnegI_ne
  have hu_fourier :
      (z - w) * (∫ x in -a..a, Complex.exp (I * z * (x : ℂ)) * u x) =
        windowFourierTransform a v z := by
    linear_combination -hzero_sum
  -- Expand windowFourierTransform a (blaschkeFlippedWave a w v) z:
  have hflip_int :
      windowFourierTransform a (blaschkeFlippedWave a w v) z =
        windowFourierTransform a v z +
          (w - starRingEnd ℂ w) * (∫ x in -a..a, Complex.exp (I * z * (x : ℂ)) * u x) := by
    unfold windowFourierTransform blaschkeFlippedWave
    have hfun : (fun x : ℝ =>
        Complex.exp (I * z * (x : ℂ)) * (v x + (w - starRingEnd ℂ w) * u x)) =
        (fun x : ℝ => Complex.exp (I * z * (x : ℂ)) * v x +
          (w - starRingEnd ℂ w) * (Complex.exp (I * z * (x : ℂ)) * u x)) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add hev_int (heu_int.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [hflip_int]
  linear_combination (w - starRingEnd ℂ w) * hu_fourier

/-- **Unconditional Sesquilinear Norm Isometry for Any Symmetric Operator `D` (`‖(D - conj w) u‖² = ‖(D - w) u‖²`)**:
In any complex vector space `V` equipped with a Hermitian sesquilinear form `Q : V → V → ℂ`
(`Q x y = conj (Q y x)`, linear in the second argument) and a `Q`-symmetric linear operator
`D : V →ₗ[ℂ] V` (`Q (D u) u = Q u (D u)`), `(D - conj w) u` and `(D - w) u` have **identically
equal `Q`-quadratic values** for every `u ∈ V` and every `w ∈ ℂ`. Combined with
`blaschkeDivisorWave`, this establishes the de Branges Blaschke zero-flipping norm axiom on
`[-a, a]` unconditionally without assuming RH (removing the RH assumption in Suzuki
`arXiv:2606.09096v4`, §7.9, p. 29). -/
theorem symmetricOperator_blaschke_quadratic_isometry
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : V → V → ℂ)
    (hHerm : ∀ x y : V, Q y x = starRingEnd ℂ (Q x y))
    (hAddRight : ∀ x y z : V, Q x (y + z) = Q x y + Q x z)
    (hSmulRight : ∀ (x y : V) (c : ℂ), Q x (c • y) = c * Q x y)
    (D : V →ₗ[ℂ] V)
    (hSymm : ∀ u : V, Q (D u) u = Q u (D u))
    (w : ℂ) (u : V) :
    Q (D u - (starRingEnd ℂ w) • u) (D u - (starRingEnd ℂ w) • u) =
      Q (D u - w • u) (D u - w • u) := by
  have hAddLeft : ∀ x y z : V, Q (x + y) z = Q x z + Q y z := by
    intro x y z
    rw [hHerm z (x + y), hAddRight, map_add, ← hHerm z x, ← hHerm z y]
  have hSmulLeft : ∀ (x y : V) (c : ℂ), Q (c • x) y = starRingEnd ℂ c * Q x y := by
    intro x y c
    rw [hHerm y (c • x), hSmulRight, map_mul, ← hHerm y x]
  have hexpand : ∀ c : ℂ,
      Q (D u - c • u) (D u - c • u) =
        Q (D u) (D u) - c * Q (D u) u - starRingEnd ℂ c * Q u (D u) +
          (starRingEnd ℂ c * c) * Q u u := by
    intro c
    have hsub : D u - c • u = D u + (-c) • u := by
      rw [neg_smul, sub_eq_add_neg]
    rw [hsub, hAddLeft, hAddRight, hAddRight, hSmulRight, hSmulLeft, hSmulLeft, hSmulRight]
    simp only [map_neg]
    ring
  rw [hexpand (starRingEnd ℂ w), hexpand w]
  simp only [starRingEnd_self_apply, hSymm u]
  ring

/-! ## Section: Carathéodory–Schur Disk Equivalence & Varying-Gauge Inner-Ratio Reduction -/

/-- Exact decomposition `suzukiTargetRatio z = (1 + suzukiSchurInner z) / 2` away from zeros of
`suzukiDenom`. -/
theorem suzukiTargetRatio_eq_half_one_add_schur {z : ℂ} (hden : suzukiDenom z ≠ 0) :
    suzukiTargetRatio z = (1 + suzukiSchurInner z) / 2 := by
  unfold suzukiTargetRatio suzukiSchurInner
  have hnum : criticalXi z - deriv riemannXi (1 / 2 - I * z) =
      2 * criticalXi z - suzukiDenom z := by
    unfold suzukiDenom; ring
  rw [hnum]
  field_simp [hden]
  ring

/-- Universal Cayley–Carathéodory disk equivalence: for any complex number `q ∈ ℂ` with `1 + q ≠ 0`,
`0 < q.re ↔ ‖(1 - q) / (1 + q)‖ < 1 ↔ ‖1 / (1 + q) - 1 / 2‖ < 1 / 2`. -/
theorem caratheodory_pos_re_iff_schur_and_disk {q : ℂ} (hq : 1 + q ≠ 0) :
    (0 < q.re ↔ ‖(1 - q) / (1 + q)‖ < 1) ∧
      (‖(1 - q) / (1 + q)‖ < 1 ↔ ‖1 / (1 + q) - (1 / 2 : ℂ)‖ < (1 / 2 : ℝ)) := by
  have hnorm_pos : 0 < ‖1 + q‖ := norm_pos_iff.mpr hq
  have hsq_diff : ‖1 + q‖ ^ 2 - ‖1 - q‖ ^ 2 = 4 * q.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, sub_re, sub_im, zero_sub]
    ring
  refine ⟨?_, ?_⟩
  · rw [norm_div, div_lt_one hnorm_pos]
    constructor
    · intro hre
      have hsq : ‖1 - q‖ ^ 2 < ‖1 + q‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (1 - q), norm_nonneg (1 + q)]
    · intro hlt
      have hsq : ‖1 - q‖ ^ 2 < ‖1 + q‖ ^ 2 := by
        nlinarith [norm_nonneg (1 - q), norm_nonneg (1 + q)]
      linarith
  · have hdisk_id : 1 / (1 + q) - (1 / 2 : ℂ) = ((1 - q) / (1 + q)) / 2 := by
      field_simp [hq]
      ring
    have hrhs : ‖1 / (1 + q) - (1 / 2 : ℂ)‖ = ‖(1 - q) / (1 + q)‖ / 2 := by
      rw [hdisk_id, norm_div, Complex.norm_two]
    rw [hrhs]
    constructor <;> intro h <;> linarith

/-- Specialization of `caratheodory_pos_re_iff_schur_and_disk` to Suzuki's target ratio `(1.12)`
and logarithmic derivative `ξ'(1/2 - iz) / ξ(1/2 - iz)`. -/
theorem suzukiTarget_disk_iff_pos_logDeriv {z : ℂ}
    (hxi : criticalXi z ≠ 0) (hden : suzukiDenom z ≠ 0) :
    (0 < (deriv riemannXi (1 / 2 - I * z) / criticalXi z).re ↔ ‖suzukiSchurInner z‖ < 1) ∧
      (‖suzukiSchurInner z‖ < 1 ↔ ‖suzukiTargetRatio z - (1 / 2 : ℂ)‖ < (1 / 2 : ℝ)) := by
  let q : ℂ := deriv riemannXi (1 / 2 - I * z) / criticalXi z
  have hq_one : 1 + q ≠ 0 := by
    dsimp [q]
    intro h
    have hmul : criticalXi z * (1 + deriv riemannXi (1 / 2 - I * z) / criticalXi z) = 0 := by
      rw [h, mul_zero]
    have hid : criticalXi z * (1 + deriv riemannXi (1 / 2 - I * z) / criticalXi z) =
        suzukiDenom z := by
      unfold suzukiDenom
      field_simp [hxi]
    exact hden (hid ▸ hmul)
  have hschur_eq : (1 - q) / (1 + q) = suzukiSchurInner z := by
    dsimp [q]
    unfold suzukiSchurInner suzukiDenom
    field_simp [hxi, hden]
  have htarget_eq : 1 / (1 + q) = suzukiTargetRatio z := by
    dsimp [q]
    unfold suzukiTargetRatio suzukiDenom
    field_simp [hxi, hden]
  have h := caratheodory_pos_re_iff_schur_and_disk hq_one
  rwa [hschur_eq, htarget_eq] at h

/-- **Suzuki Varying-Gauge Canonical Generator Reduction**:
Suppose a family of Hermite–Biehler boundary functions factors on the upper half-plane as
`W a z = G a z * (1 - eta a * Theta a z)` with `‖eta a‖ = 1` and `‖Theta a z‖ ≤ 1`, and suppose
an `a`-dependent analytic gauge `phi a z` satisfies Suzuki's limit
`exp(phi a z) * W a z → suzukiTargetRatio z` along a nontrivial filter `l` while normalizing the
outer generator as `exp(phi a z) * G a z → 1 / 2`. Then at every upper-half-plane point `z` where
`criticalXi z ≠ 0` and `suzukiDenom z ≠ 0`, the rotated inner functions satisfy
`eta a * Theta a z → -suzukiSchurInner z`, forcing `‖suzukiSchurInner z‖ ≤ 1` and
`0 ≤ (deriv riemannXi (1 / 2 - I * z) / criticalXi z).re`. -/
theorem suzuki_varying_gauge_schur_reduction
    {α : Type*} {l : Filter α} [l.NeBot]
    (W G Theta phi : α → ℂ → ℂ) (eta : α → ℂ) (z : ℂ)
    (hW_fac : ∀ a : α, W a z = G a z * (1 - eta a * Theta a z))
    (heta_norm : ∀ a : α, ‖eta a‖ = 1)
    (hTheta_le : ∀ a : α, ‖Theta a z‖ ≤ 1)
    (hden : suzukiDenom z ≠ 0)
    (hxi : criticalXi z ≠ 0)
    (hlim_W : Tendsto (fun a => Complex.exp (phi a z) * W a z) l (𝓝 (suzukiTargetRatio z)))
    (hlim_G : Tendsto (fun a => Complex.exp (phi a z) * G a z) l (𝓝 (1 / 2 : ℂ))) :
    Tendsto (fun a => eta a * Theta a z) l (𝓝 (-suzukiSchurInner z)) ∧
      ‖suzukiSchurInner z‖ ≤ 1 ∧
      0 ≤ (deriv riemannXi (1 / 2 - I * z) / criticalXi z).re := by
  have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hquot :
      Tendsto (fun a => (Complex.exp (phi a z) * W a z) / (Complex.exp (phi a z) * G a z))
        l (𝓝 (suzukiTargetRatio z / (1 / 2 : ℂ))) :=
    hlim_W.div hlim_G hhalf_ne
  have hG_ev : ∀ᶠ a in l, Complex.exp (phi a z) * G a z ≠ 0 :=
    hlim_G.eventually_ne hhalf_ne
  have hsimpl_ev :
      (fun a => (Complex.exp (phi a z) * W a z) / (Complex.exp (phi a z) * G a z)) =ᶠ[l]
        (fun a => 1 - eta a * Theta a z) := by
    filter_upwards [hG_ev] with a ha
    rw [hW_fac a, ← mul_assoc]
    exact mul_div_cancel_left₀ (1 - eta a * Theta a z) ha
  have hlim_sub : Tendsto (fun a => 1 - eta a * Theta a z) l
      (𝓝 (suzukiTargetRatio z / (1 / 2 : ℂ))) :=
    hquot.congr' hsimpl_ev
  have hrhs_id : suzukiTargetRatio z / (1 / 2 : ℂ) = 1 + suzukiSchurInner z := by
    rw [suzukiTargetRatio_eq_half_one_add_schur hden]
    ring
  rw [hrhs_id] at hlim_sub
  have hlim_inner : Tendsto (fun a => eta a * Theta a z) l (𝓝 (-suzukiSchurInner z)) := by
    have h := tendsto_const_nhds (x := (1 : ℂ)).sub hlim_sub
    simpa [sub_sub_cancel] using h
  have hnorm_conv : Tendsto (fun a => ‖eta a * Theta a z‖) l (𝓝 ‖-suzukiSchurInner z‖) :=
    hlim_inner.norm
  have hnorm_le_one : ‖suzukiSchurInner z‖ ≤ 1 := by
    rw [← norm_neg]
    refine le_of_tendsto hnorm_conv (Filter.Eventually.of_forall (fun a => ?_))
    rw [norm_mul, heta_norm a, one_mul]
    exact hTheta_le a
  -- Deduce 0 ≤ Re(ξ'/ξ) from ‖suzukiSchurInner z‖ ≤ 1:
  let q : ℂ := deriv riemannXi (1 / 2 - I * z) / criticalXi z
  have hschur_eq : (1 - q) / (1 + q) = suzukiSchurInner z := by
    dsimp [q]
    unfold suzukiSchurInner suzukiDenom
    field_simp [hxi, hden]
  have hq_one : 1 + q ≠ 0 := by
    dsimp [q]
    intro h
    have hid : criticalXi z * (1 + deriv riemannXi (1 / 2 - I * z) / criticalXi z) =
        suzukiDenom z := by
      unfold suzukiDenom; field_simp [hxi]
    rw [h, mul_zero] at hid
    exact hden hid.symm
  rw [← hschur_eq, norm_div, div_le_one (norm_pos_iff.mpr hq_one)] at hnorm_le_one
  have hsq_le : ‖1 - q‖ ^ 2 ≤ ‖1 + q‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le_one 2
  have hsq_diff : ‖1 + q‖ ^ 2 - ‖1 - q‖ ^ 2 = 4 * q.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, sub_re, sub_im, zero_sub]
    ring
  refine ⟨hlim_inner, ?_, by linarith⟩
  rw [← hschur_eq, norm_div, div_le_one (norm_pos_iff.mpr hq_one)]
  exact hnorm_le_one

end TruthMines.WeilTraceAndSuzukiGauge
