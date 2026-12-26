/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaRatio
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TruthMines.Results.BeyondEndoscopySymPower.LaurentDichotomy
public import TruthMines.Results.BeyondEndoscopySymPower.Statement
public import TruthMines.Results.BeyondEndoscopySymPower.ZetaVerticalBounds

/-!
# Completed Zeta Quotient $U(w)$, Entire Angle-Split Kernel $D_x(w)$, and Exponential Vertical Decay

This module constructs the pole-free completed zeta quotient
$$U(w) = \frac{\xi(4w)}{\xi(1 + 2w)}, \qquad \xi(s) = s(1 - s)\Lambda_0(s) - 1,$$
together with the denominator-free entire pre-Poisson split factor $D_x(w)$ and the general
archimedean Mellin–Barnes kernels `E_unit κ` and `E_angle κ x`. Using `poleFreeLFunction_ne_zero`,
`norm_logDeriv_poleFreeLFunction_le`, and `gamma_ratio_vertical_strip` from
`TruthMines.Core.NumberTheory.Analytic`, we prove:
1. `U_mellin` is analytic on `{w : ℂ | -1 / 4 < w.re}` and meromorphic on `ℂ`, with exponential
   vertical decay `O((1 + |t|)^B e^{-π |t| / 2})` uniformly on `-1 / 8 ≤ Re(w) ≤ 5 / 2`.
2. `riemannZeta` has polynomial vertical growth on every bounded vertical strip away from `s = 1`.
3. Both `E_unit κ w * G_split x₀ w` and `E_angle κ x w` are analytic on `{w | -1 / 4 < w.re}`,
   meromorphic on `{w | -2 < w.re}`, and decay like `O((1 + |t|)^B e^{-π |t| / 2})` uniformly on
   `-1 / 8 ≤ Re(w) ≤ 5 / 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology Interval ComplexConjugate
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

noncomputable section

/-! ## 1. Entire Completed Riemann Zeta $\xi(s) = s(1 - s)\Lambda_0(s) - 1$ -/

/-- Entire completed Riemann zeta function $\xi(s) = s(1 - s)\Lambda_0(s) - 1$, normalized so that
$\xi(s) = s(1 - s)\pi^{-s/2}\Gamma(s/2)\zeta(s)$ for $\operatorname{Re}(s) > 0$, $s \neq 1$, and
$\xi(0) = \xi(1) = -1$. -/
def xiEntire (s : ℂ) : ℂ :=
  s * (1 - s) * completedRiemannZeta₀ s - 1

theorem differentiable_xiEntire : Differentiable ℂ xiEntire := by
  unfold xiEntire
  exact ((differentiable_id.mul ((differentiable_const 1).sub differentiable_id)).mul
    differentiable_completedZeta₀).sub (differentiable_const 1)

theorem analyticOnNhd_xiEntire (U : Set ℂ) : AnalyticOnNhd ℂ xiEntire U :=
  fun z _ => differentiable_xiEntire.analyticAt z

@[simp] lemma xiEntire_zero : xiEntire 0 = -1 := by simp [xiEntire]

@[simp] lemma xiEntire_one : xiEntire 1 = -1 := by simp [xiEntire]

lemma xiEntire_one_sub (s : ℂ) : xiEntire (1 - s) = xiEntire s := by
  unfold xiEntire
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma xiEntire_eq_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xiEntire s = s * (1 - s) * completedRiemannZeta s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  unfold xiEntire
  rw [completedRiemannZeta_eq]
  field_simp [h0, h1s]
  ring

lemma xiEntire_eq_mul_riemannZeta_of_re_pos {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xiEntire s = s * (1 - s) * Gammaℝ s * riemannZeta s := by
  have h0 : s ≠ 0 := by intro hz; simp [hz] at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  rw [xiEntire_eq_completedRiemannZeta h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp [hG]

lemma xiEntire_conj (s : ℂ) : xiEntire (conj s) = conj (xiEntire s) := by
  have h_re_gt1 : ∀ z : ℂ, 1 < z.re → xiEntire (conj z) = conj (xiEntire z) := by
    intro z hz
    have hcz_re : 1 < (conj z).re := by simpa using hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have hcz1 : conj z ≠ 1 := by
      intro h; apply hz1; simpa using congrArg conj h
    have hEq1 := xiEntire_eq_mul_riemannZeta_of_re_pos (by linarith : 0 < z.re) hz1
    have hEq2 := xiEntire_eq_mul_riemannZeta_of_re_pos (by linarith : 0 < (conj z).re) hcz1
    have hzeta_conj : riemannZeta (conj z) = conj (riemannZeta z) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz,
        zeta_eq_tsum_one_div_nat_add_one_cpow hcz_re, Complex.conj_tsum]
      refine tsum_congr (fun n => ?_)
      have hn_arg : (((n + 1 : ℝ) : ℂ)).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_ne_zero.symm
      rw [map_div₀, map_one, show ((n : ℂ) + 1) = (((n + 1 : ℝ)) : ℂ) by push_cast; rfl,
        Complex.cpow_conj _ _ hn_arg, Complex.conj_ofReal]
    rw [hEq2, hEq1, Gammaℝ_conj, hzeta_conj]
    simp
  let g : ℂ → ℂ := fun z => conj (xiEntire (conj z))
  have hg_diff : Differentiable ℂ g := by
    intro z
    refine HasDerivAt.differentiableAt (f' := conj (deriv xiEntire (conj z))) ?_
    rw [hasDerivAt_iff_tendsto]
    have h1 := hasDerivAt_iff_tendsto.mp (differentiable_xiEntire (conj z)).hasDerivAt
    have hcomp := h1.comp (f := conj) (Complex.continuous_conj.tendsto z)
    refine hcomp.congr (fun w => ?_)
    simp only [Function.comp, g, smul_eq_mul]
    have hsub_norm : ‖conj w - conj z‖ = ‖w - z‖ := by
      rw [← map_sub, Complex.norm_conj]
    have hval_norm :
        ‖xiEntire (conj w) - xiEntire (conj z) - (conj w - conj z) * deriv xiEntire (conj z)‖ =
          ‖conj (xiEntire (conj w)) - conj (xiEntire (conj z)) -
            (w - z) * conj (deriv xiEntire (conj z))‖ := by
      rw [← Complex.norm_conj]
      congr 1
      simp
    rw [hsub_norm, hval_norm]
  have hg_ana : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg_diff.analyticAt z
  have hEqOn : EqOn g xiEntire Set.univ := by
    refine hg_ana.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_xiEntire Set.univ) isPreconnected_univ (Set.mem_univ (2 : ℂ)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    dsimp [g]
    rw [h_re_gt1 z hz, Complex.conj_conj]
  have hval := hEqOn (Set.mem_univ (conj s))
  dsimp [g] at hval
  rw [Complex.conj_conj] at hval
  exact hval.symm

/-- Nonvanishing of `xiEntire` on `{1 ≤ Re(s)}` via `riemannZeta_ne_zero_of_one_le_re`. -/
theorem xiEntire_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    xiEntire s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp
  · have hs0 : (0 : ℝ) < s.re := by linarith
    have h0 : s ≠ 0 := by intro hz; simp [hz] at hs0
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    rw [xiEntire_eq_mul_riemannZeta_of_re_pos hs0 hs1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1s) (Gammaℝ_ne_zero_of_re_pos hs0))
      (riemannZeta_ne_zero_of_one_le_re hs)

/-- Open domain `{w : ℂ | -3 / 2 < w.re ∧ xiEntire (1 + 2 * w) ≠ 0}`, containing the entire closed
right half-plane `{w : ℂ | 0 ≤ w.re}` (including `w = 0` and the entire imaginary axis `i ℝ`). -/
def mellinZeroFreeOpen : Set ℂ :=
  {w : ℂ | -(3 : ℝ) / 2 < w.re ∧ xiEntire (1 + 2 * w) ≠ 0}

lemma isOpen_mellinZeroFreeOpen : IsOpen mellinZeroFreeOpen :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_compl_singleton (x := (0 : ℂ))).preimage
      (differentiable_xiEntire.continuous.comp (by fun_prop)))

lemma mem_mellinZeroFreeOpen_of_nonneg_re {w : ℂ} (hw : 0 ≤ w.re) :
    w ∈ mellinZeroFreeOpen := by
  refine ⟨by linarith, xiEntire_ne_zero_of_one_le_re ?_⟩
  simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  linarith

/-! ## 2. Completed Zeta Quotient $U(w) = \xi(4w) / \xi(1 + 2w)$ -/

/-- The completed zeta quotient $U(w) = \xi(4w) / \xi(1 + 2w)$ appearing in the elliptic
zero-mode Mellin–Barnes kernel. -/
def U_mellin (w : ℂ) : ℂ :=
  xiEntire (4 * w) / xiEntire (1 + 2 * w)

@[simp] lemma U_mellin_zero : U_mellin 0 = 1 := by
  simp [U_mellin]

lemma U_mellin_conj (w : ℂ) : U_mellin (conj w) = conj (U_mellin w) := by
  unfold U_mellin
  have h4 : (4 : ℂ) * conj w = conj (4 * w) := by simp [map_ofNat]
  have h2 : (1 : ℂ) + 2 * conj w = conj (1 + 2 * w) := by simp [map_ofNat]
  rw [h4, h2, xiEntire_conj, xiEntire_conj, map_div₀]

theorem analyticOnNhd_U_mellin :
    AnalyticOnNhd ℂ U_mellin mellinZeroFreeOpen := by
  intro w hw
  have hnum : AnalyticAt ℂ (fun z : ℂ => xiEntire (4 * z)) w :=
    (differentiable_xiEntire.comp (by fun_prop)).analyticAt w
  have hden : AnalyticAt ℂ (fun z : ℂ => xiEntire (1 + 2 * z)) w :=
    (differentiable_xiEntire.comp (by fun_prop)).analyticAt w
  exact hnum.div hden hw.2

theorem meromorphicOn_U_mellin (U : Set ℂ) : MeromorphicOn U_mellin U := by
  intro w _
  have hnum : MeromorphicAt (fun z : ℂ => xiEntire (4 * z)) w :=
    ((differentiable_xiEntire.comp (by fun_prop)).analyticAt w).meromorphicAt
  have hden : MeromorphicAt (fun z : ℂ => xiEntire (1 + 2 * z)) w :=
    ((differentiable_xiEntire.comp (by fun_prop)).analyticAt w).meromorphicAt
  exact hnum.div hden

/-- Explicit Gamma-Zeta factorization of `U_mellin w` on `{0 < Re(w)} \ {1 / 4}`. -/
theorem U_mellin_eq_explicit {w : ℂ} (hw : 0 < w.re) (hw4 : 4 * w ≠ 1) :
    U_mellin w =
      ((4 * w - 1) / (2 * w + 1)) * ((Real.pi : ℂ) ^ (-w)) * ((4 : ℂ) ^ w) *
        Gamma w * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)) := by
  have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
  have h4w_re : 0 < (4 * w).re := by
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
  have h1p2w_re : (1 : ℝ) < (1 + 2 * w).re := by
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith
  have h1p2w_pos : 0 < (1 + 2 * w).re := by linarith
  have h1p2w_ne1 : 1 + 2 * w ≠ 1 := by
    intro h; apply hw0; linear_combination (1 / 2 : ℂ) * h
  unfold U_mellin
  rw [xiEntire_eq_mul_riemannZeta_of_re_pos h4w_re hw4,
    xiEntire_eq_mul_riemannZeta_of_re_pos h1p2w_pos h1p2w_ne1]
  rw [Gammaℝ_def (4 * w), Gammaℝ_def (1 + 2 * w)]
  have harg1 : (4 * w) / 2 = 2 * w := by ring
  have harg2 : -(4 * w) / 2 = -2 * w := by ring
  have harg3 : (1 + 2 * w) / 2 = w + 1 / 2 := by ring
  have harg4 : -(1 + 2 * w) / 2 = -w - 1 / 2 := by ring
  rw [harg1, harg2, harg3, harg4]
  have hdup := Complex.Gamma_mul_Gamma_add_half w
  have hGw_half_ne : Gamma (w + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpi_pos.ne'
  have hsqrt_pi_eq : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 / 2 : ℂ)) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hpi_pos.le]
    push_cast; rfl
  have htwo_pow : ((2 : ℂ) ^ (1 - 2 * w)) * ((4 : ℂ) ^ w) = (2 : ℂ) := by
    have h4 : (4 : ℂ) ^ w = (2 : ℂ) ^ (2 * w) := by
      rw [cpow_def_of_ne_zero (by norm_num), cpow_def_of_ne_zero (by norm_num)]
      congr 1
      have hlog4 : Complex.log (4 : ℂ) = (2 : ℂ) * Complex.log (2 : ℂ) := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← ofReal_log (by norm_num : (0 : ℝ) ≤ 4), ← ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      rw [hlog4]; ring
    rw [h4, ← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    have hsum : (1 - 2 * w) + 2 * w = (1 : ℂ) := by ring
    rw [hsum, cpow_one]
  have hG2w : Gamma (2 * w) =
      Gamma w * Gamma (w + 1 / 2) * ((4 : ℂ) ^ w) / (2 * ((Real.pi : ℂ) ^ ((1 / 2 : ℂ)))) := by
    rw [hsqrt_pi_eq] at hdup
    have hpi_half_ne : (Real.pi : ℂ) ^ ((1 / 2 : ℂ)) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl hpi_ne)
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_half_ne)
    rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_half_ne)]
    calc Gamma (2 * w) * (2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ))
        = Gamma (2 * w) * (((2 : ℂ) ^ (1 - 2 * w) * (4 : ℂ) ^ w) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) := by
            rw [htwo_pow]
      _ = (Gamma (2 * w) * (2 : ℂ) ^ (1 - 2 * w) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) * (4 : ℂ) ^ w := by
            ring
      _ = Gamma w * Gamma (w + 1 / 2) * (4 : ℂ) ^ w := by rw [← hdup]
  have hpi_split :
      (Real.pi : ℂ) ^ (-2 * w) =
        ((Real.pi : ℂ) ^ (-w - 1 / 2)) * ((Real.pi : ℂ) ^ ((1 / 2 : ℂ))) *
          ((Real.pi : ℂ) ^ (-w)) := by
    rw [← cpow_add _ _ hpi_ne, ← cpow_add _ _ hpi_ne]
    congr 1; ring
  have hzeta_ne : riemannZeta (1 + 2 * w) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re h1p2w_re.le
  have hpi_neg_ne : (Real.pi : ℂ) ^ (-w - 1 / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl hpi_ne)
  have hpi_half_ne : (Real.pi : ℂ) ^ ((1 / 2 : ℂ)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl hpi_ne)
  have h2w1_ne : (2 * w + 1 : ℂ) ≠ 0 := by
    intro h
    have : (2 * w + 1).re = 0 := by rw [h]; simp
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at this
    linarith
  have h1p2w_ne0 : (1 + 2 * w : ℂ) ≠ 0 := by
    rw [add_comm]; exact h2w1_ne
  have hsub2 : (1 - (1 + 2 * w) : ℂ) = -2 * w := by ring
  rw [hG2w, hpi_split, hsub2]
  set z4 : ℂ := riemannZeta (4 * w)
  set z2 : ℂ := riemannZeta (1 + 2 * w)
  have hz2_ne : z2 ≠ 0 := hzeta_ne
  have hG_arg : Gamma ((w * 2 + 1) / 2) = Gamma (w + 1 / 2) := by
    congr 1; ring
  have hw21_ne : (w * 2 + 1 : ℂ) ≠ 0 := by
    rw [show (w * 2 + 1 : ℂ) = 2 * w + 1 by ring]; exact h2w1_ne
  have hGw_half_ne' : Gamma (1 / 2 + w) ≠ 0 := by rwa [add_comm]
  have hG_ne : w * Gamma (1 / 2 + w) * 2 + Gamma (1 / 2 + w) ≠ 0 := by
    rw [show w * Gamma (1 / 2 + w) * 2 + Gamma (1 / 2 + w) =
        Gamma (1 / 2 + w) * (w * 2 + 1) by ring]
    exact mul_ne_zero hGw_half_ne' hw21_ne
  have hG_inv := mul_inv_cancel₀ hG_ne
  field_simp [hw0, hGw_half_ne, hz2_ne, hpi_neg_ne, hpi_half_ne, h2w1_ne, h1p2w_ne0, hw21_ne]
  rw [hG_arg]
  field_simp [hGw_half_ne, hw21_ne]
  rw [show Gamma ((w * 2 + 1) / 2) = Gamma (1 / 2 + w) by congr 1; ring]
  linear_combination (w * Gamma w * z4 * 16 - Gamma w * z4 * 4) * hG_inv

/-! ## 3. Exact Critical-Line Gamma Norm & Polynomial Vertical Strip Bounds -/

/-- Exact critical-line Gamma norm identity $\|\Gamma(1/2 + i t)\|^2 = \pi / \cosh(\pi t)$. -/
lemma norm_sq_gamma_half_add_mul_I_eq (t : ℝ) :
    ‖Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1sub : 1 - z = conj z := by
    dsimp [z]; apply Complex.ext <;> simp; norm_num
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1sub, Complex.Gamma_conj, Complex.mul_conj'] at href
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    dsimp [z]
    rw [show (Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I) =
        ((Real.pi * t : ℝ) : ℂ) * I + (Real.pi : ℂ) / 2 by push_cast; ring]
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      mul_zero, zero_add, mul_one, Complex.cos, Complex.ofReal_cosh, Complex.cosh]
    have hi1 : (((Real.pi * t : ℝ) : ℂ) * I) * I = -((Real.pi * t : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    have hi2 : (-(((Real.pi * t : ℝ) : ℂ) * I)) * I = ((Real.pi * t : ℝ) : ℂ) := by
      rw [neg_mul, hi1, neg_neg]
    rw [hi1, hi2, add_comm (Complex.exp (-((Real.pi * t : ℝ) : ℂ)))]
  rw [hsin, ← Complex.ofReal_div, ← Complex.ofReal_pow] at href
  exact Complex.ofReal_injective href

lemma norm_sq_gamma_half_add_mul_I (t : ℝ) :
    (Real.pi / 2) * Real.exp (-Real.pi * |t|) ≤
        ‖Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ∧
      ‖Gamma ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        (2 * Real.pi) * Real.exp (-Real.pi * |t|) := by
  rw [norm_sq_gamma_half_add_mul_I_eq t]
  have hcosh_pos : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hcosh_ge : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi * t))]
    · rw [abs_of_neg ht, show -(Real.pi * t) = Real.pi * (-t) by ring]
      linarith [Real.exp_pos (Real.pi * t)]
  have hcosh_le : Real.cosh (Real.pi * t) ≤ 2 * Real.exp (Real.pi * |t|) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (Real.pi * t) ≤ Real.exp (Real.pi * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self t) Real.pi_pos.le)
    have h2 : Real.exp (-(Real.pi * t)) ≤ Real.exp (Real.pi * |t|) := by
      rw [show -(Real.pi * t) = Real.pi * (-t) by ring]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs t) Real.pi_pos.le)
    linarith [Real.exp_pos (Real.pi * |t|)]
  have hexp_inv : (Real.exp (Real.pi * |t|))⁻¹ = Real.exp (-Real.pi * |t|) := by
    rw [← Real.exp_neg, neg_mul]
  constructor
  · calc (Real.pi / 2) * Real.exp (-Real.pi * |t|)
        = Real.pi / (2 * Real.exp (Real.pi * |t|)) := by rw [← hexp_inv]; ring
      _ ≤ Real.pi / Real.cosh (Real.pi * t) :=
          div_le_div_of_nonneg_left Real.pi_pos.le hcosh_pos hcosh_le
  · calc Real.pi / Real.cosh (Real.pi * t)
        ≤ Real.pi / (Real.exp (Real.pi * |t|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = (2 * Real.pi) * Real.exp (-Real.pi * |t|) := by rw [← hexp_inv]; ring

/-- Uniform Gamma upper and lower vertical bounds on any positive real-part strip `[a, b]`. -/
lemma exists_gamma_strip_exp_bounds {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ (C₁ C₂ M : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 ≤ M ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        C₁ * ((1 + |s.im|) ^ (-M)) * Real.exp (-(Real.pi / 2) * |s.im|) ≤ ‖Gamma s‖ ∧
        ‖Gamma s‖ ≤ C₂ * ((1 + |s.im|) ^ M) * Real.exp (-(Real.pi / 2) * |s.im|) := by
  let a' : ℝ := min a (1 / 2)
  let b' : ℝ := max b (1 / 2)
  have ha'_pos : 0 < a' := lt_min ha (by norm_num)
  have ha'b' : a' ≤ b' := (min_le_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hrat⟩ := gamma_ratio_vertical_strip ha'_pos ha'b'
  let M : ℝ := max (|a' - 1 / 2|) (|b' - 1 / 2|) + 1
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  let K : ℝ := Real.exp (C * (b' - a'))
  have hK_pos : 0 < K := Real.exp_pos _
  refine ⟨Real.sqrt (Real.pi / 2) / K, Real.sqrt (2 * Real.pi) * K, M,
    by positivity, by positivity, hM_nonneg, ?_⟩
  intro s hsa hsb
  have hs_eq : s = ((s.re : ℂ) + ((s.im : ℂ) * I)) := by apply Complex.ext <;> simp
  have hsa' : a' ≤ s.re := (min_le_left _ _).trans hsa
  have hsb' : s.re ≤ b' := hsb.trans (le_max_left _ _)
  have hhalf_a' : a' ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hhalf_b' : (1 / 2 : ℝ) ≤ b' := le_max_right _ _
  obtain ⟨hsq_lo, hsq_hi⟩ := norm_sq_gamma_half_add_mul_I s.im
  let z_half : ℂ := (1 / 2 : ℂ) + (s.im : ℂ) * I
  have hGhalf_ne : Gamma z_half ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by dsimp [z_half]; norm_num)
  have hGs_ne : Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le ha hsa)
  have hhalf_hi : ‖Gamma z_half‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |s.im|) := by
    have h1 := Real.sqrt_le_sqrt hsq_hi
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      show Real.exp (-Real.pi * |s.im|) = (Real.exp (-(Real.pi / 2) * |s.im|)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le] at h1
    exact h1
  have hhalf_lo : Real.sqrt (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |s.im|) ≤ ‖Gamma z_half‖ := by
    have h1 := Real.sqrt_le_sqrt hsq_lo
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
      show Real.exp (-Real.pi * |s.im|) = (Real.exp (-(Real.pi / 2) * |s.im|)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le] at h1
    exact h1
  have h1y : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have habs_diff : |s.re - 1 / 2| ≤ b' - a' := by rw [abs_le]; constructor <;> linarith
  have habs_M : |s.re - 1 / 2| ≤ M := by
    dsimp [M]
    have h1 : s.re - 1 / 2 ≤ max (|a' - 1 / 2|) (|b' - 1 / 2|) :=
      ((sub_le_sub_right hsb' _).trans (le_abs_self _)).trans (le_max_right _ _)
    have h2 : -(s.re - 1 / 2) ≤ max (|a' - 1 / 2|) (|b' - 1 / 2|) := by
      have : 1 / 2 - s.re ≤ |a' - 1 / 2| := by
        rw [← abs_neg, neg_sub]; exact (sub_le_sub_left hsa' _).trans (le_abs_self _)
      exact (by linarith : -(s.re - 1 / 2) ≤ |a' - 1 / 2|).trans (le_max_left _ _)
    have hmax : |s.re - 1 / 2| ≤ max (|a' - 1 / 2|) (|b' - 1 / 2|) :=
      abs_le.mpr ⟨by linarith, h1⟩
    linarith
  constructor
  · have hr := hrat s.re (1 / 2) s.im 0 hsa' hsb' hhalf_a' hhalf_b'
    simp only [add_zero, abs_zero, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at hr
    rw [← hs_eq, norm_div] at hr
    have hexp_le : Real.exp (C * |1 / 2 - s.re|) ≤ K := by
      dsimp [K]; rw [abs_sub_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_diff hC.le)
    have hrpow_le : (1 + |s.im|) ^ ((1 / 2 : ℝ) - s.re) ≤ (1 + |s.im|) ^ M :=
      Real.rpow_le_rpow_of_exponent_le h1y ((le_abs_self _).trans (by rwa [abs_sub_comm]))
    have hprod_le : ‖Gamma z_half‖ ≤ (K * (1 + |s.im|) ^ M) * ‖Gamma s‖ := by
      have hdiv := (div_le_iff₀ (norm_pos_iff.mpr hGs_ne)).mp hr
      refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul hexp_le hrpow_le (by positivity) (by positivity)
    have hKM_pos : 0 < K * (1 + |s.im|) ^ M := by positivity
    have hlo' : ‖Gamma z_half‖ / (K * (1 + |s.im|) ^ M) ≤ ‖Gamma s‖ :=
      (div_le_iff₀ hKM_pos).mpr (by linarith)
    refine le_trans ?_ hlo'
    rw [Real.rpow_neg (by positivity)]
    calc (Real.sqrt (Real.pi / 2) / K) * ((1 + |s.im|) ^ M)⁻¹ * Real.exp (-(Real.pi / 2) * |s.im|)
        = (Real.sqrt (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |s.im|)) / (K * (1 + |s.im|) ^ M) := by
            field_simp [hK_pos.ne']
      _ ≤ ‖Gamma z_half‖ / (K * (1 + |s.im|) ^ M) :=
          div_le_div_of_nonneg_right hhalf_lo hKM_pos.le
  · have hr := hrat (1 / 2) s.re s.im 0 hhalf_a' hhalf_b' hsa' hsb'
    simp only [add_zero, abs_zero, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at hr
    rw [← hs_eq, norm_div] at hr
    have hexp_le : Real.exp (C * |s.re - 1 / 2|) ≤ K := by
      dsimp [K]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_diff hC.le)
    have hrpow_le : (1 + |s.im|) ^ (s.re - 1 / 2) ≤ (1 + |s.im|) ^ M :=
      Real.rpow_le_rpow_of_exponent_le h1y ((le_abs_self _).trans habs_M)
    have hdiv := (div_le_iff₀ (norm_pos_iff.mpr hGhalf_ne)).mp hr
    calc ‖Gamma s‖
        ≤ (Real.exp (C * |s.re - 1 / 2|) * (1 + |s.im|) ^ (s.re - 1 / 2)) * ‖Gamma z_half‖ := hdiv
      _ ≤ (K * (1 + |s.im|) ^ M) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |s.im|)) :=
          mul_le_mul (mul_le_mul hexp_le hrpow_le (by positivity) hK_pos.le) hhalf_hi
            (norm_nonneg _) (by positivity)
      _ = (Real.sqrt (2 * Real.pi) * K) * ((1 + |s.im|) ^ M) * Real.exp (-(Real.pi / 2) * |s.im|) := by
          ring

/-- Uniform polynomial vertical bound on `riemannZeta s` on `[a, b]` for `|Im(s)| ≥ 1`. -/
theorem exists_riemannZeta_vertical_strip_bound (a b : ℝ) (_hab : a ≤ b) :
    ∃ (C M : ℝ), 0 < C ∧ 0 ≤ M ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ C * ((1 + |s.im|) ^ M) := by
  let B_hi : ℝ := max (max b 2) (1 - a)
  have hB_hi_ge : (1 / 2 : ℝ) ≤ B_hi := by
    dsimp [B_hi]; exact le_trans (by norm_num) ((le_max_right b 2).trans (le_max_left _ _))
  have hsum_trap : Summable (fun n : ℕ => ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(3 : ℝ) / 2))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (-(3 : ℝ) / 2))) :=
      (Real.summable_nat_rpow (p := -(3 : ℝ) / 2)).mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr hp).mul_left ((1 : ℝ) / 6)
  let S_trap : ℝ := ∑' n : ℕ, ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(3 : ℝ) / 2))
  have hS_trap_nonneg : 0 ≤ S_trap := tsum_nonneg (fun n => by positivity)
  have h_right : ∀ z : ℂ, -(1 : ℝ) / 2 ≤ z.re → z.re ≤ B_hi → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ (2 + ((B_hi + 2) ^ 2) * (1 + S_trap)) * ((1 + |z.im|) ^ (2 : ℝ)) := by
    intro z hz_lo hz_hi hz_im
    have hz_ne1 : z ≠ 1 := by
      intro h; have : |z.im| = 0 := by rw [h]; simp
      linarith
    have hz_sub_ge1 : (1 : ℝ) ≤ ‖z - 1‖ := by
      calc (1 : ℝ) ≤ |z.im| := hz_im
        _ = |(z - 1).im| := by simp
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm (z - 1)
    have htrap := zetaMulSubOne_eq_trapezoid (s := z) (by linarith)
    rw [zetaMulSubOne_eq_of_ne hz_ne1] at htrap
    have hterm_le : ∀ n : ℕ,
        ‖trapezoidTerm n z‖ ≤ ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(3 : ℝ) / 2)) := by
      intro n
      refine (norm_trapezoidTerm_le n (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hnorm_sum : Summable (fun n : ℕ => ‖trapezoidTerm n z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_trap
    have htsum_le : ‖∑' n : ℕ, trapezoidTerm n z‖ ≤ S_trap :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hterm_le hnorm_sum hsum_trap)
    have hnorm_z : ‖z‖ ≤ (B_hi + 1) * (1 + |z.im|) := by
      have hre_abs : |z.re| ≤ B_hi + 1 := by rw [abs_le]; constructor <;> linarith
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ (B_hi + 1) + (B_hi + 1) * |z.im| := by nlinarith [abs_nonneg z.im, hB_hi_ge]
        _ = (B_hi + 1) * (1 + |z.im|) := by ring
    have hnorm_z1 : ‖z + 1‖ ≤ (B_hi + 2) * (1 + |z.im|) := by
      calc ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z (1 : ℂ)
        _ ≤ (B_hi + 1) * (1 + |z.im|) + (1 + |z.im|) := by linarith [abs_nonneg z.im]
        _ = (B_hi + 2) * (1 + |z.im|) := by ring
    have hmul_le : ‖(z - 1) * riemannZeta z‖ ≤
        1 + ‖z - 1‖ * ((1 : ℝ) / 2 + ‖z‖ * ‖z + 1‖ * S_trap) := by
      rw [htrap]
      have hrew : (1 : ℂ) + (z - 1) / 2 + (z * (z + 1) * (z - 1) / 2) * (∑' n : ℕ, trapezoidTerm n z) =
          1 + (z - 1) * ((1 / 2 : ℂ) + (z * (z + 1) / 2) * (∑' n : ℕ, trapezoidTerm n z)) := by ring
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_one, Complex.norm_ofNat, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
      have hhalf_le : ‖z‖ * ‖z + 1‖ / 2 ≤ ‖z‖ * ‖z + 1‖ := by
        nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg (z + 1))]
      exact add_le_add le_rfl (mul_le_mul hhalf_le htsum_le (norm_nonneg _) (by positivity))
    rw [norm_mul, mul_comm ‖z - 1‖] at hmul_le
    have hpos1 : 0 < ‖z - 1‖ := lt_of_lt_of_le zero_lt_one hz_sub_ge1
    have hdiv : ‖riemannZeta z‖ ≤ (1 + ‖z - 1‖ * ((1 : ℝ) / 2 + ‖z‖ * ‖z + 1‖ * S_trap)) / ‖z - 1‖ :=
      (le_div_iff₀ hpos1).mpr hmul_le
    have h1_inv : (1 : ℝ) / ‖z - 1‖ ≤ 1 := div_le_one_of_le₀ hz_sub_ge1 (norm_nonneg _)
    have hprod_zz1 : ‖z‖ * ‖z + 1‖ ≤ ((B_hi + 2) ^ 2) * ((1 + |z.im|) ^ 2) := by
      have h1 : ‖z‖ ≤ (B_hi + 2) * (1 + |z.im|) := by
        nlinarith [hnorm_z, abs_nonneg z.im]
      calc ‖z‖ * ‖z + 1‖ ≤ ((B_hi + 2) * (1 + |z.im|)) * ((B_hi + 2) * (1 + |z.im|)) :=
            mul_le_mul h1 hnorm_z1 (norm_nonneg _) (by positivity)
        _ = ((B_hi + 2) ^ 2) * ((1 + |z.im|) ^ 2) := by ring
    rw [Real.rpow_two]
    calc ‖riemannZeta z‖
        ≤ (1 + ‖z - 1‖ * ((1 : ℝ) / 2 + ‖z‖ * ‖z + 1‖ * S_trap)) / ‖z - 1‖ := hdiv
      _ = 1 / ‖z - 1‖ + (1 : ℝ) / 2 + (‖z‖ * ‖z + 1‖) * S_trap := by
          field_simp [hpos1.ne']; ring
      _ ≤ 1 + (1 : ℝ) / 2 + (((B_hi + 2) ^ 2) * ((1 + |z.im|) ^ 2)) * S_trap := by gcongr
      _ ≤ (2 + ((B_hi + 2) ^ 2) * (1 + S_trap)) * ((1 + |z.im|) ^ 2) := by
          have : (1 : ℝ) ≤ (1 + |z.im|) ^ 2 := by nlinarith [abs_nonneg z.im]
          nlinarith [hS_trap_nonneg, sq_nonneg (B_hi + 2)]
  obtain ⟨_, C_G, M_G, _, hCG_pos, hMG_nonneg, hG_bnd⟩ :=
    exists_gamma_strip_exp_bounds (a := (1 / 2 : ℝ)) (b := B_hi) (by norm_num) hB_hi_ge
  let C_R : ℝ := 2 + ((B_hi + 2) ^ 2) * (1 + S_trap)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; nlinarith [hS_trap_nonneg, hB_hi_ge]
  let C_tot : ℝ := max C_R (2 * C_G * C_R)
  let M_tot : ℝ := M_G + 2
  refine ⟨C_tot, M_tot, lt_max_of_lt_left hCR_pos, by dsimp [M_tot]; positivity, ?_⟩
  intro s hsa hsb hsim
  have h1y : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  by_cases hs_half : -(1 : ℝ) / 2 ≤ s.re
  · have hsb' : s.re ≤ B_hi := hsb.trans ((le_max_left b 2).trans (le_max_left _ _))
    calc ‖riemannZeta s‖
        ≤ C_R * ((1 + |s.im|) ^ (2 : ℝ)) := h_right s hs_half hsb' hsim
      _ ≤ C_tot * ((1 + |s.im|) ^ M_tot) :=
          mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le h1y (by dsimp [M_tot]; linarith))
            (by positivity) (lt_max_of_lt_left hCR_pos).le
  · let w : ℂ := 1 - s
    have hw_lo : (1 / 2 : ℝ) ≤ w.re := by dsimp [w]; simp; linarith
    have hw_hi : w.re ≤ B_hi := by
      have : 1 - a ≤ B_hi := le_max_right _ _
      dsimp [w]; simp; linarith
    have hw_im : |w.im| = |s.im| := by dsimp [w]; simp
    have hw_not_neg_nat : ∀ n : ℕ, w ≠ -(n : ℂ) := by
      intro n hn
      have : w.re = -(n : ℝ) := by rw [hn]; simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := by
      intro h
      have : w.im = 0 := by rw [h]; simp
      rw [this, abs_zero] at hw_im
      linarith
    have hfe := riemannZeta_one_sub (s := w) hw_not_neg_nat hw_ne1
    have h1w : 1 - w = s := by dsimp [w]; ring
    rw [h1w] at hfe
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have h2pi_le : ‖((2 : ℂ) * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [show ((2 : ℂ) * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos]
      have hgt1 : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      exact Real.rpow_le_one_of_one_le_of_nonpos hgt1 (by simp; linarith)
    have hcos_le : ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤ Real.exp ((Real.pi / 2) * |s.im|) := by
      rw [Complex.cos, norm_div, Complex.norm_ofNat, neg_mul]
      have he1 : ‖Complex.exp (((Real.pi : ℂ) * w / 2) * I)‖ ≤
          Real.exp ((Real.pi / 2) * |s.im|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre1 : (((Real.pi : ℂ) * w / 2) * I).re = -(Real.pi / 2) * w.im := by
          simp [mul_div_assoc]; ring
        rw [hre1, ← hw_im]
        calc -(Real.pi / 2) * w.im ≤ |-(Real.pi / 2) * w.im| := le_abs_self _
          _ = (Real.pi / 2) * |w.im| := by
              rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      have he2 : ‖Complex.exp (-(((Real.pi : ℂ) * w / 2) * I))‖ ≤
          Real.exp ((Real.pi / 2) * |s.im|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre2 : (-(((Real.pi : ℂ) * w / 2) * I)).re = (Real.pi / 2) * w.im := by
          simp [mul_div_assoc]; ring
        rw [hre2, ← hw_im]
        calc (Real.pi / 2) * w.im ≤ |(Real.pi / 2) * w.im| := le_abs_self _
          _ = (Real.pi / 2) * |w.im| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      have hadd : ‖Complex.exp (((Real.pi : ℂ) * w / 2) * I) +
          Complex.exp (-(((Real.pi : ℂ) * w / 2) * I))‖ ≤
          2 * Real.exp ((Real.pi / 2) * |s.im|) := by
        have := (norm_add_le
          (Complex.exp (((Real.pi : ℂ) * w / 2) * I))
          (Complex.exp (-(((Real.pi : ℂ) * w / 2) * I)))).trans (add_le_add he1 he2)
        linarith
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hadd])
    have hGw_hi : ‖Gamma w‖ ≤ C_G * ((1 + |s.im|) ^ M_G) * Real.exp (-(Real.pi / 2) * |s.im|) := by
      simpa [hw_im] using (hG_bnd w hw_lo hw_hi).2
    have hzw_hi : ‖riemannZeta w‖ ≤ C_R * ((1 + |s.im|) ^ (2 : ℝ)) := by
      simpa [hw_im] using h_right w (by linarith) hw_hi (by rwa [hw_im])
    have hexp_cancel :
        Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp ((Real.pi / 2) * |s.im|) = 1 := by
      rw [← Real.exp_add]; simp
    have hM_def : M_tot = M_G + 2 := rfl
    calc 2 * ‖((2 : ℂ) * (Real.pi : ℂ)) ^ (-w)‖ * ‖Gamma w‖ *
          ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ * ‖riemannZeta w‖
        ≤ 2 * 1 * (C_G * ((1 + |s.im|) ^ M_G) * Real.exp (-(Real.pi / 2) * |s.im|)) *
            Real.exp ((Real.pi / 2) * |s.im|) * (C_R * ((1 + |s.im|) ^ (2 : ℝ))) := by
          refine mul_le_mul ?_ hzw_hi (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ hcos_le (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ hGw_hi (norm_nonneg _) (by positivity)
          nlinarith [norm_nonneg (((2 : ℂ) * (Real.pi : ℂ)) ^ (-w))]
      _ = (2 * C_G * C_R) * (((1 + |s.im|) ^ M_G) * ((1 + |s.im|) ^ (2 : ℝ))) *
            (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp ((Real.pi / 2) * |s.im|)) := by
          ring
      _ = (2 * C_G * C_R) * ((1 + |s.im|) ^ M_tot) := by
          rw [hexp_cancel, mul_one, hM_def, Real.rpow_add (by positivity)]
      _ ≤ C_tot * ((1 + |s.im|) ^ M_tot) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Classical de la Vallée Poussin polynomial vertical bound on `‖(zetaMulSubOne s)⁻¹‖` for
`1 ≤ Re(s) ≤ 6` (using `DirichletCharacter.norm_LFunction_product_ge_one` with shift
`ε = c₀ (1 + |Im s|)⁻ᴬ`). -/
lemma exists_inv_zetaMulSubOne_vertical_bound :
    ∃ (C M : ℝ), 0 < C ∧ 0 ≤ M ∧
      ∀ s : ℂ, (1 : ℝ) ≤ s.re → s.re ≤ 6 →
        ‖(zetaMulSubOne s)⁻¹‖ ≤ C * ((1 + |s.im|) ^ M) := by
  let K_box : Set ℂ := Metric.closedBall (0 : ℂ) 10 ∩ {s : ℂ | (1 : ℝ) ≤ s.re}
  have hK_compact : IsCompact K_box :=
    (isCompact_closedBall (0 : ℂ) 10).inter_right (isClosed_le continuous_const continuous_re)
  have hZ_ne : ∀ s ∈ K_box, zetaMulSubOne s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [zetaMulSubOne_one]; exact one_ne_zero
    · rw [zetaMulSubOne_eq_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs.2)
  have hZinv_cont : ContinuousOn (fun s : ℂ => (zetaMulSubOne s)⁻¹) K_box :=
    continuous_zetaMulSubOne.continuousOn.inv₀ hZ_ne
  obtain ⟨s_max, _, hs_max⟩ :=
    hK_compact.exists_isMaxOn ⟨(1 : ℂ), by simp [K_box]⟩ hZinv_cont.norm
  let M_box : ℝ := ‖(zetaMulSubOne s_max)⁻¹‖ + 2
  have h_ge2 : ∀ s : ℂ, 2 ≤ s.re → (1 : ℝ) / 2 ≤ ‖zetaMulSubOne s‖ := by
    intro s hs2
    have hs1 : 1 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
    have hmul := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ 1) hs1
    have hmu :
        ‖LSeries ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) *
          fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ 2 := by
      have hterm (n : ℕ) :
          ‖LSeries.term ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) *
            fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.norm_term_eq, ite_eq_right hn, Pi.mul_apply, norm_mul]
          have h1 := (1 : DirichletCharacter ℂ 1).norm_le_one n
          have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hnum : ‖(1 : DirichletCharacter ℂ 1) n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 :=
            by nlinarith [norm_nonneg ((1 : DirichletCharacter ℂ 1) n),
              norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
          have hden : ((n : ℝ) ^ (2 : ℝ)) ≤ (n : ℝ) ^ s.re :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs2
          rw [← Real.rpow_ofNat]
          exact div_le_div₀ zero_le_one hnum (by positivity) hden
      refine (tsum_of_norm_bounded hasSum_zeta_two hterm).trans ?_
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs1] at hmul
    have hL : (1 : ℝ) / 2 ≤ ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ := by
      have := congrArg norm hmul
      rw [norm_mul, norm_one] at this
      nlinarith [norm_nonneg (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s)]
    rw [DirichletCharacter.LFunction_modOne_eq] at hL
    rw [zetaMulSubOne_eq_of_ne hs_ne1, norm_mul]
    have h1 : 1 ≤ ‖s - 1‖ := by
      have := Complex.re_le_norm (s - 1)
      simp only [sub_re, one_re] at this; linarith
    exact hL.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  obtain ⟨C₁, M₁, hC₁_pos, hM₁_nonneg, hZ_strip⟩ :=
    exists_riemannZeta_vertical_strip_bound (1 / 2) 3 (by norm_num)
  let N : ℝ := M₁ + 1
  have hN_ge1 : (1 : ℝ) ≤ N := by dsimp [N]; linarith
  let K₁ : ℝ := C₁ * ((3 : ℝ) ^ N) + 4
  have hK₁_gt1 : (1 : ℝ) < K₁ := by
    have : (0 : ℝ) < C₁ * ((3 : ℝ) ^ N) := by positivity
    dsimp [K₁]; linarith
  let A : ℝ := 8 * N + 8
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let c₁ : ℝ := ((8 * K₁) ^ (-(1 : ℝ) / 4))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₀ : ℝ := min (1 / 2) ((c₁ / (8 * K₁)) ^ (4 : ℕ))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le_half : c₀ ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hc₀_small : 4 * K₁ * c₀ ≤ (1 / 2 : ℝ) * c₁ * (c₀ ^ ((3 : ℝ) / 4)) := by
    have hq : c₀ ^ ((1 : ℝ) / 4) ≤ c₁ / (8 * K₁) := by
      have hle : c₀ ≤ (c₁ / (8 * K₁)) ^ (4 : ℕ) := min_le_right _ _
      have hr := Real.rpow_le_rpow hc₀_pos.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ c₁ / (8 * K₁))] at hr
      simpa using hr
    have hsplit : c₀ = (c₀ ^ ((1 : ℝ) / 4)) * (c₀ ^ ((3 : ℝ) / 4)) := by
      rw [← Real.rpow_add hc₀_pos]; norm_num
    have hK_ne : K₁ ≠ 0 := (zero_lt_one.trans hK₁_gt1).ne'
    calc 4 * K₁ * c₀ = 4 * K₁ * ((c₀ ^ ((1 : ℝ) / 4)) * (c₀ ^ ((3 : ℝ) / 4))) := by
          conv_lhs => rw [hsplit]
      _ ≤ 4 * K₁ * ((c₁ / (8 * K₁)) * (c₀ ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
      _ = (1 / 2 : ℝ) * c₁ * (c₀ ^ ((3 : ℝ) / 4)) := by field_simp [hK_ne]; ring
  let c_low : ℝ := (1 / 2 : ℝ) * c₁ * (c₀ ^ ((3 : ℝ) / 4))
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  let M_exp : ℝ := (3 / 4 : ℝ) * A + N / 4
  have hM_exp_nonneg : 0 ≤ M_exp := by dsimp [M_exp]; positivity
  refine ⟨max M_box (c_low⁻¹), M_exp, lt_max_of_lt_left (by dsimp [M_box]; positivity),
    hM_exp_nonneg, ?_⟩
  intro s hs_lo hs_hi
  have h1y : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hrpow_ge1 : (1 : ℝ) ≤ (1 + |s.im|) ^ M_exp := Real.one_le_rpow h1y hM_exp_nonneg
  by_cases hs_im : |s.im| < 2
  · have hs_mem : s ∈ K_box := by
      refine ⟨Metric.mem_closedBall.mpr ?_, hs_lo⟩
      rw [dist_zero_right]
      have hre : |s.re| ≤ 6 := abs_le.mpr ⟨by linarith, hs_hi⟩
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 6 + 2 := by linarith
        _ ≤ 10 := by norm_num
    calc ‖(zetaMulSubOne s)⁻¹‖ ≤ ‖(zetaMulSubOne s_max)⁻¹‖ := hs_max hs_mem
      _ ≤ M_box * 1 := by dsimp [M_box]; linarith
      _ ≤ (max M_box (c_low⁻¹)) * ((1 + |s.im|) ^ M_exp) :=
          mul_le_mul (le_max_left _ _) hrpow_ge1 zero_le_one
            (lt_max_of_lt_left (by dsimp [M_box]; positivity)).le
  · push Not at hs_im
    by_cases hs2 : 2 ≤ s.re
    · rw [norm_inv]
      have hlo := h_ge2 s hs2
      have hinv : (‖zetaMulSubOne s‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hlo) (by norm_num)]; linarith
      have hM_ge2 : (2 : ℝ) ≤ max M_box (c_low⁻¹) :=
        le_trans (by dsimp [M_box]; linarith [norm_nonneg ((zetaMulSubOne s_max)⁻¹)])
          (le_max_left _ _)
      calc (‖zetaMulSubOne s‖)⁻¹ ≤ 2 * 1 := by linarith
        _ ≤ (max M_box (c_low⁻¹)) * ((1 + |s.im|) ^ M_exp) :=
            mul_le_mul hM_ge2 hrpow_ge1 zero_le_one (by linarith)
    · push Not at hs2
      have hs_ne1 : s ≠ 1 := by
        intro h
        have : |s.im| = 0 := by rw [h]; simp
        linarith
      have hs1_ge1 : (1 : ℝ) ≤ ‖s - 1‖ := by
        calc (1 : ℝ) ≤ |s.im| := by linarith
          _ = |(s - 1).im| := by simp
          _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
      have hZ_upper : ∀ u : ℂ, (1 / 2 : ℝ) ≤ u.re → u.re ≤ 3 →
          1 ≤ |u.im| → |u.im| ≤ 2 * |s.im| + 1 →
          ‖riemannZeta u‖ ≤ K₁ * ((1 + |s.im|) ^ N) := by
        intro u hu1 hu2 hu_im1 hu_im2
        have h1 := hZ_strip u hu1 hu2 hu_im1
        have h1u : 1 + |u.im| ≤ 3 * (1 + |s.im|) := by linarith
        have hrp : (1 + |u.im|) ^ M₁ ≤ ((3 : ℝ) ^ N) * ((1 + |s.im|) ^ N) := by
          calc (1 + |u.im|) ^ M₁
              ≤ (3 * (1 + |s.im|)) ^ M₁ := Real.rpow_le_rpow (by positivity) h1u hM₁_nonneg
            _ ≤ (3 * (1 + |s.im|)) ^ N :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [N]; linarith)
            _ = ((3 : ℝ) ^ N) * ((1 + |s.im|) ^ N) :=
                Real.mul_rpow (by norm_num) (by positivity)
        calc ‖riemannZeta u‖ ≤ C₁ * ((1 + |u.im|) ^ M₁) := h1
          _ ≤ C₁ * (((3 : ℝ) ^ N) * ((1 + |s.im|) ^ N)) :=
              mul_le_mul_of_nonneg_left hrp hC₁_pos.le
          _ ≤ K₁ * ((1 + |s.im|) ^ N) := by
              dsimp [K₁]; nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 1 + |s.im|) N]
      have h341 : ∀ x : ℝ, 0 < x → x ≤ 1 →
          c₁ * (x ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) ≤
            ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ := by
        intro x hx0 hx1
        have hprod := DirichletCharacter.norm_LFunction_product_ge_one
          (N := 1) (1 : DirichletCharacter ℂ 1) hx0 s.im
        have htriv1 : DirichletCharacter.LFunctionTrivChar 1 (1 + (x : ℂ)) =
            riemannZeta (1 + (x : ℂ)) := by
          have hne : (1 : ℂ) + (x : ℂ) ≠ 1 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne]; simp
        have hL1 : ∀ z : ℂ, DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z =
            riemannZeta z := fun z => congrFun DirichletCharacter.LFunction_modOne_eq z
        have hsq1 : ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 := one_pow 2
        rw [htriv1, hsq1, hL1, hL1, norm_mul, norm_mul, norm_pow, norm_pow] at hprod
        have hzx_le : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 2 / x := by
          have h0 := norm_riemannZeta_le_of_one_lt_re (s := 1 + (x : ℂ)) (by simp; exact hx0)
          simp only [add_re, one_re, ofReal_re, add_sub_cancel_left] at h0
          have h1x : (1 : ℝ) ≤ 1 / x := (one_le_div hx0).mpr hx1
          have hsum_x : (1 : ℝ) / x + 1 / x = 2 / x := by ring
          linarith
        have hz2_le :
            ‖riemannZeta ((1 : ℂ) + (x : ℂ) + 2 * I * (s.im : ℂ))‖ ≤
              K₁ * ((1 + |s.im|) ^ N) := by
          have him2 : (((1 : ℂ) + (x : ℂ) + 2 * I * (s.im : ℂ))).im = 2 * s.im := by simp
          refine hZ_upper _ (by simp; linarith) (by simp; linarith) ?_ ?_
          · rw [him2, abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
          · rw [him2, abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
        have hden_pos : 0 < ((2 / x) ^ 3) * (K₁ * ((1 + |s.im|) ^ N)) := by positivity
        have h1_le :
            (1 : ℝ) ≤ ((2 / x) ^ 3) *
              (‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4) *
              (K₁ * ((1 + |s.im|) ^ N)) := by
          calc (1 : ℝ) ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
                ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 *
                ‖riemannZeta ((1 : ℂ) + (x : ℂ) + 2 * I * (s.im : ℂ))‖ := hprod
            _ ≤ ((2 / x) ^ 3) *
                ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 *
                (K₁ * ((1 + |s.im|) ^ N)) := by
                refine mul_le_mul ?_ hz2_le (norm_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _) hzx_le 3) (by positivity)
        have hpow4_ge :
            (x ^ 3) / (8 * K₁ * ((1 + |s.im|) ^ N)) ≤
              ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 := by
          have h8pos : 0 < 8 * K₁ * ((1 + |s.im|) ^ N) := by positivity
          rw [div_le_iff₀ h8pos]
          have hrew : ((2 / x) ^ 3) *
              (‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4) *
              (K₁ * ((1 + |s.im|) ^ N)) * (x ^ 3) =
              ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 *
                (8 * K₁ * ((1 + |s.im|) ^ N)) := by
            field_simp [hx0.ne']; ring
          rw [← hrew]
          simpa using mul_le_mul_of_nonneg_right h1_le (pow_nonneg hx0.le 3)
        have hr4 := Real.rpow_le_rpow (by positivity) hpow4_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hrhs4 :
            (‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) =
              ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
        have hlhs4 :
            ((x ^ (3 : ℕ)) / (8 * K₁ * ((1 + |s.im|) ^ N))) ^ ((1 : ℝ) / 4) =
              c₁ * (x ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) := by
          rw [div_eq_mul_inv,
            Real.mul_rpow (by positivity) (by positivity),
            mul_inv,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
            ← Real.rpow_neg_one (8 * K₁), ← Real.rpow_mul (by positivity : 0 ≤ 8 * K₁),
            ← Real.rpow_neg_one ((1 + |s.im|) ^ N),
            ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|),
            ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|)]
          dsimp [c₁]
          have he1 : (3 : ℝ) * (1 / 4) = (3 : ℝ) / 4 := by ring
          have he2 : (-1 : ℝ) * (1 / 4) = -(1 : ℝ) / 4 := by ring
          have he3 : N * (-1 : ℝ) * (1 / 4) = -(N / 4) := by ring
          rw [he1, he2, he3]; ring
        rwa [hlhs4, hrhs4] at hr4
      -- Set ε := c₀ * (1 + |s.im|) ^ (-A) ∈ (0, 1 / 2]
      let ε : ℝ := c₀ * ((1 + |s.im|) ^ (-A))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hε_le_half : ε ≤ (1 / 2 : ℝ) := by
        dsimp [ε]
        have hrp_le1 : (1 + |s.im|) ^ (-A) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1y (by linarith)
        calc c₀ * ((1 + |s.im|) ^ (-A)) ≤ c₀ * 1 :=
              mul_le_mul_of_nonneg_left hrp_le1 hc₀_pos.le
          _ ≤ 1 / 2 := by rw [mul_one]; exact hc₀_le_half
      have hzeta_s_lo : c_low * ((1 + |s.im|) ^ (-M_exp)) ≤ ‖riemannZeta s‖ := by
        have hs_decomp : s = (1 : ℂ) + (((s.re - 1 : ℝ)) : ℂ) + I * (s.im : ℂ) := by
          apply Complex.ext <;> simp
        by_cases hx_ge : ε ≤ s.re - 1
        · have hx0 : 0 < s.re - 1 := lt_of_lt_of_le hε_pos hx_ge
          have hx1 : s.re - 1 ≤ 1 := by linarith
          have h1 := h341 (s.re - 1) hx0 hx1
          rw [← hs_decomp] at h1
          refine le_trans ?_ h1
          have hrp_ge : ε ^ ((3 : ℝ) / 4) ≤ (s.re - 1) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow hε_pos.le hx_ge (by norm_num)
          have hε_rpow :
              c₁ * (ε ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) =
                (2 * c_low) * ((1 + |s.im|) ^ (-M_exp)) := by
            dsimp [ε, c_low, M_exp]
            rw [Real.mul_rpow hc₀_pos.le (by positivity),
              ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|)]
            calc c₁ * (c₀ ^ ((3 : ℝ) / 4) * (1 + |s.im|) ^ (-A * ((3 : ℝ) / 4))) *
                  (1 + |s.im|) ^ (-(N / 4))
                = (c₁ * c₀ ^ ((3 : ℝ) / 4)) *
                    ((1 + |s.im|) ^ (-A * ((3 : ℝ) / 4)) * (1 + |s.im|) ^ (-(N / 4))) := by ring
              _ = (2 * (1 / 2 * c₁ * c₀ ^ ((3 : ℝ) / 4))) *
                    ((1 + |s.im|) ^ (-((3 / 4 : ℝ) * A + N / 4))) := by
                  rw [← Real.rpow_add (by positivity : 0 < 1 + |s.im|)]
                  congr 1; · ring
                  · congr 1; ring
          calc c_low * ((1 + |s.im|) ^ (-M_exp))
              ≤ (2 * c_low) * ((1 + |s.im|) ^ (-M_exp)) := by
                have : 0 < ((1 + |s.im|) ^ (-M_exp)) := by positivity
                nlinarith
            _ = c₁ * (ε ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) := hε_rpow.symm
            _ ≤ c₁ * ((s.re - 1) ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrp_ge hc₁_pos.le) (by positivity)
        · push Not at hx_ge
          -- Compare s with s_ε := 1 + ε + I * s.im via Cauchy derivative bound on [s.re, 1 + ε]
          let s_ε : ℂ := (1 : ℂ) + (ε : ℂ) + I * (s.im : ℂ)
          have hs_ε_lo : (2 * c_low) * ((1 + |s.im|) ^ (-M_exp)) ≤ ‖riemannZeta s_ε‖ := by
            have h1 := h341 ε hε_pos (by linarith)
            refine le_trans ?_ h1
            dsimp [ε, c_low, M_exp]
            rw [Real.mul_rpow hc₀_pos.le (by positivity),
              ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|)]
            have hEq :
                (2 * (1 / 2 * c₁ * c₀ ^ ((3 : ℝ) / 4))) *
                    ((1 + |s.im|) ^ (-((3 / 4 : ℝ) * A + N / 4))) =
                  c₁ * (c₀ ^ ((3 : ℝ) / 4) * (1 + |s.im|) ^ (-A * ((3 : ℝ) / 4))) *
                    (1 + |s.im|) ^ (-(N / 4)) := by
              calc (2 * (1 / 2 * c₁ * c₀ ^ ((3 : ℝ) / 4))) *
                      ((1 + |s.im|) ^ (-((3 / 4 : ℝ) * A + N / 4)))
                  = (c₁ * c₀ ^ ((3 : ℝ) / 4)) *
                      ((1 + |s.im|) ^ (-A * ((3 : ℝ) / 4) + -(N / 4))) := by
                    congr 1; · ring
                    · congr 1; ring
                _ = c₁ * (c₀ ^ ((3 : ℝ) / 4) * (1 + |s.im|) ^ (-A * ((3 : ℝ) / 4))) *
                      (1 + |s.im|) ^ (-(N / 4)) := by
                    rw [Real.rpow_add (by positivity : 0 < 1 + |s.im|)]; ring
            exact hEq.le
          -- Bound ‖deriv riemannZeta (t + I * s.im)‖ ≤ 2 * K₁ * (1 + |s.im|)^N for t ∈ [1, 3/2]
          have hderiv_le : ∀ t ∈ Set.Icc s.re (1 + ε),
              ‖deriv riemannZeta ((t : ℂ) + I * (s.im : ℂ))‖ ≤
                2 * K₁ * ((1 + |s.im|) ^ N) := by
            intro t ht
            let z : ℂ := (t : ℂ) + I * (s.im : ℂ)
            have hdiff_ball : DiffContOnCl ℂ riemannZeta (Metric.ball z (1 / 2)) := by
              refine DifferentiableOn.diffContOnCl ?_
              rw [closure_ball z (by norm_num : (1 / 2 : ℝ) ≠ 0)]
              intro u hu
              have hu_ne1 : u ≠ 1 := by
                intro h
                have hdist : ‖u - z‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
                have him := (Complex.abs_im_le_norm (u - z)).trans hdist
                have him_eq : |(u - z).im| = |s.im| := by
                  rw [h]; dsimp [z]; simp
                rw [him_eq] at him
                linarith
              exact (differentiableAt_riemannZeta hu_ne1).differentiableWithinAt
            have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
              (by norm_num : (0 : ℝ) < 1 / 2) hdiff_ball
              (C := K₁ * ((1 + |s.im|) ^ N)) (fun u hu => by
                have huz : ‖u - z‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
                have hre_d := (Complex.abs_re_le_norm (u - z)).trans huz.le
                have him_d := (Complex.abs_im_le_norm (u - z)).trans huz.le
                have hre_eq : (u - z).re = u.re - t := by dsimp [z]; simp
                have him_eq : (u - z).im = u.im - s.im := by dsimp [z]; simp
                rw [hre_eq] at hre_d
                rw [him_eq] at him_d
                have hre_pair := abs_le.mp hre_d
                refine hZ_upper u (by linarith [ht.1]) (by linarith [ht.2]) ?_ ?_
                · have htri := abs_sub_abs_le_abs_sub s.im u.im
                  rw [abs_sub_comm] at htri
                  linarith
                · calc |u.im| = |(u.im - s.im) + s.im| := by ring_nf
                    _ ≤ |u.im - s.im| + |s.im| := abs_add_le _ _
                    _ ≤ 1 / 2 + |s.im| := by linarith
                    _ ≤ 2 * |s.im| + 1 := by linarith)
            calc ‖deriv riemannZeta z‖ ≤ (K₁ * ((1 + |s.im|) ^ N)) / (1 / 2 : ℝ) := hcauchy
              _ = 2 * K₁ * ((1 + |s.im|) ^ N) := by ring
          -- Horizontal segment difference via Convex.norm_image_sub_le_of_norm_deriv_le over ℂ
          let S_seg : Set ℂ := {z : ℂ | z.re ∈ Set.Icc s.re (1 + ε) ∧ z.im = s.im}
          have hS_conv : Convex ℝ S_seg := by
            intro u hu v hv a b ha hb hab
            refine ⟨?_, ?_⟩
            · have hc := convex_Icc s.re (1 + ε) hu.1 hv.1 ha hb hab
              simpa [smul_eq_mul] using hc
            · simp only [add_im, smul_im, hu.2, hv.2]
              calc a * s.im + b * s.im = (a + b) * s.im := by ring
                _ = s.im := by rw [hab, one_mul]
          have hS_eq : ∀ z ∈ S_seg, z = (z.re : ℂ) + I * (s.im : ℂ) := by
            intro z hz; apply Complex.ext <;> simp [hz.2]
          have hS_diff : ∀ z ∈ S_seg, DifferentiableAt ℂ riemannZeta z := by
            intro z hz
            have hne1 : z ≠ 1 := by
              intro h; have := congrArg Complex.im h; simp [hz.2] at this
              rw [this, abs_zero] at hs_im; linarith
            exact differentiableAt_riemannZeta hne1
          have hS_bnd : ∀ z ∈ S_seg, ‖deriv riemannZeta z‖ ≤ 2 * K₁ * ((1 + |s.im|) ^ N) := by
            intro z hz
            rw [hS_eq z hz]
            exact hderiv_le z.re hz.1
          have hs_mem_seg : s ∈ S_seg := ⟨Set.left_mem_Icc.mpr (by linarith), rfl⟩
          have hse_mem_seg : s_ε ∈ S_seg :=
            ⟨⟨by dsimp [s_ε]; simp; linarith, by dsimp [s_ε]; simp⟩, by dsimp [s_ε]; simp⟩
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
            hS_diff hS_bnd hS_conv hs_mem_seg hse_mem_seg
          have hdiff_le : ‖riemannZeta s_ε - riemannZeta s‖ ≤
              c_low * ((1 + |s.im|) ^ (-M_exp)) := by
            have hsub_eq : s_ε - s = ((1 + ε - s.re : ℝ) : ℂ) := by
              dsimp [s_ε]; apply Complex.ext <;> simp
            rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith : 0 < 1 + ε - s.re)] at hmv
            have hlen : 1 + ε - s.re ≤ ε := by linarith
            calc ‖riemannZeta s_ε - riemannZeta s‖
                ≤ (2 * K₁ * ((1 + |s.im|) ^ N)) * (1 + ε - s.re) := hmv
              _ ≤ (2 * K₁ * ((1 + |s.im|) ^ N)) * ε :=
                  mul_le_mul_of_nonneg_left hlen (by positivity)
              _ = (2 * K₁ * c₀) * ((1 + |s.im|) ^ (N - A)) := by
                  dsimp [ε]
                  rw [show (2 * K₁ * ((1 + |s.im|) ^ N)) * (c₀ * ((1 + |s.im|) ^ (-A))) =
                      (2 * K₁ * c₀) * (((1 + |s.im|) ^ N) * ((1 + |s.im|) ^ (-A))) by ring,
                    ← Real.rpow_add (by positivity : 0 < 1 + |s.im|), sub_eq_add_neg]
              _ ≤ c_low * ((1 + |s.im|) ^ (-M_exp)) := by
                  refine mul_le_mul ?_ ?_ (by positivity) hc_low_pos.le
                  · dsimp [c_low]
                    have : 2 * K₁ * c₀ ≤ 4 * K₁ * c₀ := by nlinarith [hK₁_gt1, hc₀_pos]
                    exact this.trans hc₀_small
                  · refine Real.rpow_le_rpow_of_exponent_le h1y ?_
                    dsimp [M_exp, A]; linarith [hN_ge1]
          have htri := norm_sub_norm_le (riemannZeta s_ε) (riemannZeta s)
          linarith
      rw [norm_inv, zetaMulSubOne_eq_of_ne hs_ne1, norm_mul]
      have hZ_lo : c_low * ((1 + |s.im|) ^ (-M_exp)) ≤ ‖s - 1‖ * ‖riemannZeta s‖ := by
        calc c_low * ((1 + |s.im|) ^ (-M_exp))
            = 1 * (c_low * ((1 + |s.im|) ^ (-M_exp))) := (one_mul _).symm
          _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ :=
              mul_le_mul hs1_ge1 hzeta_s_lo (by positivity) (norm_nonneg _)
      have hlo_pos : 0 < c_low * ((1 + |s.im|) ^ (-M_exp)) := by positivity
      have hinv := inv_anti₀ hlo_pos hZ_lo
      have hrhs_inv : (c_low * ((1 + |s.im|) ^ (-M_exp)))⁻¹ =
          (c_low⁻¹) * ((1 + |s.im|) ^ M_exp) := by
        rw [mul_inv, Real.rpow_neg (by positivity), inv_inv]
      rw [hrhs_inv] at hinv
      exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Exponential vertical decay of `U_mellin w = xiEntire (4 * w) / xiEntire (1 + 2 * w)` uniformly
on the closed strip `0 ≤ Re(w) ≤ 5 / 2`:
`‖U_mellin w‖ ≤ C * (1 + |w.im|) ^ B * exp (-(π / 2) * |w.im|)`. -/
theorem exists_U_mellin_vertical_exp_decay :
    ∃ (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ) / 2 →
        ‖U_mellin w‖ ≤ C * ((1 + |w.im|) ^ B) * Real.exp (-(Real.pi / 2) * |w.im|) := by
  let K_box : Set ℂ := Metric.closedBall (0 : ℂ) 4 ∩ {w : ℂ | 0 ≤ w.re}
  have hK_compact : IsCompact K_box :=
    (isCompact_closedBall (0 : ℂ) 4).inter_right (isClosed_le continuous_const continuous_re)
  have hU_cont_K : ContinuousOn U_mellin K_box :=
    (analyticOnNhd_U_mellin.continuousOn).mono (fun _ hw => mem_mellinZeroFreeOpen_of_nonneg_re hw.2)
  obtain ⟨w_max, _, hw_max⟩ :=
    hK_compact.exists_isMaxOn ⟨0, by simp [K_box]⟩ hU_cont_K.norm
  let M_box : ℝ := (‖U_mellin w_max‖ + 1) * Real.exp (Real.pi / 2)
  have hM_box_pos : 0 < M_box := by dsimp [M_box]; positivity
  obtain ⟨_, C_Gnum, M_Gnum, _, hCGnum_pos, hMGnum_nonneg, hG_num⟩ :=
    exists_gamma_strip_exp_bounds (a := (1 / 4 : ℝ)) (b := 5) (by norm_num) (by norm_num)
  obtain ⟨C_Znum, M_Znum, hCZnum_pos, hMZnum_nonneg, hZ_num⟩ :=
    exists_riemannZeta_vertical_strip_bound (1 / 2) 10 (by norm_num)
  obtain ⟨C_Gden, _, M_Gden, hCGden_pos, _, hMGden_nonneg, hG_den⟩ :=
    exists_gamma_strip_exp_bounds (a := (1 / 2 : ℝ)) (b := 3) (by norm_num) (by norm_num)
  obtain ⟨C_Pinv, M_Pinv, hCPinv_pos, hMPinv_nonneg, hP_inv⟩ :=
    exists_inv_zetaMulSubOne_vertical_bound
  let C_num : ℝ := 500 * C_Gnum * C_Znum * ((4 : ℝ) ^ (M_Gnum + M_Znum))
  let C_den_inv : ℝ := 4 * (Real.pi ^ (3 : ℝ)) * (C_Gden⁻¹) * C_Pinv *
    ((2 : ℝ) ^ (M_Gden + M_Pinv))
  let C_tot : ℝ := max M_box (C_num * C_den_inv)
  let B_tot : ℝ := M_Gnum + M_Znum + M_Gden + M_Pinv + 2
  refine ⟨C_tot, B_tot, lt_max_of_lt_left hM_box_pos, by dsimp [B_tot]; positivity, ?_⟩
  intro w hw_lo hw_hi
  have h1y : (1 : ℝ) ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
  by_cases hw_im : |w.im| < 1
  · have hw_mem : w ∈ K_box := by
      refine ⟨Metric.mem_closedBall.mpr ?_, hw_lo⟩
      rw [dist_zero_right]
      have hre : |w.re| ≤ (5 : ℝ) / 2 := abs_le.mpr ⟨by linarith, hw_hi⟩
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 5 / 2 + 1 := by linarith
        _ ≤ 4 := by norm_num
    have hle_max : ‖U_mellin w‖ ≤ ‖U_mellin w_max‖ := hw_max hw_mem
    have hexp_ge : Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(Real.pi / 2) * |w.im|) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hrpow_ge1 : (1 : ℝ) ≤ (1 + |w.im|) ^ B_tot :=
      Real.one_le_rpow h1y (by dsimp [B_tot]; positivity)
    calc ‖U_mellin w‖ ≤ ‖U_mellin w_max‖ + 1 := by linarith
      _ = M_box * Real.exp (-(Real.pi / 2)) := by
          dsimp [M_box]; rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ M_box * (1 * Real.exp (-(Real.pi / 2) * |w.im|)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp_ge hM_box_pos.le
      _ ≤ C_tot * ((1 + |w.im|) ^ B_tot) * Real.exp (-(Real.pi / 2) * |w.im|) := by
          rw [mul_assoc C_tot]
          exact mul_le_mul (le_max_left _ _)
            (mul_le_mul_of_nonneg_right hrpow_ge1 (Real.exp_pos _).le)
            (by positivity) (lt_max_of_lt_left hM_box_pos).le
  · push Not at hw_im
    let z₁ : ℂ := if (1 / 2 : ℝ) ≤ (4 * w).re then 4 * w else 1 - 4 * w
    have hz₁_eq : xiEntire (4 * w) = xiEntire z₁ := by
      dsimp [z₁]; split_ifs with h
      · rfl
      · exact (xiEntire_one_sub (4 * w)).symm
    have hz₁_re_lo : (1 / 2 : ℝ) ≤ z₁.re := by
      dsimp [z₁]; split_ifs with h
      · exact h
      · simp only [sub_re, one_re]; simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h ⊢; linarith
    have hz₁_re_hi : z₁.re ≤ 10 := by
      dsimp [z₁]; split_ifs <;> (simp at *; linarith)
    have hz₁_im : |z₁.im| = 4 * |w.im| := by
      dsimp [z₁]; split_ifs <;> simp [abs_mul]
    have hz₁_ne1 : z₁ ≠ 1 := by
      intro h; have : |z₁.im| = 0 := by rw [h]; simp
      linarith
    have hxi_num :
        ‖xiEntire (4 * w)‖ ≤
          C_num * ((1 + |w.im|) ^ (M_Gnum + M_Znum + 2)) * Real.exp (-Real.pi * |w.im|) := by
      rw [hz₁_eq, xiEntire_eq_mul_riemannZeta_of_re_pos (by linarith) hz₁_ne1, Gammaℝ_def]
      simp only [ ← mul_assoc, norm_mul ]
      have hpi_le : ‖(Real.pi : ℂ) ^ (-z₁ / 2)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [Real.pi_gt_three]) (by simp; linarith)
      have hz₁_norm : ‖z₁‖ ≤ 10 * (1 + |w.im|) := by
        have hre_abs : |z₁.re| ≤ 10 := abs_le.mpr ⟨by linarith, hz₁_re_hi⟩
        calc ‖z₁‖ ≤ |z₁.re| + |z₁.im| := Complex.norm_le_abs_re_add_abs_im z₁
          _ = |z₁.re| + 4 * |w.im| := by rw [hz₁_im]
          _ ≤ 10 * (1 + |w.im|) := by linarith [abs_nonneg w.im]
      have h1z₁_norm : ‖1 - z₁‖ ≤ 11 * (1 + |w.im|) := by
        calc ‖1 - z₁‖ ≤ 1 + ‖z₁‖ := by simpa using norm_sub_le (1 : ℂ) z₁
          _ ≤ 11 * (1 + |w.im|) := by linarith [abs_nonneg w.im]
      have hGz :
          ‖Gamma (z₁ / 2)‖ ≤
            C_Gnum * ((4 : ℝ) ^ M_Gnum) * ((1 + |w.im|) ^ M_Gnum) *
              Real.exp (-Real.pi * |w.im|) := by
        have hg := (hG_num (z₁ / 2) (by simp; linarith) (by simp; linarith)).2
        have him_half : |(z₁ / 2).im| = 2 * |w.im| := by
          have : (z₁ / 2).im = z₁.im / 2 := by simp
          rw [this, abs_div, hz₁_im, show |(2 : ℝ)| = 2 by norm_num]; ring
        rw [him_half, show -(Real.pi / 2) * (2 * |w.im|) = -Real.pi * |w.im| by ring] at hg
        refine hg.trans ?_
        have h14 : 1 + 2 * |w.im| ≤ 4 * (1 + |w.im|) := by linarith [abs_nonneg w.im]
        have hrp : (1 + 2 * |w.im|) ^ M_Gnum ≤ ((4 : ℝ) ^ M_Gnum) * ((1 + |w.im|) ^ M_Gnum) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) h14 hMGnum_nonneg
        calc C_Gnum * ((1 + 2 * |w.im|) ^ M_Gnum) * Real.exp (-Real.pi * |w.im|)
            ≤ C_Gnum * (((4 : ℝ) ^ M_Gnum) * ((1 + |w.im|) ^ M_Gnum)) *
                Real.exp (-Real.pi * |w.im|) := by gcongr
          _ = C_Gnum * ((4 : ℝ) ^ M_Gnum) * ((1 + |w.im|) ^ M_Gnum) *
                Real.exp (-Real.pi * |w.im|) := by ring
      have hZz :
          ‖riemannZeta z₁‖ ≤ C_Znum * ((4 : ℝ) ^ M_Znum) * ((1 + |w.im|) ^ M_Znum) := by
        have hz := hZ_num z₁ hz₁_re_lo hz₁_re_hi (by rw [hz₁_im]; linarith)
        rw [hz₁_im] at hz
        refine hz.trans ?_
        have h14 : 1 + 4 * |w.im| ≤ 4 * (1 + |w.im|) := by linarith
        have hrp : (1 + 4 * |w.im|) ^ M_Znum ≤ ((4 : ℝ) ^ M_Znum) * ((1 + |w.im|) ^ M_Znum) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) h14 hMZnum_nonneg
        calc C_Znum * ((1 + 4 * |w.im|) ^ M_Znum)
            ≤ C_Znum * (((4 : ℝ) ^ M_Znum) * ((1 + |w.im|) ^ M_Znum)) := by gcongr
          _ = C_Znum * ((4 : ℝ) ^ M_Znum) * ((1 + |w.im|) ^ M_Znum) := by ring
      calc ‖z₁‖ * ‖1 - z₁‖ * ‖(Real.pi : ℂ) ^ (-z₁ / 2)‖ * ‖Gamma (z₁ / 2)‖ * ‖riemannZeta z₁‖
          ≤ (10 * (1 + |w.im|)) * (11 * (1 + |w.im|)) * 1 *
              (C_Gnum * ((4 : ℝ) ^ M_Gnum) * ((1 + |w.im|) ^ M_Gnum) *
                Real.exp (-Real.pi * |w.im|)) *
              (C_Znum * ((4 : ℝ) ^ M_Znum) * ((1 + |w.im|) ^ M_Znum)) := by
            refine mul_le_mul ?_ hZz (norm_nonneg _) (by positivity)
            refine mul_le_mul ?_ hGz (norm_nonneg _) (by positivity)
            refine mul_le_mul (mul_le_mul hz₁_norm h1z₁_norm (norm_nonneg _) (by positivity))
              hpi_le (norm_nonneg _) (by positivity)
        _ = (110 * C_Gnum * C_Znum * (((4 : ℝ) ^ M_Gnum) * ((4 : ℝ) ^ M_Znum))) *
              (((1 + |w.im|) ^ M_Gnum) * ((1 + |w.im|) ^ M_Znum) * ((1 + |w.im|) ^ (2 : ℝ))) *
              Real.exp (-Real.pi * |w.im|) := by
            rw [Real.rpow_two]; ring
        _ ≤ C_num * ((1 + |w.im|) ^ (M_Gnum + M_Znum + 2)) * Real.exp (-Real.pi * |w.im|) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
              ← Real.rpow_add (by positivity : 0 < 1 + |w.im|),
              ← Real.rpow_add (by positivity : 0 < 1 + |w.im|)]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.exp_pos _).le
            dsimp [C_num]
            have : (0 : ℝ) < C_Gnum * C_Znum * ((4 : ℝ) ^ (M_Gnum + M_Znum)) := by positivity
            nlinarith
    let z₂ : ℂ := 1 + 2 * w
    have hz₂_re_lo : (1 : ℝ) ≤ z₂.re := by
      dsimp [z₂]; simp; linarith
    have hz₂_re_hi : z₂.re ≤ 6 := by
      dsimp [z₂]; simp; linarith
    have hz₂_im : |z₂.im| = 2 * |w.im| := by dsimp [z₂]; simp [abs_mul]
    have hz₂_ne1 : z₂ ≠ 1 := by
      intro h; have : |z₂.im| = 0 := by rw [h]; simp
      linarith
    have hxi_den_inv :
        ‖(xiEntire z₂)⁻¹‖ ≤
          C_den_inv * ((1 + |w.im|) ^ (M_Gden + M_Pinv)) * Real.exp ((Real.pi / 2) * |w.im|) := by
      have hxi_eq :
          xiEntire z₂ =
            (-z₂) * ((Real.pi : ℂ) ^ (-z₂ / 2)) * Gamma (z₂ / 2) * zetaMulSubOne z₂ := by
        rw [xiEntire_eq_mul_riemannZeta_of_re_pos (by linarith) hz₂_ne1, Gammaℝ_def,
          zetaMulSubOne_eq_of_ne hz₂_ne1]
        ring
      rw [hxi_eq]
      have hmul_inv : ((-z₂) * ((Real.pi : ℂ) ^ (-z₂ / 2)) * Gamma (z₂ / 2) * zetaMulSubOne z₂)⁻¹ =
          (zetaMulSubOne z₂)⁻¹ * (Gamma (z₂ / 2))⁻¹ * ((Real.pi : ℂ) ^ (-z₂ / 2))⁻¹ * (-z₂)⁻¹ := by
        rw [mul_inv, mul_inv, mul_inv]; ring
      rw [hmul_inv, norm_mul, norm_mul, norm_mul]
      have hP_le :
          ‖(zetaMulSubOne z₂)⁻¹‖ ≤
            C_Pinv * ((2 : ℝ) ^ M_Pinv) * ((1 + |w.im|) ^ M_Pinv) := by
        have hp := hP_inv z₂ hz₂_re_lo hz₂_re_hi
        rw [hz₂_im] at hp
        refine hp.trans ?_
        have h12 : 1 + 2 * |w.im| ≤ 2 * (1 + |w.im|) := by linarith
        have hrp : (1 + 2 * |w.im|) ^ M_Pinv ≤ ((2 : ℝ) ^ M_Pinv) * ((1 + |w.im|) ^ M_Pinv) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) h12 hMPinv_nonneg
        calc C_Pinv * ((1 + 2 * |w.im|) ^ M_Pinv)
            ≤ C_Pinv * (((2 : ℝ) ^ M_Pinv) * ((1 + |w.im|) ^ M_Pinv)) := by gcongr
          _ = C_Pinv * ((2 : ℝ) ^ M_Pinv) * ((1 + |w.im|) ^ M_Pinv) := by ring
      have hG_inv_le :
          ‖(Gamma (z₂ / 2))⁻¹‖ ≤
            (C_Gden⁻¹) * ((2 : ℝ) ^ M_Gden) * ((1 + |w.im|) ^ M_Gden) *
              Real.exp ((Real.pi / 2) * |w.im|) := by
        have hg := (hG_den (z₂ / 2) (by simp; linarith) (by simp; linarith)).1
        have him_half : |(z₂ / 2).im| = |w.im| := by
          have : (z₂ / 2).im = z₂.im / 2 := by simp
          rw [this, abs_div, hz₂_im, show |(2 : ℝ)| = 2 by norm_num]; ring
        rw [him_half] at hg
        rw [norm_inv]
        have hlo_pos :
            0 < C_Gden * ((1 + |w.im|) ^ (-M_Gden)) * Real.exp (-(Real.pi / 2) * |w.im|) := by
          positivity
        have hinv1 := inv_anti₀ hlo_pos hg
        refine hinv1.trans ?_
        rw [mul_inv, mul_inv, Real.rpow_neg (by positivity), inv_inv, ← Real.exp_neg,
          neg_mul, neg_neg]
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ M_Gden := Real.one_le_rpow (by norm_num) hMGden_nonneg
        calc C_Gden⁻¹ * ((1 + |w.im|) ^ M_Gden) * Real.exp ((Real.pi / 2) * |w.im|)
            = 1 * (C_Gden⁻¹ * ((1 + |w.im|) ^ M_Gden) * Real.exp ((Real.pi / 2) * |w.im|)) := by
                ring
          _ ≤ ((2 : ℝ) ^ M_Gden) *
                (C_Gden⁻¹ * ((1 + |w.im|) ^ M_Gden) * Real.exp ((Real.pi / 2) * |w.im|)) :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
          _ = C_Gden⁻¹ * ((2 : ℝ) ^ M_Gden) * ((1 + |w.im|) ^ M_Gden) *
                Real.exp ((Real.pi / 2) * |w.im|) := by ring
      have hpi_inv_le : ‖((Real.pi : ℂ) ^ (-z₂ / 2))⁻¹‖ ≤ Real.pi ^ (3 : ℝ) := by
        rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
          ← Real.rpow_neg Real.pi_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
          (by simp; linarith)
      have hz₂_inv_le : ‖(-z₂)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_neg]
        have : (1 : ℝ) ≤ ‖z₂‖ := by
          calc (1 : ℝ) ≤ 2 * |w.im| := by linarith
            _ = |z₂.im| := hz₂_im.symm
            _ ≤ ‖z₂‖ := Complex.abs_im_le_norm z₂
        exact inv_le_one_of_one_le₀ this
      calc ‖(zetaMulSubOne z₂)⁻¹‖ *
            ‖(Gamma (z₂ / 2))⁻¹‖ * ‖((Real.pi : ℂ) ^ (-z₂ / 2))⁻¹‖ * ‖(-z₂)⁻¹‖
          ≤ (C_Pinv * ((2 : ℝ) ^ M_Pinv) * ((1 + |w.im|) ^ M_Pinv)) *
              ((C_Gden⁻¹) * ((2 : ℝ) ^ M_Gden) * ((1 + |w.im|) ^ M_Gden) *
                Real.exp ((Real.pi / 2) * |w.im|)) *
              (Real.pi ^ (3 : ℝ)) * 1 := by
            refine mul_le_mul ?_ hz₂_inv_le (norm_nonneg _) (by positivity)
            refine mul_le_mul ?_ hpi_inv_le (norm_nonneg _) (by positivity)
            exact mul_le_mul hP_le hG_inv_le (norm_nonneg _) (by positivity)
        _ = ((Real.pi ^ (3 : ℝ)) * (C_Gden⁻¹) * C_Pinv *
              (((2 : ℝ) ^ M_Gden) * ((2 : ℝ) ^ M_Pinv))) *
              (((1 + |w.im|) ^ M_Gden) * ((1 + |w.im|) ^ M_Pinv)) *
              Real.exp ((Real.pi / 2) * |w.im|) := by ring
        _ ≤ C_den_inv * ((1 + |w.im|) ^ (M_Gden + M_Pinv)) *
              Real.exp ((Real.pi / 2) * |w.im|) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by positivity : 0 < 1 + |w.im|)]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.exp_pos _).le
            dsimp [C_den_inv]
            have : 0 < (Real.pi ^ (3 : ℝ)) * (C_Gden⁻¹) * C_Pinv *
                ((2 : ℝ) ^ (M_Gden + M_Pinv)) := by positivity
            linarith
    unfold U_mellin
    rw [div_eq_mul_inv, norm_mul]
    calc ‖xiEntire (4 * w)‖ * ‖(xiEntire z₂)⁻¹‖
        ≤ (C_num * ((1 + |w.im|) ^ (M_Gnum + M_Znum + 2)) * Real.exp (-Real.pi * |w.im|)) *
            (C_den_inv * ((1 + |w.im|) ^ (M_Gden + M_Pinv)) *
              Real.exp ((Real.pi / 2) * |w.im|)) :=
          mul_le_mul hxi_num hxi_den_inv (norm_nonneg _) (by positivity)
      _ = (C_num * C_den_inv) *
            (((1 + |w.im|) ^ (M_Gnum + M_Znum + 2)) * ((1 + |w.im|) ^ (M_Gden + M_Pinv))) *
            (Real.exp (-Real.pi * |w.im|) * Real.exp ((Real.pi / 2) * |w.im|)) := by ring
      _ = (C_num * C_den_inv) * ((1 + |w.im|) ^ B_tot) * Real.exp (-(Real.pi / 2) * |w.im|) := by
          rw [← Real.rpow_add (by positivity : 0 < 1 + |w.im|), ← Real.exp_add]
          have hB_eq : (M_Gnum + M_Znum + 2) + (M_Gden + M_Pinv) = B_tot := by
            dsimp [B_tot]; ring
          have hexp_eq : -Real.pi * |w.im| + (Real.pi / 2) * |w.im| =
              -(Real.pi / 2) * |w.im| := by ring
          rw [hB_eq, hexp_eq]
      _ ≤ C_tot * ((1 + |w.im|) ^ B_tot) * Real.exp (-(Real.pi / 2) * |w.im|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            (Real.exp_pos _).le

/-! ## 4. Archimedean Unit-Split & General Angle-Split Mellin–Barnes Kernels -/

/-- Unit-split elliptic Mellin–Barnes kernel
$E_\kappa(w) = \frac{U(w)}{(\kappa - 1/2) + w} \prod_{m = 2}^{\kappa - 1} \frac{(m - 1/2) - w}{(m - 1/2) + w}$. -/
def E_unit (κ : ℕ) (w : ℂ) : ℂ :=
  (U_mellin w / ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)) *
    ∏ m ∈ Finset.Ico 2 κ,
      (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) / ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w))

@[simp] lemma E_unit_zero {κ : ℕ} (_hκ : 2 ≤ κ) :
    E_unit κ 0 = ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹ := by
  unfold E_unit
  rw [U_mellin_zero, add_zero, one_div]
  have hprod :
      (∏ m ∈ Finset.Ico 2 κ,
        (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - 0) /
          ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + 0))) = 1 := by
    refine Finset.prod_eq_one (fun m hm => ?_)
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hne : ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ)) ≠ 0 :=
      ofReal_ne_zero.mpr (by linarith)
    rw [sub_zero, add_zero, div_self hne]
  rw [hprod, mul_one]

lemma E_unit_conj (κ : ℕ) (w : ℂ) : E_unit κ (conj w) = conj (E_unit κ w) := by
  unfold E_unit
  rw [U_mellin_conj, map_mul, map_div₀, map_prod]
  congr 1
  · congr 1
    rw [map_add, Complex.conj_ofReal]
  · refine Finset.prod_congr rfl (fun m _ => ?_)
    rw [map_div₀, map_sub, map_add, Complex.conj_ofReal]

theorem analyticOnNhd_E_unit {κ : ℕ} (hκ : 2 ≤ κ) :
    AnalyticOnNhd ℂ (E_unit κ) mellinZeroFreeOpen := by
  intro w hw
  have hw' : -(3 : ℝ) / 2 < w.re := hw.1
  have hκ_real : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hden_ne : ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w) ≠ 0 := by
    intro h
    have : ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w).re = 0 := by rw [h]; simp
    simp only [add_re, ofReal_re] at this
    linarith
  have hfirst : AnalyticAt ℂ
      (fun z : ℂ => U_mellin z / ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z)) w :=
    (analyticOnNhd_U_mellin w hw).div (by fun_prop) hden_ne
  have hprod : ∀ S : Finset ℕ, (∀ m ∈ S, 2 ≤ m) →
      AnalyticAt ℂ
        (fun z : ℂ => ∏ m ∈ S,
          (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
            ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z))) w := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro _; exact analyticAt_const
    | cons a s has ih =>
        intro hS
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hS a (Finset.mem_cons_self a s)
        have hne : ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w) ≠ 0 := by
          intro h
          have : ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w).re = 0 := by rw [h]; simp
          simp only [add_re, ofReal_re] at this; linarith
        have ha : AnalyticAt ℂ
            (fun z : ℂ =>
              ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
                ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z)) w :=
          (by fun_prop : AnalyticAt ℂ _ w).div (by fun_prop) hne
        have hs := ih (fun m hm => hS m (Finset.mem_cons_of_mem hm))
        have hfn : (fun z : ℂ => ∏ m ∈ Finset.cons a s has,
            (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
              ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z))) =
            (fun z : ℂ =>
              (((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
                ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z)) *
              ∏ m ∈ s,
                (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
                  ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z))) := by
          funext z; exact Finset.prod_cons has
        rw [hfn]; exact ha.mul hs
  exact hfirst.mul (hprod (Finset.Ico 2 κ) (fun _ hm => (Finset.mem_Ico.mp hm).1))

theorem meromorphicOn_E_unit (κ : ℕ) (U : Set ℂ) : MeromorphicOn (E_unit κ) U := by
  intro w hw
  have h1 : MeromorphicAt
      (fun z : ℂ => U_mellin z / ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z)) w :=
    (meromorphicOn_U_mellin U w hw).div ((by fun_prop : AnalyticAt ℂ _ w).meromorphicAt)
  have h2 : ∀ S : Finset ℕ, MeromorphicAt
      (fun z : ℂ => ∏ m ∈ S,
        (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
          ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z))) w := by
    intro S
    induction S using Finset.cons_induction with
    | empty => exact analyticAt_const.meromorphicAt
    | cons a s has ih =>
        have ha : MeromorphicAt (fun z : ℂ =>
            ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
              ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z)) w :=
          ((by fun_prop : AnalyticAt ℂ _ w).meromorphicAt).div
            ((by fun_prop : AnalyticAt ℂ _ w).meromorphicAt)
        have hfn : (fun z : ℂ => ∏ m ∈ Finset.cons a s has,
            (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
              ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z))) =
            (fun z : ℂ =>
              (((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
                ((((a : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z)) *
              ∏ m ∈ s,
                (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - z) /
                  ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + z))) := by
          funext z; exact Finset.prod_cons has
        rw [hfn]; exact ha.mul ih
  exact h1.mul (h2 (Finset.Ico 2 κ))

/-- Numerator $w e^{(1 - 2w) x_0} + (w - 1/2) e^{2 w x_0}$ of the pre-Poisson theta-split multiplier. -/
def N_split (x₀ : ℝ) (w : ℂ) : ℂ :=
  w * Complex.exp ((1 - 2 * w) * (x₀ : ℂ)) + (w - (1 / 2 : ℂ)) * Complex.exp (2 * w * (x₀ : ℂ))

theorem differentiable_N_split (x₀ : ℝ) : Differentiable ℂ (N_split x₀) := by
  unfold N_split; fun_prop

@[simp] lemma N_split_zero_left (w : ℂ) : N_split 0 w = 2 * w - (1 / 2 : ℂ) := by
  unfold N_split; simp; ring

@[simp] lemma N_split_zero_right (x₀ : ℝ) : N_split x₀ 0 = -(1 / 2 : ℂ) := by
  unfold N_split; simp

@[simp] lemma N_split_quarter (x₀ : ℝ) : N_split x₀ (1 / 4 : ℂ) = 0 := by
  unfold N_split
  have h1 : (1 - 2 * (1 / 4 : ℂ)) * (x₀ : ℂ) = (x₀ : ℂ) / 2 := by ring
  have h2 : 2 * (1 / 4 : ℂ) * (x₀ : ℂ) = (x₀ : ℂ) / 2 := by ring
  rw [h1, h2]; ring

@[simp] lemma N_split_half (x₀ : ℝ) : N_split x₀ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
  unfold N_split
  have h1 : (1 - 2 * (1 / 2 : ℂ)) * (x₀ : ℂ) = 0 := by ring
  rw [h1]; simp

/-- Entire pre-Poisson split multiplier $G_{x_0}(w)$, extending
$\frac{w e^{(1 - 2w) x_0} + (w - 1/2) e^{2 w x_0}}{2w - 1/2}$ across its removable singularity at
$w = 1/4$ via `dslope`. -/
def G_split (x₀ : ℝ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * dslope (N_split x₀) (1 / 4 : ℂ) w

theorem differentiable_G_split (x₀ : ℝ) : Differentiable ℂ (G_split x₀) := by
  have hd : DifferentiableOn ℂ (dslope (N_split x₀) (1 / 4 : ℂ)) Set.univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr (differentiable_N_split x₀).differentiableOn
  exact (differentiableOn_univ.mp hd).const_mul (1 / 2 : ℂ)

lemma mul_G_split (x₀ : ℝ) (w : ℂ) :
    (2 * w - (1 / 2 : ℂ)) * G_split x₀ w = N_split x₀ w := by
  unfold G_split
  have h := sub_smul_dslope_of_zero (N_split_quarter x₀) w
  rw [smul_eq_mul] at h
  calc (2 * w - (1 / 2 : ℂ)) * ((1 / 2 : ℂ) * dslope (N_split x₀) (1 / 4 : ℂ) w)
      = (w - (1 / 4 : ℂ)) * dslope (N_split x₀) (1 / 4 : ℂ) w := by ring
    _ = N_split x₀ w := h

lemma G_split_eq_div {x₀ : ℝ} {w : ℂ} (hw : 2 * w - (1 / 2 : ℂ) ≠ 0) :
    G_split x₀ w = N_split x₀ w / (2 * w - (1 / 2 : ℂ)) := by
  apply mul_left_cancel₀ hw
  rw [mul_G_split, mul_div_cancel₀ _ hw]

@[simp] lemma G_split_zero_left (w : ℂ) : G_split 0 w = 1 := by
  have h_away : ∀ z : ℂ, 2 * z - (1 / 2 : ℂ) ≠ 0 → G_split 0 z = 1 := by
    intro z hz
    rw [G_split_eq_div hz, N_split_zero_left, div_self hz]
  have hana : AnalyticOnNhd ℂ (G_split 0) Set.univ :=
    fun z _ => (differentiable_G_split 0).analyticAt z
  have hEq : EqOn (G_split 0) (fun _ => (1 : ℂ)) Set.univ := by
    refine hana.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) isPreconnected_univ (Set.mem_univ (0 : ℂ)) ?_
    filter_upwards [(isOpen_compl_singleton (x := (1 / 4 : ℂ))).mem_nhds
      (by norm_num : (0 : ℂ) ≠ (1 / 4 : ℂ))] with z hz
    have hzne : z ≠ (1 / 4 : ℂ) := hz
    exact h_away z (by intro h; apply hzne; linear_combination (1 / 2 : ℂ) * h)
  exact hEq (Set.mem_univ w)

@[simp] lemma G_split_zero_right (x₀ : ℝ) : G_split x₀ 0 = 1 := by
  rw [G_split_eq_div (by norm_num), N_split_zero_right]; norm_num

@[simp] lemma G_split_half (x₀ : ℝ) : G_split x₀ (1 / 2 : ℂ) = 1 := by
  rw [G_split_eq_div (by norm_num), N_split_half]; norm_num

lemma G_split_conj (x₀ : ℝ) (w : ℂ) : G_split x₀ (conj w) = conj (G_split x₀ w) := by
  have hhalf_conj : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
  have h2_conj : conj (2 : ℂ) = (2 : ℂ) := by simp [map_ofNat]
  have h_away : ∀ z : ℂ, 2 * z - (1 / 2 : ℂ) ≠ 0 → G_split x₀ (conj z) = conj (G_split x₀ z) := by
    intro z hz
    have hcz : 2 * conj z - (1 / 2 : ℂ) ≠ 0 := by
      intro h; apply hz
      have h1 := congrArg conj h
      rw [map_sub, map_mul, h2_conj, hhalf_conj, Complex.conj_conj, map_zero] at h1
      exact h1
    rw [G_split_eq_div hz, G_split_eq_div hcz]
    unfold N_split
    rw [map_div₀, map_add, map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    simp [map_ofNat]
  by_cases hw : 2 * w - (1 / 2 : ℂ) = 0
  · have hw_eq : w = (1 / 4 : ℂ) := by linear_combination (1 / 2 : ℂ) * hw
    rw [hw_eq]
    have hcr : conj (1 / 4 : ℂ) = (1 / 4 : ℂ) := by simp [map_ofNat]
    rw [hcr]
    have hc := (differentiable_G_split x₀).continuous
    let γ : ℝ → ℂ := fun t => (((1 / 4 : ℝ) + t : ℝ) : ℂ)
    have hγ0 : γ 0 = (1 / 4 : ℂ) := by dsimp [γ]; push_cast; norm_num
    have hlim1 : Tendsto (fun t : ℝ => G_split x₀ (γ t))
        (𝓝[≠] 0) (𝓝 (G_split x₀ (1 / 4 : ℂ))) := by
      have hcont : Continuous (fun t : ℝ => G_split x₀ (γ t)) := hc.comp (by dsimp [γ]; fun_prop)
      rw [← hγ0]
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun t : ℝ => conj (G_split x₀ (γ t)))
        (𝓝[≠] 0) (𝓝 (conj (G_split x₀ (1 / 4 : ℂ)))) :=
      (Complex.continuous_conj.tendsto _).comp hlim1
    have hev : (fun t : ℝ => G_split x₀ (γ t)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => conj (G_split x₀ (γ t))) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      have hne : 2 * γ t - (1 / 2 : ℂ) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        dsimp [γ] at hre
        simp at hre
        exact ht_ne (by linarith)
      have hc_real : conj (γ t) = γ t := Complex.conj_ofReal _
      have ha := h_away (γ t) hne
      rwa [hc_real] at ha
    exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)
  · exact h_away w hw

/-- Entire difference-quotient kernel $D_{x_0}(w) = (G_{x_0}(w) - 1) / (w - 1/2)$ extending across
the removable singularity at $w = 1/2$ via `dslope`. -/
def D_split (x₀ : ℝ) (w : ℂ) : ℂ :=
  dslope (G_split x₀) (1 / 2 : ℂ) w

theorem differentiable_D_split (x₀ : ℝ) : Differentiable ℂ (D_split x₀) := by
  have hd : DifferentiableOn ℂ (dslope (G_split x₀) (1 / 2 : ℂ)) Set.univ :=
    (Complex.differentiableOn_dslope univ_mem).mpr (differentiable_G_split x₀).differentiableOn
  exact differentiableOn_univ.mp hd

lemma mul_D_split (x₀ : ℝ) (w : ℂ) :
    (w - (1 / 2 : ℂ)) * D_split x₀ w = G_split x₀ w - 1 := by
  unfold D_split
  have h := sub_smul_dslope (G_split x₀) (1 / 2 : ℂ) w
  rw [smul_eq_mul, G_split_half] at h
  exact h

lemma D_split_eq_div {x₀ : ℝ} {w : ℂ} (hw : w ≠ (1 / 2 : ℂ)) :
    D_split x₀ w = (G_split x₀ w - 1) / (w - (1 / 2 : ℂ)) := by
  have hne : w - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hw
  apply mul_left_cancel₀ hne
  rw [mul_D_split, mul_div_cancel₀ _ hne]

@[simp] lemma D_split_zero_left (w : ℂ) : D_split 0 w = 0 := by
  unfold D_split
  have hconst : G_split 0 = fun _ => (1 : ℂ) := funext G_split_zero_left
  rw [hconst]
  by_cases hw : w = (1 / 2 : ℂ)
  · subst hw; simp [dslope]
  · rw [dslope_of_ne _ hw, slope]; simp

@[simp] lemma D_split_zero_right (x₀ : ℝ) : D_split x₀ 0 = 0 := by
  rw [D_split_eq_div (by norm_num), G_split_zero_right]; simp

lemma norm_N_split_le {x₀ : ℝ} {X : ℝ} (_hX : 0 ≤ X) (hx : |x₀| ≤ X) (w : ℂ) :
    ‖N_split x₀ w‖ ≤ (2 * ‖w‖ + 1) * Real.exp ((2 * ‖w‖ + 1) * X) := by
  unfold N_split
  have he1 : ‖Complex.exp ((1 - 2 * w) * (x₀ : ℂ))‖ ≤ Real.exp ((2 * ‖w‖ + 1) * X) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (((1 - 2 * w) * (x₀ : ℂ))).re
        ≤ ‖(1 - 2 * w) * (x₀ : ℂ)‖ := Complex.re_le_norm _
      _ = ‖1 - 2 * w‖ * |x₀| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (1 + 2 * ‖w‖) * X := by
          refine mul_le_mul ?_ hx (abs_nonneg _) (by positivity)
          calc ‖1 - 2 * w‖ ≤ ‖(1 : ℂ)‖ + ‖2 * w‖ := norm_sub_le _ _
            _ = 1 + 2 * ‖w‖ := by rw [norm_one, norm_mul, Complex.norm_ofNat]
      _ = (2 * ‖w‖ + 1) * X := by ring
  have he2 : ‖Complex.exp (2 * w * (x₀ : ℂ))‖ ≤ Real.exp ((2 * ‖w‖ + 1) * X) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (2 * w * (x₀ : ℂ)).re
        ≤ ‖2 * w * (x₀ : ℂ)‖ := Complex.re_le_norm _
      _ = 2 * ‖w‖ * |x₀| := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (2 * ‖w‖ + 1) * X := by
          have : 2 * ‖w‖ * |x₀| ≤ 2 * ‖w‖ * X :=
            mul_le_mul_of_nonneg_left hx (by positivity)
          nlinarith [norm_nonneg w]
  calc ‖w * Complex.exp ((1 - 2 * w) * (x₀ : ℂ)) + (w - (1 / 2 : ℂ)) * Complex.exp (2 * w * (x₀ : ℂ))‖
      ≤ ‖w‖ * ‖Complex.exp ((1 - 2 * w) * (x₀ : ℂ))‖ +
          ‖w - (1 / 2 : ℂ)‖ * ‖Complex.exp (2 * w * (x₀ : ℂ))‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ ‖w‖ * Real.exp ((2 * ‖w‖ + 1) * X) +
          (‖w‖ + 1) * Real.exp ((2 * ‖w‖ + 1) * X) := by
        gcongr
        calc ‖w - (1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖w‖ + 1 := by norm_num
    _ = (2 * ‖w‖ + 1) * Real.exp ((2 * ‖w‖ + 1) * X) := by ring

/-- Uniform vertical strip bound on `G_split x₀ w` and `D_split x₀ w` for `|x₀| ≤ X` and
`w.re ∈ [a, b]`. -/
lemma exists_G_D_split_strip_bound (a b X : ℝ) (hX : 0 ≤ X) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : ℝ) (w : ℂ), |x₀| ≤ X → a ≤ w.re → w.re ≤ b →
        ‖G_split x₀ w‖ ≤ C ∧ ‖D_split x₀ w‖ ≤ C := by
  let S : ℝ := max (|a|) (|b|) + 1
  have hS_pos : 0 < S := by dsimp [S]; positivity
  let E_hi : ℝ := Real.exp ((2 * S + 2) * X)
  have hE_pos : 0 < E_hi := Real.exp_pos _
  let R : ℝ := S + 3
  let M_circ : ℝ := (2 * R + 2) * Real.exp ((2 * R + 1) * X)
  let C : ℝ := 4 * E_hi * (S + 2) + 2 * R * (M_circ + 2)
  refine ⟨C, by dsimp [C, M_circ, R]; positivity, ?_⟩
  intro x₀ w hx hwa hwb
  have hw_re_abs : |w.re| ≤ S := by
    have : |w.re| ≤ max (|a|) (|b|) := by
      rcases le_or_gt 0 w.re with h0 | h0
      · rw [abs_of_nonneg h0]
        exact (hwb.trans (le_abs_self b)).trans (le_max_right _ _)
      · rw [abs_of_neg h0]
        have : -w.re ≤ |a| := (neg_le_neg hwa).trans (neg_le_abs a)
        exact this.trans (le_max_left _ _)
    dsimp [S]; linarith
  by_cases him : 1 ≤ |w.im|
  · have h2w_ge : 2 * |w.im| ≤ ‖2 * w - (1 / 2 : ℂ)‖ := by
      calc 2 * |w.im| = |(2 * w - (1 / 2 : ℂ)).im| := by simp [abs_mul]
        _ ≤ ‖2 * w - (1 / 2 : ℂ)‖ := Complex.abs_im_le_norm _
    have h2w_ne : 2 * w - (1 / 2 : ℂ) ≠ 0 := by
      intro h; rw [h, norm_zero] at h2w_ge; linarith
    have hw_half_ge : (1 : ℝ) ≤ ‖w - (1 / 2 : ℂ)‖ := by
      calc (1 : ℝ) ≤ |w.im| := him
        _ = |(w - (1 / 2 : ℂ)).im| := by simp
        _ ≤ ‖w - (1 / 2 : ℂ)‖ := Complex.abs_im_le_norm _
    have hw_half_ne : w ≠ (1 / 2 : ℂ) := by
      intro h; rw [h, sub_self, norm_zero] at hw_half_ge; linarith
    have hexp1 : ‖Complex.exp ((1 - 2 * w) * (x₀ : ℂ))‖ ≤ E_hi := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (((1 - 2 * w) * (x₀ : ℂ))).re = (1 - 2 * w.re) * x₀ := by simp
      rw [hre]
      calc (1 - 2 * w.re) * x₀ ≤ |(1 - 2 * w.re) * x₀| := le_abs_self _
        _ = |1 - 2 * w.re| * |x₀| := abs_mul _ _
        _ ≤ (2 * S + 2) * X := by
            refine mul_le_mul ?_ hx (abs_nonneg _) (by positivity)
            calc |1 - 2 * w.re| ≤ 1 + 2 * |w.re| := by
                  have := abs_sub (1 : ℝ) (2 * w.re)
                  rw [abs_one, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at this; exact this
              _ ≤ 2 * S + 2 := by linarith
    have hexp2 : ‖Complex.exp (2 * w * (x₀ : ℂ))‖ ≤ E_hi := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (2 * w * (x₀ : ℂ)).re = 2 * w.re * x₀ := by simp
      rw [hre]
      calc 2 * w.re * x₀ ≤ |2 * w.re * x₀| := le_abs_self _
        _ = 2 * |w.re| * |x₀| := by rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ (2 * S + 2) * X :=
            mul_le_mul (by linarith) hx (abs_nonneg _) (by positivity)
    have hnorm_w : ‖w‖ ≤ (S + 1) * |w.im| := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ S * |w.im| + |w.im| := by nlinarith
        _ = (S + 1) * |w.im| := by ring
    have hG_le : ‖G_split x₀ w‖ ≤ 2 * E_hi * (S + 2) := by
      rw [G_split_eq_div h2w_ne, norm_div]
      have hN_le : ‖N_split x₀ w‖ ≤ (2 * S + 3) * |w.im| * E_hi := by
        unfold N_split
        calc ‖w * Complex.exp ((1 - 2 * w) * (x₀ : ℂ)) +
              (w - (1 / 2 : ℂ)) * Complex.exp (2 * w * (x₀ : ℂ))‖
            ≤ ‖w‖ * ‖Complex.exp ((1 - 2 * w) * (x₀ : ℂ))‖ +
                ‖w - (1 / 2 : ℂ)‖ * ‖Complex.exp (2 * w * (x₀ : ℂ))‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
          _ ≤ ((S + 1) * |w.im|) * E_hi + (((S + 1) * |w.im| + 1)) * E_hi := by
              gcongr
              calc ‖w - (1 / 2 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
                _ ≤ (S + 1) * |w.im| + 1 := by norm_num; linarith
          _ ≤ (2 * S + 3) * |w.im| * E_hi := by nlinarith [hE_pos]
      have hden_pos : 0 < ‖2 * w - (1 / 2 : ℂ)‖ := by linarith
      rw [div_le_iff₀ hden_pos]
      calc ‖N_split x₀ w‖ ≤ (2 * S + 3) * |w.im| * E_hi := hN_le
        _ ≤ 2 * E_hi * (S + 2) * (2 * |w.im|) := by
            have : (2 * S + 3) * |w.im| ≤ (4 * S + 8) * |w.im| := by nlinarith [him, hS_pos]
            nlinarith [hE_pos]
        _ ≤ 2 * E_hi * (S + 2) * ‖2 * w - (1 / 2 : ℂ)‖ :=
            mul_le_mul_of_nonneg_left h2w_ge (by positivity)
    have hD_le : ‖D_split x₀ w‖ ≤ 2 * E_hi * (S + 2) + 1 := by
      rw [D_split_eq_div hw_half_ne, norm_div]
      calc ‖G_split x₀ w - 1‖ / ‖w - (1 / 2 : ℂ)‖
          ≤ ‖G_split x₀ w - 1‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hw_half_ge
        _ = ‖G_split x₀ w - 1‖ := div_one _
        _ ≤ ‖G_split x₀ w‖ + 1 := by simpa using norm_sub_le (G_split x₀ w) 1
        _ ≤ 2 * E_hi * (S + 2) + 1 := by linarith
    have h1_le : (1 : ℝ) ≤ 2 * E_hi * (S + 2) := by
      have : (1 : ℝ) ≤ E_hi := Real.one_le_exp (by positivity)
      nlinarith
    have hM_nonneg : 0 ≤ 2 * R * (M_circ + 2) := by dsimp [M_circ, R]; positivity
    exact ⟨by dsimp [C]; linarith, by dsimp [C]; linarith⟩
  · push Not at him
    have hw_norm : ‖w‖ ≤ S + 1 := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ S + 1 := by linarith
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
    have hG_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G_split x₀ z‖ ≤ M_circ := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have h2z_ge : (1 : ℝ) ≤ ‖2 * z - (1 / 2 : ℂ)‖ := by
        have htri := norm_sub_norm_le (2 * z) (1 / 2 : ℂ)
        rw [norm_mul, Complex.norm_ofNat, hz] at htri
        dsimp [R] at htri; norm_num at htri; linarith
      have h2z_ne : 2 * z - (1 / 2 : ℂ) ≠ 0 := by
        intro h; rw [h, norm_zero] at h2z_ge; linarith
      rw [G_split_eq_div h2z_ne, norm_div]
      calc ‖N_split x₀ z‖ / ‖2 * z - (1 / 2 : ℂ)‖
          ≤ ‖N_split x₀ z‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h2z_ge
        _ = ‖N_split x₀ z‖ := div_one _
        _ ≤ (2 * ‖z‖ + 1) * Real.exp ((2 * ‖z‖ + 1) * X) := norm_N_split_le hX hx z
        _ ≤ M_circ := by
            rw [hz]; dsimp [M_circ]
            nlinarith [Real.exp_pos ((2 * R + 1) * X)]
    have hD_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖D_split x₀ z‖ ≤ M_circ + 1 := by
      intro z hz
      have hzr : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz_half : (1 : ℝ) ≤ ‖z - (1 / 2 : ℂ)‖ := by
        have htri := norm_sub_norm_le z (1 / 2 : ℂ)
        rw [hzr] at htri; dsimp [R] at htri; norm_num at htri; linarith
      have hz_ne : z ≠ (1 / 2 : ℂ) := by
        intro h; rw [h, sub_self, norm_zero] at hz_half; linarith
      rw [D_split_eq_div hz_ne, norm_div]
      calc ‖G_split x₀ z - 1‖ / ‖z - (1 / 2 : ℂ)‖
          ≤ ‖G_split x₀ z - 1‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hz_half
        _ ≤ ‖G_split x₀ z‖ + 1 := by rw [div_one]; simpa using norm_sub_le (G_split x₀ z) 1
        _ ≤ M_circ + 1 := by linarith [hG_sphere z hz]
    have hcauchy_bnd : ∀ (F : ℂ → ℂ) (K_b : ℝ), 0 ≤ K_b → Differentiable ℂ F →
        (∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z‖ ≤ K_b) → ‖F w‖ ≤ R * K_b := by
      intro F K_b _hKb hFd hFs
      have hrepr :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (s := (∅ : Set ℂ)) Set.countable_empty hw_ball hFd.continuous.continuousOn
          (fun z _ => hFd z)
      rw [← hrepr, smul_eq_mul, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hcirc : ‖∮ z in C((0 : ℂ), R), (z - w)⁻¹ • F z‖ ≤ 2 * Real.pi * R * K_b := by
        have hR0 : 0 ≤ R := by dsimp [R]; positivity
        have hstep : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖(z - w)⁻¹ • F z‖ ≤ K_b := by
          intro z hz
          have hzr : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          have hzw_ge : (1 : ℝ) ≤ ‖z - w‖ := by
            have htri := norm_sub_norm_le z w
            rw [hzr] at htri; dsimp [R] at htri; linarith
          rw [smul_eq_mul, norm_mul, norm_inv]
          calc (‖z - w‖)⁻¹ * ‖F z‖ ≤ 1 * K_b :=
                mul_le_mul (inv_le_one_of_one_le₀ hzw_ge) (hFs z hz) (norm_nonneg _) zero_le_one
            _ = K_b := one_mul _
        simpa [mul_assoc] using circleIntegral.norm_integral_le_of_norm_le_const hR0 hstep
      calc (2 * Real.pi)⁻¹ * ‖∮ z in C((0 : ℂ), R), (z - w)⁻¹ • F z‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * K_b) :=
            mul_le_mul_of_nonneg_left hcirc (by positivity)
        _ = R * K_b := by field_simp [Real.pi_pos.ne']
    have hG_w : ‖G_split x₀ w‖ ≤ R * M_circ :=
      hcauchy_bnd _ _ (by dsimp [M_circ, R]; positivity) (differentiable_G_split x₀) hG_sphere
    have hD_w : ‖D_split x₀ w‖ ≤ R * (M_circ + 1) :=
      hcauchy_bnd _ _ (by dsimp [M_circ, R]; positivity) (differentiable_D_split x₀) hD_sphere
    have hE_nonneg : 0 ≤ 4 * E_hi * (S + 2) := by positivity
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hMc_pos : 0 < M_circ := by dsimp [M_circ, R]; positivity
    exact ⟨by dsimp [C]; nlinarith, by dsimp [C]; nlinarith⟩

/-- Pole-shifted Gamma ratio $\frac{(w + 1)(w + 2) \Gamma(w + 5/2)}{(w + 3/2) \Gamma(w + 3)}$. -/
def gammaHalfRatio (w : ℂ) : ℂ :=
  ((w + 1) * (w + 2) * Gamma (w + (5 / 2 : ℂ))) /
    ((w + (3 / 2 : ℂ)) * Gamma (w + 3))

lemma gammaHalfRatio_eq_div {w : ℂ} (hw : -1 < w.re) :
    gammaHalfRatio w = Gamma (w + (3 / 2 : ℂ)) / Gamma (w + 1) := by
  have hw32 : w + (3 / 2 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this; linarith
  have hw1 : w + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hw2 : w + 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hG52 : Gamma (w + (5 / 2 : ℂ)) = (w + (3 / 2 : ℂ)) * Gamma (w + (3 / 2 : ℂ)) := by
    rw [show w + (5 / 2 : ℂ) = (w + (3 / 2 : ℂ)) + 1 by ring]
    exact Complex.Gamma_add_one _ hw32
  have hG3 : Gamma (w + 3) = (w + 2) * ((w + 1) * Gamma (w + 1)) := by
    rw [show w + 3 = (w + 2) + 1 by ring, Complex.Gamma_add_one _ hw2,
      show w + 2 = (w + 1) + 1 by ring, Complex.Gamma_add_one _ hw1]
  have hG1_ne : Gamma (w + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  unfold gammaHalfRatio
  rw [hG52, hG3]
  have hnum_eq : (w + 1) * (w + 2) * ((w + (3 / 2 : ℂ)) * Gamma (w + (3 / 2 : ℂ))) =
      Gamma (w + (3 / 2 : ℂ)) * ((w + (3 / 2 : ℂ)) * ((w + 2) * (w + 1))) := by ring
  have hden_eq : (w + (3 / 2 : ℂ)) * ((w + 2) * ((w + 1) * Gamma (w + 1))) =
      Gamma (w + 1) * ((w + (3 / 2 : ℂ)) * ((w + 2) * (w + 1))) := by ring
  have hcommon_ne : (w + (3 / 2 : ℂ)) * ((w + 2) * (w + 1)) ≠ 0 :=
    mul_ne_zero hw32 (mul_ne_zero hw2 hw1)
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hcommon_ne]

theorem analyticOnNhd_gammaHalfRatio :
    AnalyticOnNhd ℂ gammaHalfRatio {w : ℂ | -(3 : ℝ) / 2 < w.re} := by
  intro w hw
  have hw' : -(3 : ℝ) / 2 < w.re := hw
  have hG52 : AnalyticAt ℂ (fun z : ℂ => Gamma (z + (5 / 2 : ℂ))) w := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | -(3 : ℝ) / 2 < z.re}) ?_
      ((isOpen_lt continuous_const continuous_re).mem_nhds hw')
    intro z hz
    have hnot : ∀ m : ℕ, z + (5 / 2 : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre; norm_num at hre
      have hz_re : -(3 : ℝ) / 2 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma _ hnot).comp z (by fun_prop)).differentiableWithinAt
  have hG3 : AnalyticAt ℂ (fun z : ℂ => Gamma (z + 3)) w := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | -(3 : ℝ) / 2 < z.re}) ?_
      ((isOpen_lt continuous_const continuous_re).mem_nhds hw')
    intro z hz
    have hnot : ∀ m : ℕ, z + 3 ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      have hz_re : -(3 : ℝ) / 2 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma _ hnot).comp z (by fun_prop)).differentiableWithinAt
  have hden_ne : (w + (3 / 2 : ℂ)) * Gamma (w + 3) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    intro h; have := congrArg Complex.re h; simp at this; norm_num at this; linarith
  unfold gammaHalfRatio
  exact ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => (z + 1) * (z + 2)) w).mul hG52).div
    ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => z + (3 / 2 : ℂ)) w).mul hG3) hden_ne

theorem meromorphicOn_gammaHalfRatio :
    MeromorphicOn gammaHalfRatio {w : ℂ | -2 < w.re} := by
  intro w hw
  have hw' : -2 < w.re := hw
  have hG52 : AnalyticAt ℂ (fun z : ℂ => Gamma (z + (5 / 2 : ℂ))) w := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | -2 < z.re}) ?_
      ((isOpen_lt continuous_const continuous_re).mem_nhds hw')
    intro z hz
    have hnot : ∀ m : ℕ, z + (5 / 2 : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre; norm_num at hre
      have hz_re : -2 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma _ hnot).comp z (by fun_prop)).differentiableWithinAt
  have hG3 : AnalyticAt ℂ (fun z : ℂ => Gamma (z + 3)) w := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | -2 < z.re}) ?_
      ((isOpen_lt continuous_const continuous_re).mem_nhds hw')
    intro z hz
    have hnot : ∀ m : ℕ, z + 3 ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      have hz_re : -2 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma _ hnot).comp z (by fun_prop)).differentiableWithinAt
  unfold gammaHalfRatio
  exact (((by fun_prop : AnalyticAt ℂ (fun z : ℂ => (z + 1) * (z + 2)) w).mul hG52).meromorphicAt).div
    (((by fun_prop : AnalyticAt ℂ (fun z : ℂ => z + (3 / 2 : ℂ)) w).mul hG3).meromorphicAt)

lemma exists_gammaHalfRatio_strip_bound :
    ∃ (C M : ℝ), 0 < C ∧ 0 ≤ M ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ) / 2 →
        ‖gammaHalfRatio w‖ ≤ C * ((1 + |w.im|) ^ M) := by
  obtain ⟨C, hC, hrat⟩ := gamma_ratio_vertical_strip (a := (1 / 2 : ℝ)) (b := 4)
    (by norm_num) (by norm_num)
  refine ⟨Real.exp (4 * C), 1, Real.exp_pos _, zero_le_one, ?_⟩
  intro w hw_lo hw_hi
  rw [gammaHalfRatio_eq_div (by linarith)]
  have hw_eq1 : w + (3 / 2 : ℂ) = (((w.re + 3 / 2 : ℝ)) : ℂ) + (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hw_eq2 : w + 1 = (((w.re + 1 : ℝ)) : ℂ) + (w.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hr := hrat (w.re + 1) (w.re + 3 / 2) w.im 0
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [add_zero, abs_zero] at hr
  rw [hw_eq1, hw_eq2]
  refine hr.trans ?_
  have hdiff : |(w.re + 3 / 2) - (w.re + 1)| = (1 / 2 : ℝ) := by
    rw [show (w.re + 3 / 2) - (w.re + 1) = (1 / 2 : ℝ) by ring]; norm_num
  have hdiff2 : (w.re + 3 / 2) - (w.re + 1) = (1 / 2 : ℝ) := by ring
  rw [hdiff, hdiff2]
  exact mul_le_mul
    (Real.exp_le_exp.mpr (by linarith))
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (by norm_num))
    (by positivity) (Real.exp_pos _).le

/-- Orbital-angle correction integral
$I_{\kappa, x}(w) = \int_{(-1, 1)} \theta_{\infty, \kappa}(y) (1 - y^2)^{w - 1/2} D_{x(y)}(w) \, dy$. -/
def I_angle (κ : ℕ) (x : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ y in Set.Ioo (-1 : ℝ) 1,
    thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) * D_split (x y) w

/-- General orbital-angle-dependent pre-Poisson theta-split Mellin–Barnes kernel
$E_{\kappa, x}(w) = E_\kappa(w) + U(w) \sqrt{\pi} \, \mathrm{gammaHalfRatio}(w) \, I_{\kappa, x}(w)$. -/
def E_angle (κ : ℕ) (x : ℝ → ℝ) (w : ℂ) : ℂ :=
  E_unit κ w + U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w

@[simp] lemma I_angle_zero_right (κ : ℕ) (x : ℝ → ℝ) : I_angle κ x 0 = 0 := by
  unfold I_angle; simp

@[simp] lemma E_angle_zero_right {κ : ℕ} (hκ : 2 ≤ κ) (x : ℝ → ℝ) :
    E_angle κ x 0 = ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹ := by
  simp [E_angle, E_unit_zero hκ]

lemma norm_thetaArch_le (κ : ℕ) (y : ℝ) :
    ‖thetaArch κ y‖ ≤ (Real.pi)⁻¹ := by
  unfold thetaArch
  split_ifs with hy
  · have h1y : 0 ≤ 1 - y ^ 2 := by
      have : y ^ 2 < 1 := by simpa [sq_lt_one_iff_abs_lt_one] using hy
      linarith
    have hunit1 : ‖(y : ℂ) + I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      have hns : Complex.normSq ((y : ℂ) + I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) = 1 := by
        simp [Complex.normSq_apply, Real.mul_self_sqrt h1y]; ring
      rw [hns, Real.sqrt_one]
    have hunit2 : ‖(y : ℂ) - I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      have hns : Complex.normSq ((y : ℂ) - I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) = 1 := by
        simp [Complex.normSq_apply, Real.mul_self_sqrt h1y]; ring
      rw [hns, Real.sqrt_one]
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hdiff :
        ‖((y : ℂ) + I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1) -
          ((y : ℂ) - I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow, hunit1, hunit2]; norm_num
    calc (1 / (2 * Real.pi)) *
          ‖((y : ℂ) + I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1) -
            ((y : ℂ) - I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)‖
        ≤ (1 / (2 * Real.pi)) * 2 := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
  · rw [norm_zero]; exact inv_nonneg.mpr Real.pi_pos.le

lemma I_angle_eq_Icc_of_support (κ : ℕ) {x : ℝ → ℝ} {c : ℝ}
    (_hc0 : 0 < c) (hc1 : c < 1) (hsupp : ∀ y : ℝ, c ≤ |y| → x y = 0) (w : ℂ) :
    I_angle κ x w =
      ∫ y in Set.Icc (-c) c,
        thetaArch κ y *
          Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)) *
          D_split (x y) w := by
  have hsub : Set.Icc (-c) c ⊆ Set.Ioo (-1 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  unfold I_angle
  rw [← MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall (fun y => ?_))
  by_cases hy : y ∈ Set.Icc (-c) c
  · have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1 := hsub hy
    rw [Set.indicator_of_mem hy_oo, Set.indicator_of_mem hy]
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy_oo.1, hy_oo.2]
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr h1y_pos.ne'),
      ← Complex.ofReal_log h1y_pos.le, mul_comm (w - (1 / 2 : ℂ))]
  · rw [Set.indicator_of_notMem hy]
    by_cases hy_oo : y ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hy_oo]
      have hcy : c ≤ |y| := by
        rw [Set.mem_Icc, not_and_or] at hy
        rcases hy with h1 | h2
        · exact (by linarith : c < -y).le.trans (neg_le_abs y)
        · exact (by linarith : c < y).le.trans (le_abs_self y)
      rw [hsupp y hcy, D_split_zero_left, mul_zero]
    · rw [Set.indicator_of_notMem hy_oo]

theorem differentiable_I_angle (κ : ℕ) {x : ℝ → ℝ} (hx : IsAdmissibleAngleSplit x) :
    Differentiable ℂ (I_angle κ x) := by
  rcases hx with ⟨hx_smooth, _, c, hc0, hc1, hsupp⟩
  have hx_cont : Continuous x := hx_smooth.continuous
  obtain ⟨y_max, _, hy_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -c ≤ c))
      hx_cont.continuousOn.norm
  let X : ℝ := |x y_max| + 1
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hx_le : ∀ y ∈ Set.Icc (-c) c, |x y| ≤ X := by
    intro y hy
    have h1 : ‖x y‖ ≤ ‖x y_max‖ := hy_max hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    dsimp [X]; linarith
  have hD_cont_y : ∀ w : ℂ, ContinuousOn (fun y : ℝ => D_split (x y) w) (Set.Icc (-c) c) := by
    intro w
    let R : ℝ := ‖w‖ + 4
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
    have hrepr : ∀ y : ℝ,
        D_split (x y) w =
          (2 * (Real.pi : ℂ) * I)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap (0 : ℂ) R) θ *
                ((circleMap (0 : ℂ) R θ - w)⁻¹ *
                  (((N_split (x y) (circleMap (0 : ℂ) R θ) /
                      (2 * circleMap (0 : ℂ) R θ - (1 / 2 : ℂ))) - 1) /
                    (circleMap (0 : ℂ) R θ - (1 / 2 : ℂ)))) := by
      intro y
      have hcauchy :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (s := (∅ : Set ℂ)) Set.countable_empty hw_ball
          (differentiable_D_split (x y)).continuous.continuousOn
          (fun z _ => differentiable_D_split (x y) z)
      rw [← hcauchy, smul_eq_mul]
      congr 1
      unfold circleIntegral
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hnorm_cm : ‖circleMap (0 : ℂ) R θ‖ = R := by simp [circleMap, abs_of_pos hR_pos]
      have h2z_ne : 2 * circleMap (0 : ℂ) R θ - (1 / 2 : ℂ) ≠ 0 := by
        intro h
        have htri := norm_sub_norm_le (2 * circleMap (0 : ℂ) R θ) (1 / 2 : ℂ)
        rw [h, norm_zero, norm_mul, Complex.norm_ofNat, hnorm_cm] at htri
        dsimp [R] at htri; norm_num at htri; linarith [norm_nonneg w]
      have hz_ne : circleMap (0 : ℂ) R θ ≠ (1 / 2 : ℂ) := by
        intro h
        have := congrArg norm h
        rw [hnorm_cm] at this; dsimp [R] at this; norm_num at this; linarith [norm_nonneg w]
      simp only [smul_eq_mul]
      rw [D_split_eq_div hz_ne, G_split_eq_div h2z_ne]
    have hcont_int : Continuous
        (fun y : ℝ =>
          (2 * (Real.pi : ℂ) * I)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap (0 : ℂ) R) θ *
                ((circleMap (0 : ℂ) R θ - w)⁻¹ *
                  (((N_split (x y) (circleMap (0 : ℂ) R θ) /
                      (2 * circleMap (0 : ℂ) R θ - (1 / 2 : ℂ))) - 1) /
                    (circleMap (0 : ℂ) R θ - (1 / 2 : ℂ))))) := by
      refine continuous_const.mul ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
      have hcm : Continuous (fun p : ℝ × ℝ => circleMap (0 : ℂ) R p.2) :=
        (continuous_circleMap 0 R).comp continuous_snd
      have hdcm : Continuous (fun p : ℝ × ℝ => deriv (circleMap (0 : ℂ) R) p.2) := by
        have hderiv_eq : deriv (circleMap (0 : ℂ) R) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact (hasDerivAt_circleMap 0 R θ).deriv
        rw [hderiv_eq]; exact hcm.mul continuous_const
      have hN_cont : Continuous (fun p : ℝ × ℝ => N_split (x p.1) (circleMap (0 : ℂ) R p.2)) := by
        unfold N_split
        have hx1 : Continuous (fun p : ℝ × ℝ => ((x p.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (hx_cont.comp continuous_fst)
        exact (hcm.mul (Complex.continuous_exp.comp (((continuous_const.sub
            (continuous_const.mul hcm)).mul hx1)))).add
          ((hcm.sub continuous_const).mul (Complex.continuous_exp.comp
            ((continuous_const.mul hcm).mul hx1)))
      have hne1 : ∀ p : ℝ × ℝ, circleMap (0 : ℂ) R p.2 - w ≠ 0 := by
        intro p h
        have h1 : circleMap (0 : ℂ) R p.2 = w := sub_eq_zero.mp h
        have h2 := congrArg norm h1
        simp [circleMap, abs_of_pos hR_pos] at h2
        dsimp [R] at h2; linarith
      have hne2 : ∀ p : ℝ × ℝ, 2 * circleMap (0 : ℂ) R p.2 - (1 / 2 : ℂ) ≠ 0 := by
        intro p h
        have htri := norm_sub_norm_le (2 * circleMap (0 : ℂ) R p.2) (1 / 2 : ℂ)
        rw [h, norm_zero, norm_mul, Complex.norm_ofNat] at htri
        simp [circleMap, abs_of_pos hR_pos] at htri
        dsimp [R] at htri; norm_num at htri; linarith [norm_nonneg w]
      have hne3 : ∀ p : ℝ × ℝ, circleMap (0 : ℂ) R p.2 - (1 / 2 : ℂ) ≠ 0 := by
        intro p h
        have h1 : circleMap (0 : ℂ) R p.2 = (1 / 2 : ℂ) := sub_eq_zero.mp h
        have h2 := congrArg norm h1
        simp [circleMap, abs_of_pos hR_pos] at h2
        dsimp [R] at h2; norm_num at h2; linarith [norm_nonneg w]
      exact hdcm.mul (((hcm.sub continuous_const).inv₀ hne1).mul
        ((((hN_cont.div (continuous_const.mul hcm |>.sub continuous_const) hne2).sub
          continuous_const).div (hcm.sub continuous_const) hne3)))
    exact (hcont_int.congr (fun y => (hrepr y).symm)).continuousOn
  have hEq : I_angle κ x = fun w =>
      ∫ y in Set.Icc (-c) c,
        thetaArch κ y *
          Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)) *
          D_split (x y) w :=
    funext (I_angle_eq_Icc_of_support κ hc0 hc1 hsupp)
  rw [hEq]
  intro w₀
  let μ : Measure ℝ := volume.restrict (Set.Icc (-c) c)
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℂ → ℝ → ℂ := fun w y =>
    thetaArch κ y *
      Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)) *
      D_split (x y) w
  let F' : ℂ → ℝ → ℂ := fun w y =>
    thetaArch κ y *
      ((((Real.log (1 - y ^ 2) : ℝ) : ℂ) *
          Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))) *
        D_split (x y) w +
      Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)) *
        deriv (D_split (x y)) w)
  obtain ⟨C_D, _hCD_pos, hD_strip⟩ :=
    exists_G_D_split_strip_bound (w₀.re - 3) (w₀.re + 3) X hX_pos.le
  have hderiv_D_le : ∀ y ∈ Set.Icc (-c) c, ∀ w ∈ Metric.ball w₀ 1,
      ‖D_split (x y) w‖ ≤ C_D ∧ ‖deriv (D_split (x y)) w‖ ≤ C_D := by
    intro y hy w hw
    have hw_dist : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_re_b := (Complex.abs_re_le_norm (w - w₀)).trans hw_dist.le
    simp only [sub_re] at hw_re_b; rw [abs_le] at hw_re_b
    refine ⟨(hD_strip (x y) w (hx_le y hy) (by linarith) (by linarith)).2, ?_⟩
    have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (differentiable_D_split (x y)).diffContOnCl (C := C_D) (fun z hz => by
        have hzw : ‖z - w‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hzw₀ : ‖z - w₀‖ ≤ 2 := by
          calc ‖z - w₀‖ = ‖(z - w) + (w - w₀)‖ := by ring_nf
            _ ≤ ‖z - w‖ + ‖w - w₀‖ := norm_add_le _ _
            _ ≤ 2 := by linarith
        have hz_re := (Complex.abs_re_le_norm (z - w₀)).trans hzw₀
        simp only [sub_re] at hz_re; rw [abs_le] at hz_re
        exact (hD_strip (x y) z (hx_le y hy) (by linarith) (by linarith)).2)
    simpa using hcau
  have htheta_cont : ContinuousOn (thetaArch κ) (Set.Icc (-c) c) := by
    let θ_raw : ℝ → ℂ := fun y =>
      (I / (2 * (Real.pi : ℂ))) *
        ((((y : ℂ) + I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)) -
          (((y : ℂ) - I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)))
    have hraw_cont : Continuous θ_raw := by
      dsimp [θ_raw]
      have hsq : Continuous (fun y : ℝ => ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))
      exact continuous_const.mul
        (((Complex.continuous_ofReal.add (continuous_const.mul hsq)).pow _).sub
          ((Complex.continuous_ofReal.sub (continuous_const.mul hsq)).pow _))
    have hEqOn : EqOn (thetaArch κ) θ_raw (Set.Icc (-c) c) := by
      intro y hy
      have habs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simp [thetaArch, θ_raw, habs]
    exact hraw_cont.continuousOn.congr hEqOn
  have hF_cont : ∀ w : ℂ, ContinuousOn (F w) (Set.Icc (-c) c) := by
    intro w
    have hexp_c : ContinuousOn
        (fun y : ℝ => Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)))
        (Set.Icc (-c) c) := by
      refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log (by fun_prop) (fun y hy => ?_))
      have : y ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hc0]; exact abs_le.mpr hy)
      nlinarith
    exact (htheta_cont.mul hexp_c).mul (hD_cont_y w)
  have hderiv_D_cont : ContinuousOn (fun y : ℝ => deriv (D_split (x y)) w₀) (Set.Icc (-c) c) := by
    let R : ℝ := ‖w₀‖ + 4
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hw_not_sphere : w₀ ∉ Metric.sphere (0 : ℂ) |R| := by
      rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hR_pos]; dsimp [R]; linarith
    have hrepr : ∀ y : ℝ,
        deriv (D_split (x y)) w₀ =
          (2 * (Real.pi : ℂ) * I)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap (0 : ℂ) R) θ *
                (((circleMap (0 : ℂ) R θ - w₀) ^ (-2 : ℤ)) *
                  (((N_split (x y) (circleMap (0 : ℂ) R θ) /
                      (2 * circleMap (0 : ℂ) R θ - (1 / 2 : ℂ))) - 1) /
                    (circleMap (0 : ℂ) R θ - (1 / 2 : ℂ)))) := by
      intro y
      have hci : CircleIntegrable (D_split (x y)) 0 R := by
        unfold CircleIntegrable
        exact (((differentiable_D_split (x y)).continuous.comp (continuous_circleMap 0 R)).intervalIntegrable
          0 (2 * Real.pi))
      have hd_circ := (hasDerivAt_circleIntegral_sub_inv_smul hci hw_not_sphere).const_smul
        ((2 * (Real.pi : ℂ) * I)⁻¹)
      have hev_eq : (fun w : ℂ => (2 * (Real.pi : ℂ) * I)⁻¹ •
          ∮ z in C((0 : ℂ), R), (z - w)⁻¹ • D_split (x y) z) =ᶠ[𝓝 w₀] D_split (x y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show w₀ ∈ Metric.ball (0 : ℂ) R by
            rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith)] with w hw
        exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          Set.countable_empty hw (differentiable_D_split (x y)).continuous.continuousOn
          (fun z _ => differentiable_D_split (x y) z)
      have hderiv_eq := (hd_circ.congr_of_eventuallyEq hev_eq.symm).deriv
      rw [hderiv_eq, smul_eq_mul]
      congr 1
      unfold circleIntegral
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hnorm_cm : ‖circleMap (0 : ℂ) R θ‖ = R := by simp [circleMap, abs_of_pos hR_pos]
      have h2z_ne : 2 * circleMap (0 : ℂ) R θ - (1 / 2 : ℂ) ≠ 0 := by
        intro h
        have htri := norm_sub_norm_le (2 * circleMap (0 : ℂ) R θ) (1 / 2 : ℂ)
        rw [h, norm_zero, norm_mul, Complex.norm_ofNat, hnorm_cm] at htri
        dsimp [R] at htri; norm_num at htri; linarith [norm_nonneg w₀]
      have hz_ne : circleMap (0 : ℂ) R θ ≠ (1 / 2 : ℂ) := by
        intro h
        have := congrArg norm h
        rw [hnorm_cm] at this; dsimp [R] at this; norm_num at this; linarith [norm_nonneg w₀]
      simp only [smul_eq_mul]
      rw [D_split_eq_div hz_ne, G_split_eq_div h2z_ne]
    have hcont_int : Continuous
        (fun y : ℝ =>
          (2 * (Real.pi : ℂ) * I)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap (0 : ℂ) R) θ *
                (((circleMap (0 : ℂ) R θ - w₀) ^ (-2 : ℤ)) *
                  (((N_split (x y) (circleMap (0 : ℂ) R θ) /
                      (2 * circleMap (0 : ℂ) R θ - (1 / 2 : ℂ))) - 1) /
                    (circleMap (0 : ℂ) R θ - (1 / 2 : ℂ))))) := by
      refine continuous_const.mul ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
      have hcm : Continuous (fun p : ℝ × ℝ => circleMap (0 : ℂ) R p.2) :=
        (continuous_circleMap 0 R).comp continuous_snd
      have hdcm : Continuous (fun p : ℝ × ℝ => deriv (circleMap (0 : ℂ) R) p.2) := by
        have hderiv_eq : deriv (circleMap (0 : ℂ) R) = fun θ => circleMap 0 R θ * I := by
          funext θ; exact (hasDerivAt_circleMap 0 R θ).deriv
        rw [hderiv_eq]; exact hcm.mul continuous_const
      have hN_cont : Continuous (fun p : ℝ × ℝ => N_split (x p.1) (circleMap (0 : ℂ) R p.2)) := by
        unfold N_split
        have hx1 : Continuous (fun p : ℝ × ℝ => ((x p.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (hx_cont.comp continuous_fst)
        exact (hcm.mul (Complex.continuous_exp.comp (((continuous_const.sub
            (continuous_const.mul hcm)).mul hx1)))).add
          ((hcm.sub continuous_const).mul (Complex.continuous_exp.comp
            ((continuous_const.mul hcm).mul hx1)))
      have hne1 : ∀ p : ℝ × ℝ, circleMap (0 : ℂ) R p.2 - w₀ ≠ 0 := by
        intro p h
        have h1 : circleMap (0 : ℂ) R p.2 = w₀ := sub_eq_zero.mp h
        have h2 := congrArg norm h1
        simp [circleMap, abs_of_pos hR_pos] at h2
        dsimp [R] at h2; linarith
      have hne2 : ∀ p : ℝ × ℝ, 2 * circleMap (0 : ℂ) R p.2 - (1 / 2 : ℂ) ≠ 0 := by
        intro p h
        have htri := norm_sub_norm_le (2 * circleMap (0 : ℂ) R p.2) (1 / 2 : ℂ)
        rw [h, norm_zero, norm_mul, Complex.norm_ofNat] at htri
        simp [circleMap, abs_of_pos hR_pos] at htri
        dsimp [R] at htri; norm_num at htri; linarith [norm_nonneg w₀]
      have hne3 : ∀ p : ℝ × ℝ, circleMap (0 : ℂ) R p.2 - (1 / 2 : ℂ) ≠ 0 := by
        intro p h
        have h1 : circleMap (0 : ℂ) R p.2 = (1 / 2 : ℂ) := sub_eq_zero.mp h
        have h2 := congrArg norm h1
        simp [circleMap, abs_of_pos hR_pos] at h2
        dsimp [R] at h2; norm_num at h2; linarith [norm_nonneg w₀]
      have hzpow : Continuous (fun p : ℝ × ℝ => (circleMap (0 : ℂ) R p.2 - w₀) ^ (-2 : ℤ)) := by
        have hsq : Continuous (fun p : ℝ × ℝ => ((circleMap (0 : ℂ) R p.2 - w₀) ^ 2)⁻¹) :=
          ((hcm.sub continuous_const).pow 2).inv₀ (fun p => pow_ne_zero 2 (hne1 p))
        exact hsq.congr (fun p => by simp [zpow_neg])
      exact hdcm.mul (hzpow.mul
        ((((hN_cont.div (continuous_const.mul hcm |>.sub continuous_const) hne2).sub
          continuous_const).div (hcm.sub continuous_const) hne3)))
    exact (hcont_int.congr (fun y => (hrepr y).symm)).continuousOn
  have hF'_cont : ContinuousOn (F' w₀) (Set.Icc (-c) c) := by
    have hlog_c : ContinuousOn (fun y : ℝ => ((Real.log (1 - y ^ 2) : ℝ) : ℂ)) (Set.Icc (-c) c) := by
      refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log (by fun_prop) (fun y hy => ?_))
      have : y ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hc0]; exact abs_le.mpr hy)
      nlinarith
    have hexp_c : ContinuousOn
        (fun y : ℝ => Complex.exp ((w₀ - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)))
        (Set.Icc (-c) c) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog_c)
    exact htheta_cont.mul (((hlog_c.mul hexp_c).mul (hD_cont_y w₀)).add (hexp_c.mul hderiv_D_cont))
  let L_max : ℝ := |Real.log (1 - c ^ 2)| + 1
  let Bnd_val : ℝ := (Real.pi)⁻¹ * (L_max + 1) * Real.exp ((|w₀.re| + 3) * L_max) * C_D
  have h_diff_pt : ∀ᵐ y ∂μ, ∀ w ∈ Metric.ball w₀ 1, HasDerivAt (fun z => F z y) (F' w y) w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y _ w _
    dsimp [F, F']
    have h1 : HasDerivAt
        (fun z : ℂ => Complex.exp ((z - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)))
        (((Real.log (1 - y ^ 2) : ℝ) : ℂ) *
          Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))) w := by
      have hlin : HasDerivAt
          (fun z : ℂ => (z - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))
          ((Real.log (1 - y ^ 2) : ℝ) : ℂ) w := by
        simpa using ((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).mul_const
          ((Real.log (1 - y ^ 2) : ℝ) : ℂ)
      have hexp := (Complex.hasDerivAt_exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))).comp w hlin
      exact hexp.congr_deriv (mul_comm _ _)
    have h2 : HasDerivAt (D_split (x y)) (deriv (D_split (x y)) w) w :=
      (differentiable_D_split (x y) w).hasDerivAt
    simpa [mul_assoc] using (h1.mul h2).const_mul (thetaArch κ y)
  have h_bound_pt : ∀ᵐ y ∂μ, ∀ w ∈ Metric.ball w₀ 1, ‖F' w y‖ ≤ Bnd_val := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy w hw
    have hy_sq : y ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hc0]; exact abs_le.mpr hy)
    have h1c_pos : 0 < 1 - c ^ 2 := by nlinarith
    have h1y_ge : 1 - c ^ 2 ≤ 1 - y ^ 2 := by linarith
    have h1y_le1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    have hlog_nonpos : Real.log (1 - y ^ 2) ≤ 0 :=
      Real.log_nonpos (by linarith) h1y_le1
    have hlog_ge : Real.log (1 - c ^ 2) ≤ Real.log (1 - y ^ 2) :=
      Real.log_le_log h1c_pos h1y_ge
    have hlog_abs : |Real.log (1 - y ^ 2)| ≤ L_max := by
      have : |Real.log (1 - y ^ 2)| ≤ |Real.log (1 - c ^ 2)| := by
        rw [abs_of_nonpos hlog_nonpos, abs_of_nonpos (Real.log_nonpos h1c_pos.le (by nlinarith))]
        linarith
      dsimp [L_max]; linarith
    have hw_re_abs : |w.re - 1 / 2| ≤ |w₀.re| + 3 := by
      have hdist : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre := (Complex.abs_re_le_norm (w - w₀)).trans hdist.le
      simp only [sub_re] at hre
      have : |w.re| ≤ |w₀.re| + 1 := by
        calc |w.re| = |(w.re - w₀.re) + w₀.re| := by ring_nf
          _ ≤ |w.re - w₀.re| + |w₀.re| := abs_add_le _ _
          _ ≤ 1 + |w₀.re| := by linarith
          _ = |w₀.re| + 1 := by ring
      calc |w.re - 1 / 2| ≤ |w.re| + |(1 / 2 : ℝ)| := abs_sub _ _
        _ ≤ (|w₀.re| + 1) + 1 / 2 := by norm_num; linarith
        _ ≤ |w₀.re| + 3 := by linarith
    have hexp_le :
        ‖Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))‖ ≤
          Real.exp ((|w₀.re| + 3) * L_max) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))).re =
          (w.re - 1 / 2) * Real.log (1 - y ^ 2) := by simp
      rw [hre]
      calc (w.re - 1 / 2) * Real.log (1 - y ^ 2)
          ≤ |(w.re - 1 / 2) * Real.log (1 - y ^ 2)| := le_abs_self _
        _ = |w.re - 1 / 2| * |Real.log (1 - y ^ 2)| := abs_mul _ _
        _ ≤ (|w₀.re| + 3) * L_max :=
            mul_le_mul hw_re_abs hlog_abs (abs_nonneg _) (by positivity)
    obtain ⟨hD1, hD2⟩ := hderiv_D_le y hy w hw
    dsimp [F', Bnd_val]
    rw [norm_mul]
    calc ‖thetaArch κ y‖ *
          ‖(((Real.log (1 - y ^ 2) : ℝ) : ℂ) *
              Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))) *
            D_split (x y) w +
            Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)) *
              deriv (D_split (x y)) w‖
        ≤ (Real.pi)⁻¹ *
            (L_max * Real.exp ((|w₀.re| + 3) * L_max) * C_D +
              Real.exp ((|w₀.re| + 3) * L_max) * C_D) := by
          refine mul_le_mul (norm_thetaArch_le κ y) ?_ (norm_nonneg _) (by positivity)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (mul_le_mul hlog_abs hexp_le (norm_nonneg _) (by dsimp [L_max]; positivity))
              hD1 (norm_nonneg _) (by dsimp [L_max]; positivity)
          · rw [norm_mul]
            exact mul_le_mul hexp_le hD2 (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.pi)⁻¹ * (L_max + 1) * Real.exp ((|w₀.re| + 3) * L_max) * C_D := by ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall (fun w =>
      (hF_cont w).integrableOn_compact isCompact_Icc |>.aestronglyMeasurable))
    ((hF_cont w₀).integrableOn_compact isCompact_Icc)
    ((hF'_cont).integrableOn_compact isCompact_Icc).aestronglyMeasurable
    h_bound_pt
    (integrable_const Bnd_val)
    h_diff_pt
  exact hmain.2.differentiableAt

theorem analyticOnNhd_E_angle {κ : ℕ} (hκ : 2 ≤ κ) {x : ℝ → ℝ}
    (hx : IsAdmissibleAngleSplit x) :
    AnalyticOnNhd ℂ (E_angle κ x) mellinZeroFreeOpen := by
  intro w hw
  unfold E_angle
  refine (analyticOnNhd_E_unit hκ w hw).add ?_
  refine (((analyticOnNhd_U_mellin w hw).mul analyticAt_const).mul
    (analyticOnNhd_gammaHalfRatio w hw.1)).mul
    ((differentiable_I_angle κ hx).analyticAt w)

theorem meromorphicOn_E_angle (κ : ℕ) {x : ℝ → ℝ} (hx : IsAdmissibleAngleSplit x) :
    MeromorphicOn (E_angle κ x) {w : ℂ | -2 < w.re} := by
  intro w hw
  unfold E_angle
  refine (meromorphicOn_E_unit κ _ w hw).add ?_
  refine (((meromorphicOn_U_mellin _ w hw).mul analyticAt_const.meromorphicAt).mul
    (meromorphicOn_gammaHalfRatio w hw)).mul
    (((differentiable_I_angle κ hx).analyticAt w).meromorphicAt)

/-- Uniform exponential vertical decay on `-1 / 8 ≤ Re(w) ≤ 5 / 2` for constant-split kernels. -/
theorem exists_E_const_vertical_exp_decay {κ : ℕ} (hκ : 2 ≤ κ) (x₀ : ℝ) :
    ∃ (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ) / 2 →
        ‖E_unit κ w * G_split x₀ w‖ ≤
          C * ((1 + |w.im|) ^ B) * Real.exp (-(Real.pi / 2) * |w.im|) := by
  obtain ⟨C_U, B_U, hCU_pos, hBU_nonneg, hU⟩ := exists_U_mellin_vertical_exp_decay
  obtain ⟨C_G, hCG_pos, hG⟩ :=
    exists_G_D_split_strip_bound (-(1 : ℝ) / 8) ((5 : ℝ) / 2) (|x₀|) (abs_nonneg x₀)
  refine ⟨C_U * C_G * ((3 : ℝ) ^ κ), B_U, by positivity, hBU_nonneg, ?_⟩
  intro w hw_lo hw_hi
  have hκ_real : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hden_ge1 : (1 : ℝ) ≤ ‖((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ := by
    calc (1 : ℝ) ≤ ((κ : ℝ) - 1 / 2) + w.re := by linarith
      _ ≤ |(((κ : ℝ) - (1 / 2 : ℝ)) + w.re)| := le_abs_self _
      _ = |(((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)).re| := by simp
      _ ≤ ‖((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ := Complex.abs_re_le_norm _
  have hprod_le :
      ‖∏ m ∈ Finset.Ico 2 κ,
        (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
          ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w))‖ ≤ (3 : ℝ) ^ κ := by
    have hnorm_prod : ∀ S : Finset ℕ,
        ‖∏ m ∈ S, (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
          ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w))‖ =
        ∏ m ∈ S, ‖((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
          ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.prod_cons, Finset.prod_cons, norm_mul, ih]
    rw [hnorm_prod]
    calc ∏ m ∈ Finset.Ico 2 κ,
          ‖((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
            ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖
        ≤ ∏ _m ∈ Finset.Ico 2 κ, (3 : ℝ) := by
          gcongr with m hm
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
          rw [norm_div]
          have hpos : 0 < ‖((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ := by
            have h1 : (1 : ℝ) ≤ ((m : ℝ) - 1 / 2) + w.re := by linarith
            have h2 : (((m : ℝ) - 1 / 2) + w.re) ≤
                ‖((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ := by
              calc ((m : ℝ) - 1 / 2) + w.re
                  = ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w).re := by simp
                _ ≤ ‖((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ := Complex.re_le_norm _
            linarith
          rw [div_le_iff₀ hpos]
          have hsq :
              ‖((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w)‖ ^ 2 ≤
                (3 : ℝ) ^ 2 * ‖((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, sub_re, add_re, ofReal_re, sub_im, add_im,
              ofReal_im, zero_sub, zero_add]
            have hlo : (1 : ℝ) ≤ (m : ℝ) - 1 / 2 + w.re := by linarith
            have hhi : |(m : ℝ) - 1 / 2 - w.re| ≤ 3 * ((m : ℝ) - 1 / 2 + w.re) := by
              rw [abs_le]; constructor <;> linarith
            have hsq_re : ((m : ℝ) - 1 / 2 - w.re) ^ 2 ≤ 9 * ((m : ℝ) - 1 / 2 + w.re) ^ 2 := by
              have hhi' : |(m : ℝ) - 1 / 2 - w.re| ≤ |3 * ((m : ℝ) - 1 / 2 + w.re)| :=
                hhi.trans (le_abs_self _)
              have hsq0 := sq_le_sq.mpr hhi'
              linarith
            nlinarith [sq_nonneg w.im]
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hrt
      _ = (3 : ℝ) ^ (Finset.Ico 2 κ).card := Finset.prod_const _
      _ ≤ (3 : ℝ) ^ κ := by
          rw [Nat.card_Ico]
          exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le κ 2)
  rw [norm_mul]
  unfold E_unit
  rw [norm_mul, norm_div]
  have hdiv_U :
      ‖U_mellin w‖ / ‖((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ ≤ ‖U_mellin w‖ := by
    calc ‖U_mellin w‖ / ‖((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖
        ≤ ‖U_mellin w‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
      _ = ‖U_mellin w‖ := div_one _
  calc (‖U_mellin w‖ / ‖((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)‖ *
          ‖∏ m ∈ Finset.Ico 2 κ,
            (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
              ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w))‖) * ‖G_split x₀ w‖
      ≤ (‖U_mellin w‖ * ((3 : ℝ) ^ κ)) * C_G :=
        mul_le_mul (mul_le_mul hdiv_U hprod_le (norm_nonneg _) (norm_nonneg _))
          (hG x₀ w (le_refl _) (by linarith) hw_hi).1 (norm_nonneg _) (by positivity)
    _ ≤ ((C_U * ((1 + |w.im|) ^ B_U) * Real.exp (-(Real.pi / 2) * |w.im|)) * ((3 : ℝ) ^ κ)) * C_G :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hU w hw_lo hw_hi) (by positivity)) hCG_pos.le
    _ = (C_U * C_G * ((3 : ℝ) ^ κ)) * ((1 + |w.im|) ^ B_U) *
          Real.exp (-(Real.pi / 2) * |w.im|) := by ring

/-- Uniform exponential vertical decay on `-1 / 8 ≤ Re(w) ≤ 5 / 2` for admissible angle-split kernels. -/
theorem exists_E_angle_vertical_exp_decay {κ : ℕ} (hκ : 2 ≤ κ) {x : ℝ → ℝ}
    (hx : IsAdmissibleAngleSplit x) :
    ∃ (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ) / 2 →
        ‖E_angle κ x w‖ ≤
          C * ((1 + |w.im|) ^ B) * Real.exp (-(Real.pi / 2) * |w.im|) := by
  obtain ⟨C₀, B₀, hC₀_pos, hB₀_nonneg, hE₀⟩ := exists_E_const_vertical_exp_decay hκ 0
  obtain ⟨C_U, B_U, hCU_pos, hBU_nonneg, hU⟩ := exists_U_mellin_vertical_exp_decay
  obtain ⟨C_G, M_G, hCG_pos, hMG_nonneg, hG_rat⟩ := exists_gammaHalfRatio_strip_bound
  rcases hx with ⟨hx_smooth, _, c, hc0, hc1, hsupp⟩
  obtain ⟨y_max, _, hy_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -c ≤ c))
      hx_smooth.continuous.continuousOn.norm
  let X : ℝ := |x y_max| + 1
  obtain ⟨C_D, hCD_pos, hD_strip⟩ :=
    exists_G_D_split_strip_bound (-(1 : ℝ) / 8) ((5 : ℝ) / 2) X (by dsimp [X]; positivity)
  let I_max : ℝ := (2 * c) * (Real.pi)⁻¹ * ((1 - c ^ 2) ^ (-(1 : ℝ))) * C_D + 1
  have hI_max_pos : 0 < I_max := by
    have : 0 < 1 - c ^ 2 := by nlinarith
    dsimp [I_max]; positivity
  let C_tot : ℝ := C₀ + C_U * Real.sqrt Real.pi * C_G * I_max
  let B_tot : ℝ := max B₀ (B_U + M_G)
  refine ⟨C_tot, B_tot, by dsimp [C_tot]; positivity,
    le_trans hB₀_nonneg (le_max_left _ _), ?_⟩
  intro w hw_lo hw_hi
  have h1y : (1 : ℝ) ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
  have hI_le : ‖I_angle κ x w‖ ≤ I_max := by
    rw [I_angle_eq_Icc_of_support κ hc0 hc1 hsupp w]
    have hpt : ∀ y ∈ Set.Icc (-c) c,
        ‖thetaArch κ y *
          Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ)) *
          D_split (x y) w‖ ≤
          (Real.pi)⁻¹ * ((1 - c ^ 2) ^ (-(1 : ℝ))) * C_D := by
      intro y hy
      have hy_sq : y ^ 2 ≤ c ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hc0]; exact abs_le.mpr hy)
      have h1c_pos : 0 < 1 - c ^ 2 := by nlinarith
      have h1y_ge : 1 - c ^ 2 ≤ 1 - y ^ 2 := by linarith
      have h1y_le1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      have hexp_le :
          ‖Complex.exp ((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))‖ ≤
            (1 - c ^ 2) ^ (-(1 : ℝ)) := by
        rw [Complex.norm_exp]
        have hre : (((w - (1 / 2 : ℂ)) * ((Real.log (1 - y ^ 2) : ℝ) : ℂ))).re =
            (w.re - 1 / 2) * Real.log (1 - y ^ 2) := by simp
        rw [hre, mul_comm, ← Real.rpow_def_of_pos (lt_of_lt_of_le h1c_pos h1y_ge)]
        have h1 : (1 - y ^ 2) ^ (w.re - 1 / 2) ≤ (1 - y ^ 2) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le h1c_pos h1y_ge) h1y_le1 (by linarith)
        exact h1.trans (Real.rpow_le_rpow_of_nonpos h1c_pos h1y_ge (by norm_num))
      have hx_y : |x y| ≤ X := by
        have h1 : ‖x y‖ ≤ ‖x y_max‖ := hy_max hy
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
        dsimp [X]; linarith
      rw [norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul (norm_thetaArch_le κ y) hexp_le (norm_nonneg _) (by positivity))
        (hD_strip (x y) w hx_y (by linarith) hw_hi).2 (norm_nonneg _) (by positivity)
    have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (s := Set.Icc (-c) c) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpt
    have hvol : volume.real (Set.Icc (-c) c) = 2 * c := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ c - (-c))]
      ring
    rw [hvol] at hint_le
    have hrew_int : (Real.pi)⁻¹ * ((1 - c ^ 2) ^ (-(1 : ℝ))) * C_D * (2 * c) =
        (2 * c) * (Real.pi)⁻¹ * ((1 - c ^ 2) ^ (-(1 : ℝ))) * C_D := by ring
    rw [hrew_int] at hint_le
    dsimp [I_max]; linarith
  unfold E_angle
  refine (norm_add_le _ _).trans ?_
  have hE_unit_le :
      ‖E_unit κ w‖ ≤ C₀ * ((1 + |w.im|) ^ B_tot) * Real.exp (-(Real.pi / 2) * |w.im|) := by
    have h0 := hE₀ w hw_lo hw_hi
    rw [G_split_zero_left, mul_one] at h0
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1y (le_max_left _ _)) hC₀_pos.le)
      (Real.exp_pos _).le
  have hcorr_le :
      ‖U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w‖ ≤
        (C_U * Real.sqrt Real.pi * C_G * I_max) * ((1 + |w.im|) ^ B_tot) *
          Real.exp (-(Real.pi / 2) * |w.im|) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖U_mellin w‖ * Real.sqrt Real.pi * ‖gammaHalfRatio w‖ * ‖I_angle κ x w‖
        ≤ (C_U * ((1 + |w.im|) ^ B_U) * Real.exp (-(Real.pi / 2) * |w.im|)) *
            Real.sqrt Real.pi * (C_G * ((1 + |w.im|) ^ M_G)) * I_max := by
          refine mul_le_mul ?_ hI_le (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ (hG_rat w hw_lo hw_hi) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (hU w hw_lo hw_hi) (Real.sqrt_nonneg _)
      _ = (C_U * Real.sqrt Real.pi * C_G * I_max) *
            (((1 + |w.im|) ^ B_U) * ((1 + |w.im|) ^ M_G)) *
            Real.exp (-(Real.pi / 2) * |w.im|) := by ring
      _ = (C_U * Real.sqrt Real.pi * C_G * I_max) *
            ((1 + |w.im|) ^ (B_U + M_G)) * Real.exp (-(Real.pi / 2) * |w.im|) := by
          rw [← Real.rpow_add (by positivity)]
      _ ≤ (C_U * Real.sqrt Real.pi * C_G * I_max) *
            ((1 + |w.im|) ^ B_tot) * Real.exp (-(Real.pi / 2) * |w.im|) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Real.exp_pos _).le
          exact Real.rpow_le_rpow_of_exponent_le h1y (le_max_right _ _)
  calc ‖E_unit κ w‖ +
        ‖U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w‖
      ≤ C₀ * ((1 + |w.im|) ^ B_tot) * Real.exp (-(Real.pi / 2) * |w.im|) +
          (C_U * Real.sqrt Real.pi * C_G * I_max) * ((1 + |w.im|) ^ B_tot) *
            Real.exp (-(Real.pi / 2) * |w.im|) := add_le_add hE_unit_le hcorr_le
    _ = C_tot * ((1 + |w.im|) ^ B_tot) * Real.exp (-(Real.pi / 2) * |w.im|) := by
        dsimp [C_tot]; ring

end

end TruthMines.Results.BeyondEndoscopySymPower
