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
public import TruthMines.Core.NumberTheory.Analytic.ZetaStripBounds

/-!
# Completed Zeta Quotient $U(w)$, Entire Angle-Split Kernel $D_x(w)$, and Exponential Vertical Decay

This module constructs the pole-free completed zeta quotient
$$U(w) = \frac{\xi(4w)}{\xi(1 + 2w)}, \qquad \xi(s) = s(1 - s)\Lambda_0(s) - 1,$$
together with the denominator-free entire pre-Poisson split factor $D_x(w)$ and the general
archimedean Mellin–Barnes kernels `E_unit κ` and the split multipliers. Using `poleFreeLFunction_ne_zero`,
`norm_logDeriv_poleFreeLFunction_le`, and `gamma_ratio_vertical_strip` from
`TruthMines.Core.NumberTheory.Analytic`, we prove:
1. `U_mellin` is analytic on `{w : ℂ | -1 / 4 < w.re}` and meromorphic on `ℂ`, with exponential
   vertical decay `O((1 + |t|)^B e^{-π |t| / 2})` uniformly on `-1 / 8 ≤ Re(w) ≤ 5 / 2`.
2. `riemannZeta` has polynomial vertical growth on every bounded vertical strip away from `s = 1`.
3. The constant-split kernel `E_unit κ w * G_split x₀ w` is analytic on
   `{w | -1 / 4 < w.re}` and decays like `O((1 + |t|)^B e^{-π |t| / 2})` uniformly on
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

/-! ## 3. General Gamma and zeta strip estimates from Core -/

export TruthMines.Core.NumberTheory.Analytic.DirichletAFE (
  norm_sq_gamma_half_add_mul_I_eq norm_sq_gamma_half_add_mul_I exists_gamma_strip_exp_bounds)

export TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds (
  exists_riemannZeta_vertical_strip_bound exists_inv_zetaMulSubOne_vertical_bound)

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

/-- Orbital-angle correction integral
$I_{\kappa, x}(w) = \int_{(-1, 1)} \theta_{\infty, \kappa}(y) (1 - y^2)^{w - 1/2} D_{x(y)}(w) \, dy$. -/
def I_angle (κ : ℕ) (x : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ y in Set.Ioo (-1 : ℝ) 1,
    thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) * D_split (x y) w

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


end

end TruthMines.Results.BeyondEndoscopySymPower
