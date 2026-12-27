/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.MellinSplitKernel
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Archimedean signs for the actual split Mellin kernels

The pole-cleared completed zeta on the real line is the Mellin
transform of the nonnegative theta kernel used in its native definition.
Its real convexity, symmetry, and positive value at one suffice to
control the second-order coefficient of the unit-split kernel.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private abbrev xiPair := HurwitzZeta.hurwitzEvenFEPair (0 : UnitAddCircle)

private theorem xiTheta_sub_pos {t : ℝ} (ht : 0 < t) :
    0 < HurwitzZeta.evenKernel 0 t - 1 := by
  have hs := HurwitzZeta.hasSum_int_evenKernel₀ (0 : ℝ) ht
  have hp := hs.summable.tsum_pos (fun n => by split_ifs <;> positivity) (1 : ℤ)
    (by simp; positivity)
  rw [hs.tsum_eq] at hp
  simpa using hp

private theorem xiPair_f_top {t : ℝ} (ht : 1 < t) :
    xiPair.f_modif t = ((HurwitzZeta.evenKernel 0 t - 1 : ℝ) : ℂ) := by
  unfold WeakFEPair.f_modif
  rw [Pi.add_apply, indicator_of_mem (mem_Ioi.mpr ht),
    indicator_of_notMem (fun h : t ∈ Ioo (0 : ℝ) 1 => not_lt_of_ge ht.le h.2), add_zero]
  simp [xiPair, HurwitzZeta.hurwitzEvenFEPair]

private theorem xiPair_g_eq : xiPair.g_modif = xiPair.f_modif := by
  funext t
  simp [WeakFEPair.g_modif, WeakFEPair.f_modif, xiPair,
    HurwitzZeta.hurwitzEvenFEPair, HurwitzZeta.evenKernel_eq_cosKernel_of_zero]

private theorem xiPair_f_re_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ (xiPair.f_modif t).re := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · have ht' : 0 < 1 / t := one_div_pos.mpr ht
    have ht1 : 1 < 1 / t := by rw [lt_one_div one_pos ht]; simpa using h
    have e := xiPair.hf_modif_FE (1 / t) ht'
    rw [one_div_one_div, xiPair_g_eq, xiPair_f_top ht1] at e
    rw [e]
    simp [xiPair, HurwitzZeta.hurwitzEvenFEPair, Complex.mul_re, smul_eq_mul]
    exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _) (xiTheta_sub_pos (inv_pos.mpr ht)).le
  · simp [WeakFEPair.f_modif]
  · rw [xiPair_f_top h]
    simpa using (xiTheta_sub_pos ht).le

/-- The real value of the entire pole-cleared completed zeta. -/
def realLambdaZero (s : ℝ) : ℝ := (completedRiemannZeta₀ (s : ℂ)).re

private def lambdaWeight (s t : ℝ) : ℝ :=
  t ^ (s / 2 - 1) * (xiPair.f_modif t).re

private theorem lambda_mellin_convergent (s : ℝ) :
    MellinConvergent xiPair.f_modif ((s : ℂ) / 2) :=
  (xiPair.isStrongFEPair_toStrongFEPair.hasMellin ((s : ℂ) / 2)).1

private theorem lambdaWeight_eq {t : ℝ} (ht : 0 < t) (s : ℝ) :
    (((t : ℂ) ^ ((s : ℂ) / 2 - 1)) • xiPair.f_modif t).re = lambdaWeight s t := by
  have hexp : (s : ℂ) / 2 - 1 = ((s / 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_cpow ht.le]
  simp [lambdaWeight, smul_eq_mul, Complex.mul_re]

private theorem lambdaWeight_integrable (s : ℝ) :
    IntegrableOn (lambdaWeight s) (Ioi (0 : ℝ)) := by
  have h := (lambda_mellin_convergent s).re
  exact h.congr_fun (fun t ht => lambdaWeight_eq ht s) measurableSet_Ioi

private theorem realLambdaZero_integral (s : ℝ) :
    realLambdaZero s = (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), lambdaWeight s t := by
  unfold realLambdaZero completedRiemannZeta₀ HurwitzZeta.completedHurwitzZetaEven₀
    WeakFEPair.Λ₀ mellin
  change ((∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s : ℂ) / 2 - 1) •
      xiPair.f_modif t) / 2).re = _
  rw [Complex.div_re]
  norm_num [Complex.mul_re, Complex.mul_im]
  have hre := (integral_re (lambda_mellin_convergent s)).symm
  change (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s : ℂ) / 2 - 1) *
      xiPair.f_modif t).re =
      ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((s : ℂ) / 2 - 1) *
        xiPair.f_modif t).re at hre
  have hi : (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((s : ℂ) / 2 - 1) *
        xiPair.f_modif t).re) = ∫ t in Ioi (0 : ℝ), lambdaWeight s t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact lambdaWeight_eq ht s
  rw [hre, hi]
  ring

theorem realLambdaZero_convex : ConvexOn ℝ Set.univ realLambdaZero := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, realLambdaZero_integral]
  have hint : ∀ s : ℝ, Integrable (lambdaWeight s) (volume.restrict (Ioi (0 : ℝ))) :=
    lambdaWeight_integrable
  have hp : ∫ t in Ioi (0 : ℝ), lambdaWeight (a*x+b*y) t ≤
      ∫ t in Ioi (0 : ℝ), a * lambdaWeight x t + b * lambdaWeight y t := by
    apply integral_mono_ae (hint _) (((hint x).const_mul a).add ((hint y).const_mul b))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := (convexOn_rpow_left ht).2 (Set.mem_univ (x/2-1)) (Set.mem_univ (y/2-1)) ha hb hab
    have hexp : (a*x+b*y)/2-1 = a*(x/2-1)+b*(y/2-1) := by nlinarith
    change t ^ (a*(x/2-1)+b*(y/2-1)) ≤ a*t^(x/2-1)+b*t^(y/2-1) at hh
    rw [lambdaWeight,hexp]
    have hr := mul_le_mul_of_nonneg_right hh (xiPair_f_re_nonneg ht)
    change t ^ (a*(x/2-1)+b*(y/2-1)) * (xiPair.f_modif t).re ≤
      a * lambdaWeight x t + b * lambdaWeight y t
    exact hr.trans_eq (by unfold lambdaWeight; ring)
  rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b), integral_const_mul,
    integral_const_mul] at hp
  linarith

theorem realLambdaZero_one_pos : 0 < realLambdaZero 1 := by
  rw [realLambdaZero_integral]
  apply mul_pos (by norm_num)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] lambdaWeight 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (xiPair_f_re_nonneg ht)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (lambdaWeight_integrable 1)]
  have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support (lambdaWeight 1) := by
    intro t ht
    apply ne_of_gt
    unfold lambdaWeight
    rw [xiPair_f_top ht.1]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [ht.1]) _) (by simpa using xiTheta_sub_pos (by linarith [ht.1] : 0 < t))
  have hvol : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo (1 : ℝ) 2) := by
    have hsub' : Ioo (1 : ℝ) 2 ⊆ Ioi 0 :=
      fun t ht => lt_trans zero_lt_one ht.1
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub', Real.volume_Ioo]
    norm_num
  exact hvol.trans_le (measure_mono hsub)

theorem realLambdaZero_one_lt_two : realLambdaZero 1 < 2 := by
  unfold realLambdaZero
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, completedRiemannZeta₀_one,
    show (4 : ℂ) * ↑Real.pi = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity : 0 ≤ 4 * Real.pi)]
  norm_num [Complex.add_re, Complex.sub_re, Complex.div_re, Complex.normSq_apply]
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hlog : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  linarith

theorem realLambdaZero_hasDerivAt (s : ℝ) :
    HasDerivAt realLambdaZero (deriv completedRiemannZeta₀ (s : ℂ)).re s := by
  have h := (differentiable_completedZeta₀ (s : ℂ)).hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h.comp_ofReal)

theorem realLambdaZero_deriv_one_nonneg :
    0 ≤ (deriv completedRiemannZeta₀ 1).re := by
  have h := realLambdaZero_convex.slope_le_of_hasDerivAt (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (1 : ℝ)) zero_lt_one (realLambdaZero_hasDerivAt 1)
  have e : realLambdaZero 0 = realLambdaZero 1 := by
    unfold realLambdaZero
    simpa using congrArg Complex.re (completedRiemannZeta₀_one_sub (1 : ℂ))
  simpa [slope_def_field,e] using h

private theorem lambda_one_real :
    completedRiemannZeta₀ 1 = ((realLambdaZero 1 : ℝ) : ℂ) := by
  unfold realLambdaZero
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, completedRiemannZeta₀_one,
    show (4 : ℂ) * ↑Real.pi = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity : 0 ≤ 4 * Real.pi)]
  norm_num [Complex.div_re, Complex.normSq_apply, Complex.ext_iff]

private theorem xiEntire_derivative (s : ℂ) :
    HasDerivAt xiEntire
      ((1 - 2*s) * completedRiemannZeta₀ s +
        s*(1-s) * deriv completedRiemannZeta₀ s) s := by
  have h₁ := (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)
  have h₂ := ((hasDerivAt_id s).mul h₁).mul
    (differentiable_completedZeta₀ s).hasDerivAt
  convert h₂.sub_const (1 : ℂ) using 1
  · funext x
    rfl
  · simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
    ring

private theorem xiEntire_deriv_eq (s : ℂ) :
    deriv xiEntire s = (1 - 2*s) * completedRiemannZeta₀ s +
      s*(1-s) * deriv completedRiemannZeta₀ s := (xiEntire_derivative s).deriv

private theorem xiEntire_derivative_one :
    HasDerivAt xiEntire (-completedRiemannZeta₀ 1) 1 := by
  convert xiEntire_derivative 1 using 1 <;> ring

private theorem xiEntire_second_one :
    HasDerivAt (deriv xiEntire)
      (-2 * completedRiemannZeta₀ 1 - 2 * deriv completedRiemannZeta₀ 1) 1 := by
  have hL := (differentiable_completedZeta₀ (1 : ℂ)).hasDerivAt
  have hL' := (differentiable_completedZeta₀.analyticAt (1 : ℂ)).deriv.differentiableAt.hasDerivAt
  have h₁ := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub
    ((hasDerivAt_id (1 : ℂ)).const_mul 2)).mul hL
  have h₂ := ((hasDerivAt_id (1 : ℂ)).mul
    ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id 1))).mul hL'
  convert h₁.add h₂ using 1
  · funext z
    rw [xiEntire_deriv_eq]
    rfl
  · norm_num [id_eq, Pi.sub_apply, Pi.mul_apply] <;> ring

private theorem xi_logDeriv_one :
    logDeriv xiEntire 1 = completedRiemannZeta₀ 1 := by
  rw [logDeriv_apply, xiEntire_derivative_one.deriv, xiEntire_one]
  ring

private theorem xi_logDeriv_second :
    HasDerivAt (logDeriv xiEntire)
      (2*completedRiemannZeta₀ 1 + 2*deriv completedRiemannZeta₀ 1 -
        completedRiemannZeta₀ 1 ^ 2) 1 := by
  have h := xiEntire_second_one.div xiEntire_derivative_one (by simp : xiEntire 1 ≠ 0)
  convert h using 1
  · rfl
  · rw [xiEntire_one, xiEntire_derivative_one.deriv]
    ring

private theorem xi_logDeriv_second_re_pos :
    0 < (deriv (logDeriv xiEntire) 1).re := by
  rw [xi_logDeriv_second.deriv, lambda_one_real]
  simp [Complex.mul_re, Complex.sub_re, pow_two]
  have hp := mul_pos realLambdaZero_one_pos (sub_pos.mpr realLambdaZero_one_lt_two)
  linarith [realLambdaZero_deriv_one_nonneg]

private theorem affine_minus_four_derivative (w : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - 4*z) (-4 : ℂ) w := by
  convert (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul 4) using 1
  · rfl
  · norm_num

private theorem affine_plus_two_derivative (w : ℂ) :
    HasDerivAt (fun z : ℂ => 1 + 2*z) (2 : ℂ) w := by
  convert (hasDerivAt_const w (1 : ℂ)).add ((hasDerivAt_id w).const_mul 2) using 1
  · rfl
  · norm_num

private theorem U_logDeriv_eq_near_zero :
    logDeriv U_mellin =ᶠ[𝓝 (0 : ℂ)] fun w =>
      -4 * logDeriv xiEntire (1-4*w) - 2 * logDeriv xiEntire (1+2*w) := by
  have h₁ : Continuous (fun w : ℂ => xiEntire (1-4*w)) :=
    differentiable_xiEntire.continuous.comp (by fun_prop)
  have h₂ : Continuous (fun w : ℂ => xiEntire (1+2*w)) :=
    differentiable_xiEntire.continuous.comp (by fun_prop)
  have hn₁ := h₁.continuousAt (x := (0 : ℂ)) |>.eventually_ne
    (show xiEntire (1-4*(0 : ℂ)) ≠ 0 by simp)
  have hn₂ := h₂.continuousAt (x := (0 : ℂ)) |>.eventually_ne
    (show xiEntire (1+2*(0 : ℂ)) ≠ 0 by simp)
  filter_upwards [hn₁,hn₂] with w h₁w h₂w
  have hU : U_mellin = fun z => xiEntire (1-4*z) / xiEntire (1+2*z) := by
    funext z
    rw [U_mellin, xiEntire_one_sub]
  have had : DifferentiableAt ℂ (fun z => xiEntire (1-4*z)) w := by
    change DifferentiableAt ℂ (xiEntire ∘ fun z => 1-4*z) w
    exact (differentiable_xiEntire (1-4*w)).comp w (affine_minus_four_derivative w).differentiableAt
  have hbd : DifferentiableAt ℂ (fun z => xiEntire (1+2*z)) w := by
    change DifferentiableAt ℂ (xiEntire ∘ fun z => 1+2*z) w
    exact (differentiable_xiEntire (1+2*w)).comp w (affine_plus_two_derivative w).differentiableAt
  rw [hU, logDeriv_fun_div w h₁w h₂w had hbd,
    logDeriv_fun_comp (differentiable_xiEntire _) (affine_minus_four_derivative w).differentiableAt,
    logDeriv_fun_comp (differentiable_xiEntire _) (affine_plus_two_derivative w).differentiableAt,
    (affine_minus_four_derivative w).deriv, (affine_plus_two_derivative w).deriv]
  ring

private theorem U_logDeriv_zero :
    logDeriv U_mellin 0 = -6 * completedRiemannZeta₀ 1 := by
  rw [U_logDeriv_eq_near_zero.eq_of_nhds]
  norm_num [xi_logDeriv_one]
  ring

private theorem U_logDeriv_second :
    HasDerivAt (logDeriv U_mellin)
      (12 * (2*completedRiemannZeta₀ 1 + 2*deriv completedRiemannZeta₀ 1 -
        completedRiemannZeta₀ 1 ^ 2)) 0 := by
  let q : ℂ := 2*completedRiemannZeta₀ 1 + 2*deriv completedRiemannZeta₀ 1 -
    completedRiemannZeta₀ 1 ^ 2
  have h₁ : HasDerivAt (logDeriv xiEntire) q (1-4*(0 : ℂ)) := by
    simpa [q] using xi_logDeriv_second
  have h₂ : HasDerivAt (logDeriv xiEntire) q (1+2*(0 : ℂ)) := by
    simpa [q] using xi_logDeriv_second
  have h := ((h₁.comp 0 (affine_minus_four_derivative 0)).const_mul (-4)).sub
    ((h₂.comp 0 (affine_plus_two_derivative 0)).const_mul 2)
  apply HasDerivAt.congr_of_eventuallyEq _ U_logDeriv_eq_near_zero
  convert h using 1
  · rfl
  · dsimp [q]
    ring

private theorem U_logDeriv_second_re_pos :
    0 < (deriv (logDeriv U_mellin) 0).re := by
  rw [U_logDeriv_second.deriv, ← xi_logDeriv_second.deriv]
  simpa [Complex.mul_re] using mul_pos (by norm_num : (0 : ℝ) < 12)
    xi_logDeriv_second_re_pos

private abbrev alphaR (κ : ℕ) : ℝ := (κ : ℝ) - 1/2
private abbrev alphaC (κ : ℕ) : ℂ := (alphaR κ : ℂ)

private theorem alphaR_pos {κ : ℕ} (hκ : 2 ≤ κ) : 0 < alphaR κ := by
  have h : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  dsimp [alphaR]
  linarith

private theorem alphaC_ne_zero {κ : ℕ} (hκ : 2 ≤ κ) : alphaC κ ≠ 0 :=
  ofReal_ne_zero.mpr (alphaR_pos hκ).ne'

private theorem affinePlus_derivative (a w : ℂ) :
    HasDerivAt (fun z : ℂ => a+z) 1 w := by
  convert (hasDerivAt_const w a).add (hasDerivAt_id w) using 1
  · rfl
  · simp

private theorem affineMinus_derivative (a w : ℂ) :
    HasDerivAt (fun z : ℂ => a-z) (-1) w := by
  convert (hasDerivAt_const w a).sub (hasDerivAt_id w) using 1
  · rfl
  · simp

private theorem E_logDeriv_eq_near_zero {κ : ℕ} (hκ : 2 ≤ κ) :
    logDeriv (E_unit κ) =ᶠ[𝓝 (0 : ℂ)] fun w =>
      logDeriv U_mellin w - 1 / (alphaC κ + w) +
        ∑ m ∈ Finset.Ico 2 κ,
          (-1 / (alphaC m - w) - 1 / (alphaC m + w)) := by
  have hmem0 : (0 : ℂ) ∈ mellinZeroFreeOpen := mem_mellinZeroFreeOpen_of_nonneg_re (by simp)
  have hU := (analyticOnNhd_U_mellin 0 hmem0).continuousAt.eventually_ne
    (show U_mellin 0 ≠ 0 by simp)
  have hplus (m : ℕ) (hm : 2 ≤ m) :
      ∀ᶠ w : ℂ in 𝓝 0, alphaC m + w ≠ 0 :=
    (affinePlus_derivative (alphaC m) 0).continuousAt.eventually_ne
      (by simpa using alphaC_ne_zero hm)
  have hminus (m : ℕ) (hm : 2 ≤ m) :
      ∀ᶠ w : ℂ in 𝓝 0, alphaC m - w ≠ 0 :=
    (affineMinus_derivative (alphaC m) 0).continuousAt.eventually_ne
      (by simpa using alphaC_ne_zero hm)
  have hfin : ∀ᶠ w : ℂ in 𝓝 0, ∀ m ∈ Finset.Ico 2 κ,
      alphaC m - w ≠ 0 ∧ alphaC m + w ≠ 0 := by
    apply (eventually_all_finset _).2
    intro m hm
    exact (hminus m (Finset.mem_Ico.mp hm).1).and (hplus m (Finset.mem_Ico.mp hm).1)
  filter_upwards [isOpen_mellinZeroFreeOpen.mem_nhds hmem0, hU, hplus κ hκ, hfin] with
    w hw hUw hκw hmw
  let A : ℂ → ℂ := fun z => U_mellin z / (alphaC κ+z)
  let B : ℕ → ℂ → ℂ := fun m z => (alphaC m-z) / (alphaC m+z)
  have hAd : DifferentiableAt ℂ A w := (analyticOnNhd_U_mellin w hw).differentiableAt.div
    (affinePlus_derivative _ w).differentiableAt hκw
  have hBd (m : ℕ) (hm : m ∈ Finset.Ico 2 κ) : DifferentiableAt ℂ (B m) w :=
    (affineMinus_derivative _ w).differentiableAt.div
      (affinePlus_derivative _ w).differentiableAt (hmw m hm).2
  have hBn (m : ℕ) (hm : m ∈ Finset.Ico 2 κ) : B m w ≠ 0 :=
    div_ne_zero (hmw m hm).1 (hmw m hm).2
  have hAld : logDeriv A w = logDeriv U_mellin w - 1/(alphaC κ+w) := by
    unfold A
    rw [logDeriv_fun_div w hUw hκw (analyticOnNhd_U_mellin w hw).differentiableAt
      (affinePlus_derivative _ w).differentiableAt]
    simp only [logDeriv_apply]
    change deriv U_mellin w / U_mellin w -
      deriv (fun z => alphaC κ + z) w / (alphaC κ + w) = _
    rw [(affinePlus_derivative (alphaC κ) w).deriv]
  have hBld (m : ℕ) (hm : m ∈ Finset.Ico 2 κ) :
      logDeriv (B m) w = -1/(alphaC m-w) - 1/(alphaC m+w) := by
    unfold B
    rw [logDeriv_fun_div w (hmw m hm).1 (hmw m hm).2
      (affineMinus_derivative _ w).differentiableAt (affinePlus_derivative _ w).differentiableAt]
    simp only [logDeriv_apply]
    change deriv (fun z => alphaC m-z) w/(alphaC m-w) -
      deriv (fun z => alphaC m+z) w/(alphaC m+w) = _
    rw [(affineMinus_derivative (alphaC m) w).deriv,
      (affinePlus_derivative (alphaC m) w).deriv]
  change logDeriv (fun z => A z * ∏ m ∈ Finset.Ico 2 κ, B m z) w = _
  have hAn : A w ≠ 0 := div_ne_zero hUw hκw
  have hprod_n : (∏ m ∈ Finset.Ico 2 κ, B m w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hBn
  have hprod_d : DifferentiableAt ℂ (fun z => ∏ m ∈ Finset.Ico 2 κ, B m z) w :=
    DifferentiableAt.fun_finsetProd hBd
  rw [logDeriv_fun_mul w hAn hprod_n hAd hprod_d,
    logDeriv_fun_prod hBn hBd, hAld]
  congr 1
  exact Finset.sum_congr rfl hBld

private theorem E_logDeriv_zero {κ : ℕ} (hκ : 2 ≤ κ) :
    logDeriv (E_unit κ) 0 =
      -6 * completedRiemannZeta₀ 1 - 1/alphaC κ -
        ∑ m ∈ Finset.Ico 2 κ, 2/alphaC m := by
  rw [(E_logDeriv_eq_near_zero hκ).eq_of_nhds, U_logDeriv_zero]
  simp only [add_zero, sub_zero]
  have hsum : (∑ m ∈ Finset.Ico 2 κ, (-1/alphaC m - 1/alphaC m)) =
      -(∑ m ∈ Finset.Ico 2 κ, 2/alphaC m) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hsum]
  ring

private theorem logFactor_derivative_zero (a : ℂ) (ha : a ≠ 0) :
    HasDerivAt (fun w => -1/(a-w) - 1/(a+w)) 0 0 := by
  have h₁ := (hasDerivAt_const (0 : ℂ) (-1 : ℂ)).div
    (affineMinus_derivative a 0) (by simpa using ha)
  have h₂ := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).div
    (affinePlus_derivative a 0) (by simpa using ha)
  convert h₁.sub h₂ using 1 <;> simp

private theorem E_logDeriv_second {κ : ℕ} (hκ : 2 ≤ κ) :
    HasDerivAt (logDeriv (E_unit κ))
      (12 * (2*completedRiemannZeta₀ 1 + 2*deriv completedRiemannZeta₀ 1 -
        completedRiemannZeta₀ 1 ^ 2) + (alphaC κ)⁻¹ ^ 2) 0 := by
  have h₂ := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).div
    (affinePlus_derivative (alphaC κ) 0) (by simpa using alphaC_ne_zero hκ)
  have hsum : HasDerivAt (fun w => ∑ m ∈ Finset.Ico 2 κ,
      (-1/(alphaC m-w) - 1/(alphaC m+w))) 0 0 := by
    simpa using (HasDerivAt.fun_sum (u := Finset.Ico 2 κ) (A' := fun _ => (0 : ℂ))
      (fun m hm => logFactor_derivative_zero (alphaC m) (alphaC_ne_zero (Finset.mem_Ico.mp hm).1)))
  apply HasDerivAt.congr_of_eventuallyEq _ (E_logDeriv_eq_near_zero hκ)
  convert (U_logDeriv_second.sub h₂).add hsum using 1 <;> simp [inv_pow, div_eq_mul_inv]

private def weightLogSlope (κ : ℕ) : ℝ :=
  6 * realLambdaZero 1 + 1 / alphaR κ +
    ∑ m ∈ Finset.Ico 2 κ, 2 / alphaR m

private theorem weightLogSlope_ge {κ : ℕ} (hκ : 2 ≤ κ) :
    1 / alphaR κ ≤ weightLogSlope κ := by
  have hs : 0 ≤ ∑ m ∈ Finset.Ico 2 κ, 2 / alphaR m := by
    apply Finset.sum_nonneg
    intro m hm
    exact div_nonneg (by norm_num) (alphaR_pos (Finset.mem_Ico.mp hm).1).le
  unfold weightLogSlope
  linarith [realLambdaZero_one_pos]

private theorem E_logDeriv_zero_real {κ : ℕ} (hκ : 2 ≤ κ) :
    logDeriv (E_unit κ) 0 = -(weightLogSlope κ : ℂ) := by
  rw [E_logDeriv_zero hκ, lambda_one_real]
  unfold weightLogSlope
  push_cast
  ring

private theorem E_deriv_eq_near_zero {κ : ℕ} (hκ : 2 ≤ κ) :
    deriv (E_unit κ) =ᶠ[𝓝 (0 : ℂ)] fun w =>
      E_unit κ w * logDeriv (E_unit κ) w := by
  have h := (analyticOnNhd_E_unit hκ 0 (mem_mellinZeroFreeOpen_of_nonneg_re (by simp))).continuousAt
  have hne := h.eventually_ne (show E_unit κ 0 ≠ 0 by
    rw [E_unit_zero hκ]
    exact inv_ne_zero (alphaC_ne_zero hκ))
  filter_upwards [hne] with w hw
  rw [logDeriv_apply]
  field_simp

private theorem E_derivative_zero_real {κ : ℕ} (hκ : 2 ≤ κ) :
    deriv (E_unit κ) 0 = (-((alphaR κ)⁻¹ * weightLogSlope κ : ℝ) : ℂ) := by
  rw [(E_deriv_eq_near_zero hκ).eq_of_nhds, E_logDeriv_zero_real hκ, E_unit_zero hκ]
  push_cast
  ring

private theorem E_second {κ : ℕ} (hκ : 2 ≤ κ) :
    HasDerivAt (deriv (E_unit κ))
      (deriv (E_unit κ) 0 * logDeriv (E_unit κ) 0 +
        E_unit κ 0 * (12 * (deriv (logDeriv xiEntire) 1) + (alphaC κ)⁻¹ ^ 2)) 0 := by
  have h := (analyticOnNhd_E_unit hκ 0 (mem_mellinZeroFreeOpen_of_nonneg_re (by simp))).differentiableAt.hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ (E_deriv_eq_near_zero hκ)
  rw [xi_logDeriv_second.deriv]
  exact h.mul (E_logDeriv_second hκ)

private theorem E_second_re_gt {κ : ℕ} (hκ : 2 ≤ κ) :
    2 / (alphaR κ)^3 < (deriv (deriv (E_unit κ)) 0).re := by
  rw [(E_second hκ).deriv, E_derivative_zero_real hκ, E_logDeriv_zero_real hκ, E_unit_zero hκ]
  have ha := alphaR_pos hκ
  have hB := weightLogSlope_ge hκ
  have hBinv : 0 ≤ (alphaR κ)⁻¹ := inv_nonneg.mpr ha.le
  have hB' : (alphaR κ)⁻¹ ≤ weightLogSlope κ := by simpa [one_div] using hB
  have hs := pow_le_pow_left₀ hBinv hB' (2 : ℕ)
  have hp := mul_pos (inv_pos.mpr ha) xi_logDeriv_second_re_pos
  change 2 / (alphaR κ)^3 <
    ((-(((alphaR κ)⁻¹ * weightLogSlope κ : ℝ) : ℂ)) * -((weightLogSlope κ : ℝ) : ℂ) +
      ((↑(alphaR κ) : ℂ)⁻¹) * (12*deriv (logDeriv xiEntire) 1 +
        ((↑(alphaR κ) : ℂ)⁻¹)^2)).re
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hh := mul_le_mul_of_nonneg_left hs hBinv
  rw [div_eq_mul_inv, ← inv_pow]
  nlinarith

private def ellReal (κ : ℕ) (t : ℝ) : ℝ := (E_unit κ (I * (t : ℂ))).re

/-- The true real even kernel on the imaginary contour. -/
def unitEvenKernel (κ : ℕ) (t : ℝ) : ℝ :=
  (E_unit κ (Complex.I * (t : ℂ))).re - ((κ : ℝ) - 1/2) / (((κ : ℝ) - 1/2)^2 + t^2)

private theorem ellReal_analyticAt {κ : ℕ} (hκ : 2 ≤ κ) (t : ℝ) :
    AnalyticAt ℝ (ellReal κ) t := by
  have hE := analyticOnNhd_E_unit hκ _ (mem_mellinZeroFreeOpen_of_nonneg_re
    (show 0 ≤ (I*(t : ℂ)).re by simp))
  exact (hE.comp (show AnalyticAt ℂ (fun z : ℂ => I*z) (t : ℂ) by fun_prop)).re_ofReal

private theorem ellReal_hasDerivAt {κ : ℕ} (hκ : 2 ≤ κ) (t : ℝ) :
    HasDerivAt (ellReal κ) (deriv (E_unit κ) (I*(t : ℂ)) * I).re t := by
  have hE := (analyticOnNhd_E_unit hκ _ (mem_mellinZeroFreeOpen_of_nonneg_re
    (show 0 ≤ (I*(t : ℂ)).re by simp))).differentiableAt.hasDerivAt
  have hi : HasDerivAt (fun z : ℂ => I*z) I (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul I
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hE.comp _ hi).comp_ofReal)

private theorem ellReal_derivative_zero {κ : ℕ} (hκ : 2 ≤ κ) :
    deriv (ellReal κ) 0 = 0 := by
  rw [(ellReal_hasDerivAt hκ 0).deriv]
  simp [E_derivative_zero_real hκ, Complex.mul_re]

private theorem ellReal_zero {κ : ℕ} (hκ : 2 ≤ κ) :
    ellReal κ 0 = (alphaR κ)⁻¹ := by
  unfold ellReal
  simp only [ofReal_zero, mul_zero, E_unit_zero hκ]
  change ((↑(alphaR κ) : ℂ)⁻¹).re = _
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

private theorem ellReal_second_zero {κ : ℕ} (hκ : 2 ≤ κ) :
    HasDerivAt (deriv (ellReal κ)) (-(deriv (deriv (E_unit κ)) 0).re) 0 := by
  have h₁ : HasDerivAt (deriv (E_unit κ)) (deriv (deriv (E_unit κ)) 0)
      (I * ((0 : ℝ) : ℂ)) := by simpa [(E_second hκ).deriv] using E_second hκ
  have hi : HasDerivAt (fun z : ℂ => I*z) I ((0 : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul I
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((h₁.comp _ hi).mul_const I).comp_ofReal)
  have heq : deriv (ellReal κ) = fun t : ℝ => (deriv (E_unit κ) (I*(t : ℂ)) * I).re :=
    funext fun t => (ellReal_hasDerivAt hκ t).deriv
  rw [heq]
  convert h using 1
  · rfl
  · rw [show deriv (deriv (E_unit κ)) 0 * I * I =
      -(deriv (deriv (E_unit κ)) 0) by rw [mul_assoc, ← pow_two, I_sq]; ring]
    simp

private theorem ellReal_taylor_limit {κ : ℕ} (hκ : 2 ≤ κ) :
    Tendsto (fun t : ℝ =>
      (ellReal κ t - ((alphaR κ)⁻¹ -
        (deriv (deriv (E_unit κ)) 0).re / 2 * t^2)) / t^2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hd : ContDiff ℝ 2 (ellReal κ) :=
    contDiff_iff_contDiffAt.mpr (fun t => (ellReal_analyticAt hκ t).contDiffAt)
  have h := Real.taylor_tendsto (f := ellReal κ) (n := 2) (s := Set.univ) convex_univ
    (Set.mem_univ (0 : ℝ)) hd.contDiffOn
  rw [nhdsWithin_univ] at h
  have heq (t : ℝ) : taylorWithinEval (ellReal κ) 2 Set.univ 0 t =
      (alphaR κ)⁻¹ - (deriv (deriv (E_unit κ)) 0).re / 2 * t^2 := by
    simp [show (2 : ℕ) = 1+1 by rfl, taylorWithinEval_succ, iteratedDerivWithin_univ,
      ellReal_zero hκ, iteratedDeriv_succ, ellReal_derivative_zero hκ,
      (ellReal_second_zero hκ).deriv, smul_eq_mul]
    ring
  simpa only [heq, sub_zero] using h.mono_left nhdsWithin_le_nhds

theorem continuous_unitEvenKernel {κ : ℕ} (hκ : 2 ≤ κ) : Continuous (unitEvenKernel κ) := by
  have he : Continuous (ellReal κ) :=
    continuous_iff_continuousAt.mpr fun t => (ellReal_analyticAt hκ t).continuousAt
  change Continuous (fun t => ellReal κ t - alphaR κ / ((alphaR κ)^2+t^2))
  apply he.sub
  apply continuous_const.div (by fun_prop)
  intro t
  have hα := alphaR_pos hκ
  positivity

theorem unitEvenKernel_zero {κ : ℕ} (hκ : 2 ≤ κ) : unitEvenKernel κ 0 = 0 := by
  change ellReal κ 0 - alphaR κ / ((alphaR κ)^2+(0 : ℝ)^2) = 0
  rw [ellReal_zero hκ]
  have h (a : ℝ) (ha : a ≠ 0) : a⁻¹ - a / (a^2+(0 : ℝ)^2) = 0 := by
    field_simp
    ring
  exact h (alphaR κ) (alphaR_pos hκ).ne'
  
/-- All-weight strict negativity of the quadratic coefficient. No numerical
estimate for the ratio on the full imaginary line is required here. -/
theorem unitEvenKernel_quadratic {κ : ℕ} (hκ : 2 ≤ κ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℝ => unitEvenKernel κ t / t^2)
      (𝓝[≠] 0) (𝓝 (-c)) := by
  let c := (deriv (deriv (E_unit κ)) 0).re / 2 - 1/(alphaR κ)^3
  have hc : 0 < c := by
    dsimp [c]
    have h := E_second_re_gt hκ
    rw [show (2 : ℝ) / alphaR κ ^ 3 = 2 * (1 / alphaR κ ^ 3) by ring] at h
    linarith
  refine ⟨c,hc,?_⟩
  have hα := alphaR_pos hκ
  have hrat : Tendsto (fun t : ℝ => 1/(alphaR κ*((alphaR κ)^2+t^2)))
      (𝓝[≠] 0) (𝓝 (1/(alphaR κ)^3)) := by
    have hc : ContinuousAt (fun t : ℝ => 1/(alphaR κ*((alphaR κ)^2+t^2))) 0 := by
      apply continuousAt_const.div (by fun_prop)
      positivity
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    · congr 1
      ring
  have h := ((ellReal_taylor_limit hκ).sub_const
      ((deriv (deriv (E_unit κ)) 0).re / 2)).add hrat
  have h' : Tendsto (fun t : ℝ =>
      (ellReal κ t - ((alphaR κ)⁻¹ - (deriv (deriv (E_unit κ)) 0).re / 2 * t^2))/t^2 -
      (deriv (deriv (E_unit κ)) 0).re / 2 + 1/(alphaR κ*((alphaR κ)^2+t^2)))
      (𝓝[≠] 0) (𝓝 (-c)) := by
    convert h using 1 <;> dsimp [c] <;> ring
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hden : (alphaR κ)^2+t^2 ≠ 0 := by positivity
  change _ = (ellReal κ t - alphaR κ / ((alphaR κ)^2+t^2))/t^2
  have h_alg (a x d t : ℝ) (ha : a ≠ 0) (ht : t ≠ 0)
      (hd : a^2+t^2 ≠ 0) :
      (x - (a⁻¹ - d/2*t^2))/t^2 - d/2 + 1/(a*(a^2+t^2)) =
        (x-a/(a^2+t^2))/t^2 := by
    field_simp [ha,ht,hd]
    ring
  exact h_alg (alphaR κ) (ellReal κ t) _ t hα.ne' ht' hden

/-- Polynomial decay of the actual elliptic kernel on the imaginary axis,
deduced from the already proved exponential vertical-strip estimate. -/
theorem exists_E_unit_imaginary_decay {κ : ℕ} (hκ : 2 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖E_unit κ (I*(t : ℂ))‖ ≤ C/(1+t^2) := by
  obtain ⟨C,B,hC,hB,h⟩ := exists_E_const_vertical_exp_decay hκ 0
  obtain ⟨D,hD,hD'⟩ := exists_exp_neg_pi_half_le_rpow_neg_three_halves (B+1/2)
  refine ⟨C*D,by positivity,fun t => ?_⟩
  let u := |t|
  have hu : 0 ≤ u := abs_nonneg _
  have hp : 0 < 1+u := by linarith
  have hstrip := h (I*(t : ℂ)) (by simp) (by simp; norm_num)
  have hstrip' : ‖E_unit κ (I*(t : ℂ))‖ ≤
      C*((1+u)^B)*Real.exp (-(Real.pi/2)*u) := by
    simpa [u, mul_assoc] using hstrip
  have h₁ := mul_le_mul_of_nonneg_right (hD' u hu)
    (Real.rpow_nonneg hp.le (-(1 : ℝ)/2))
  have hL : (1+u)^(B+(1:ℝ)/2)*Real.exp (-(Real.pi/2)*u) *
      (1+u)^(-(1:ℝ)/2) =
      (1+u)^B*Real.exp (-(Real.pi/2)*u) := by
    rw [mul_right_comm, ← Real.rpow_add hp]
    congr 2
    ring
  have hR : D * (1+u)^(-(3:ℝ)/2) * (1+u)^(-(1:ℝ)/2) =
      D / (1+u)^2 := by
    rw [mul_assoc, ← Real.rpow_add hp, show -(3:ℝ)/2 + -(1:ℝ)/2 = -(2:ℝ) by norm_num,
      Real.rpow_neg hp.le, Real.rpow_two]
    ring
  rw [hL,hR] at h₁
  calc
    ‖E_unit κ (I*(t : ℂ))‖ ≤ C*((1+u)^B * Real.exp (-(Real.pi/2)*u)) := by
      simpa [mul_assoc] using hstrip'
    _ ≤ C*(D/(1+u)^2) := mul_le_mul_of_nonneg_left h₁ hC.le
    _ ≤ C*D/(1+t^2) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hsq : u^2 = t^2 := sq_abs t
      nlinarith

theorem exists_unitEvenKernel_far_bound {κ : ℕ} (hκ : 2 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |unitEvenKernel κ t| ≤ C/(1+t^2) := by
  obtain ⟨C,hC,hE⟩ := exists_E_unit_imaginary_decay hκ
  refine ⟨C + 4*((κ : ℝ)+1),by positivity,fun t => ?_⟩
  have hH := norm_H_hyp_strip_le hκ (w := I*(t : ℂ)) (by simp) (by simp)
  rw [H_hyp_imaginary, norm_neg, Complex.norm_real] at hH
  have hH' : |alphaR κ/((alphaR κ)^2+t^2)| ≤ 4*((κ : ℝ)+1)/(1+t^2) := by
    simpa [alphaR, abs_div] using hH
  calc |unitEvenKernel κ t| ≤ |(E_unit κ (I*(t : ℂ))).re| +
      |alphaR κ/((alphaR κ)^2+t^2)| := abs_sub _ _
    _ ≤ C/(1+t^2) + 4*((κ : ℝ)+1)/(1+t^2) :=
      add_le_add ((Complex.abs_re_le_norm _).trans (hE t)) hH'
    _ = (C+4*((κ : ℝ)+1))/(1+t^2) := by ring

theorem exists_unitEvenKernel_global_bound {κ : ℕ} (hκ : 2 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |unitEvenKernel κ t| ≤ C*t^2/(1+t^4) := by
  obtain ⟨c,hc,hlim⟩ := unitEvenKernel_quadratic hκ
  obtain ⟨D,hD,hfar⟩ := exists_unitEvenKernel_far_bound hκ
  let g := Function.update (fun t : ℝ => unitEvenKernel κ t/t^2*(1+t^4)) 0 (-c)
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      rw [continuousAt_iff_punctured_nhds]
      have hpow : Tendsto (fun x : ℝ => 1+x^4) (𝓝[≠] 0) (𝓝 1) := by
        simpa using (show Continuous (fun x : ℝ => 1+x^4) by fun_prop).continuousAt
          (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
      have hh := hlim.mul hpow
      simp only [mul_one] at hh
      change Tendsto g (𝓝[≠] 0) (𝓝 (g 0))
      rw [show g 0 = -c by simp [g]]
      apply hh.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      unfold g
      rw [Function.update_of_ne hx]
    · have h₀ : ContinuousAt (fun x : ℝ => unitEvenKernel κ x/x^2*(1+x^4)) t :=
        (((continuous_unitEvenKernel hκ).continuousAt).div
          ((continuous_id.pow 2).continuousAt : ContinuousAt (fun x : ℝ => x^2) t)
          (pow_ne_zero 2 ht)).mul
          ((continuous_const.add (continuous_id.pow 4)).continuousAt :
            ContinuousAt (fun x : ℝ => 1+x^4) t)
      apply h₀.congr
      filter_upwards [eventually_ne_nhds ht] with x hx
      unfold g
      rw [Function.update_of_ne hx]
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  let C := max (max M 1) D
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans (le_max_left _ _))
  refine ⟨C,hC,fun t => ?_⟩
  by_cases ht0 : t=0
  · subst t
    simp [unitEvenKernel_zero hκ]
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ Icc (-1:ℝ) 1 := abs_le.mp ht
    have h := hM t hmem
    have h' : |unitEvenKernel κ t|/t^2*(1+t^4) ≤ M := by
      simpa [g,Function.update_of_ne ht0,Real.norm_eq_abs,abs_mul,abs_div,
        abs_of_nonneg (show 0 ≤ t^2 by positivity),abs_of_nonneg (show 0 ≤ 1+t^4 by positivity)] using h
    have h'' : |unitEvenKernel κ t|/t^2*(1+t^4) ≤ C :=
      h'.trans ((le_max_left M 1).trans (le_max_left _ _))
    apply (le_div_iff₀ (by positivity : 0<1+t^4)).mpr
    have hh := (div_le_iff₀ (show 0<t^2 by positivity)).mp
      (show (|unitEvenKernel κ t| * (1+t^4))/t^2 ≤ C by simpa [div_mul_eq_mul_div] using h'')
    exact hh
  · have hs : 1 ≤ t^2 := by
      have h := sq_le_sq.mpr (show |(1:ℝ)| ≤ |t| by simpa using le_of_lt (lt_of_not_ge ht))
      simpa using h
    calc |unitEvenKernel κ t| ≤ D/(1+t^2) := hfar t
      _ ≤ C/(1+t^2) := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C*t^2/(1+t^4) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hh : 1+t^4 ≤ t^2*(1+t^2) := by nlinarith
        simpa [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hh hC.le

private theorem xiPair_f_real {t : ℝ} (ht : 0 < t) :
    xiPair.f_modif t = (((xiPair.f_modif t).re : ℝ) : ℂ) := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · have ht' : 0 < 1/t := one_div_pos.mpr ht
    have ht1 : 1 < 1/t := by rw [lt_one_div one_pos ht]; simpa using h
    have e := xiPair.hf_modif_FE (1/t) ht'
    rw [one_div_one_div,xiPair_g_eq,xiPair_f_top ht1] at e
    rw [e]
    simp [xiPair, HurwitzZeta.hurwitzEvenFEPair, smul_eq_mul] <;> push_cast <;> ring
  · simp [WeakFEPair.f_modif]
  · rw [xiPair_f_top h]
    simp

private theorem lambda_general_mellin (s : ℂ) :
    MellinConvergent xiPair.f_modif (s/2) :=
  (xiPair.isStrongFEPair_toStrongFEPair.hasMellin (s/2)).1

private theorem lambda_complex_integrand {t : ℝ} (ht : 0<t) (σ y : ℝ) :
    (t : ℂ)^(((σ : ℂ)+I*(y : ℂ))/2-1) • xiPair.f_modif t =
      (lambdaWeight σ t : ℂ) * Complex.exp (I*((y*Real.log t/2 : ℝ) : ℂ)) := by
  rw [show ((σ : ℂ)+I*(y : ℂ))/2-1 =
    ((σ/2-1 : ℝ) : ℂ) + I*((y/2 : ℝ) : ℂ) by push_cast; ring]
  rw [cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_cpow ht.le,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le,
    xiPair_f_real ht]
  unfold lambdaWeight
  push_cast
  rw [smul_eq_mul]
  rw [show (Real.log t : ℂ) * (I * ((y:ℂ)/2)) =
      I * ((y:ℂ) * (Real.log t:ℂ)/2) by ring]
  ring

private theorem lambda_complex_integral (σ y : ℝ) :
    completedRiemannZeta₀ ((σ : ℂ)+I*(y : ℂ)) =
      (1/2:ℂ) * ∫ t in Ioi (0:ℝ),
        (lambdaWeight σ t : ℂ) * Complex.exp (I*((y*Real.log t/2 : ℝ) : ℂ)) := by
  unfold completedRiemannZeta₀ HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀ mellin
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => lambda_complex_integrand ht σ y)]
  ring

private theorem lambda_weight_nonneg (σ : ℝ) {t : ℝ} (ht : 0<t) :
    0 ≤ lambdaWeight σ t :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (xiPair_f_re_nonneg ht)

private theorem lambda0_eq_lambda1 : realLambdaZero 0 = realLambdaZero 1 := by
  unfold realLambdaZero
  simpa using congrArg Complex.re (completedRiemannZeta₀_one_sub (1 : ℂ))

private theorem lambda2_value : realLambdaZero 2 = Real.pi/6-1/2 := by
  have h := completedRiemannZeta_eq 2
  have hz := riemannZeta_def_of_ne_zero (s := (2:ℂ)) (by norm_num : (2:ℂ) ≠ 0)
  rw [riemannZeta_two] at hz
  have hΓ : Gammaℝ (2:ℂ) = (Real.pi : ℂ)⁻¹ := by
    rw [Gammaℝ_def]
    norm_num [Complex.Gamma_one, Complex.cpow_neg_one]
  rw [hΓ] at hz
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h' : completedRiemannZeta (2:ℂ) = (Real.pi : ℂ)/6 := by
    field_simp [hp] at hz ⊢
    linear_combination -hz
  rw [h'] at h
  unfold realLambdaZero
  have he : completedRiemannZeta₀ (2:ℂ) = (Real.pi : ℂ)/6-1/2 := by
    linear_combination -h
  rw [show ((2:ℝ):ℂ)=2 by norm_num,he]
  norm_num [Complex.div_re,Complex.normSq_apply]

private theorem lambda1_le_one32 : realLambdaZero 1 ≤ 1/32 := by
  have hm := realLambdaZero_convex.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  have h₂ := lambda2_value
  simp only [smul_eq_mul, zero_mul, zero_add] at hm
  have hm' : realLambdaZero 1 ≤ 1/2*realLambdaZero 0+1/2*realLambdaZero 2 := by
    convert hm using 1
    norm_num
  rw [lambda0_eq_lambda1,h₂] at hm'
  linarith [Real.pi_lt_d2]

private theorem lambda0_le_one32 : realLambdaZero 0 ≤ 1/32 :=
  lambda0_eq_lambda1.le.trans lambda1_le_one32

private theorem lambda2_le_one32 : realLambdaZero 2 ≤ 1/32 := by
  rw [lambda2_value]
  linarith [Real.pi_lt_d2]

theorem completedZeta_line_norm_bound (y : ℝ) :
    ‖completedRiemannZeta₀ (1+I*(y : ℂ))‖ ≤ 1/32 := by
  rw [show (1:ℂ)+I*(y:ℂ) = ((1:ℝ):ℂ)+I*(y:ℂ) by norm_num,lambda_complex_integral]
  have heq (t : ℝ) (ht : 0<t) :
      ‖(lambdaWeight 1 t : ℂ)*Complex.exp (I*((y*Real.log t/2:ℝ):ℂ))‖ = lambdaWeight 1 t := by
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (lambda_weight_nonneg 1 ht)]
  have hi := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0:ℝ)))
    (fun t => (lambdaWeight 1 t : ℂ)*Complex.exp (I*((y*Real.log t/2:ℝ):ℂ)))
  rw [setIntegral_congr_fun measurableSet_Ioi heq] at hi
  rw [norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hi (by norm_num)).trans
    (by rw [← realLambdaZero_integral]; exact lambda1_le_one32)

theorem completedZeta_line_im_bound (y : ℝ) :
    |(completedRiemannZeta₀ (1+I*(y : ℂ))).im| ≤ |y|/16 := by
  rw [show (1:ℂ)+I*(y:ℂ) = ((1:ℝ):ℂ)+I*(y:ℂ) by norm_num,lambda_complex_integral]
  have hint : IntegrableOn (fun t : ℝ =>
      (lambdaWeight 1 t : ℂ)*Complex.exp (I*((y*Real.log t/2:ℝ):ℂ))) (Ioi 0) := by
    apply (lambda_general_mellin (1+I*(y:ℂ))).congr_fun _ measurableSet_Ioi
    intro t ht
    simpa using lambda_complex_integrand ht 1 y
  have hre := (integral_im hint).symm
  change (∫ t in Ioi (0:ℝ), (lambdaWeight 1 t : ℂ) *
    Complex.exp (I*((y*Real.log t/2:ℝ):ℂ))).im =
    ∫ t in Ioi (0:ℝ), ((lambdaWeight 1 t : ℂ) *
      Complex.exp (I*((y*Real.log t/2:ℝ):ℂ))).im at hre
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,hre,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hi := abs_integral_le_integral_abs (μ := volume.restrict (Ioi (0:ℝ)))
    (f := fun t => ((lambdaWeight 1 t : ℂ) *
      Complex.exp (I*((y*Real.log t/2:ℝ):ℂ))).im)
  have hbound : ∀ t ∈ Ioi (0:ℝ),
      |((lambdaWeight 1 t : ℂ) * Complex.exp (I*((y*Real.log t/2:ℝ):ℂ))).im| ≤
        |y| * (lambdaWeight 2 t+lambdaWeight 0 t) := by
    intro t ht
    have hw := lambda_weight_nonneg 1 ht
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,zero_mul,one_mul,sub_zero,Real.exp_zero]
    rw [abs_mul,abs_of_nonneg hw]
    have hs := Real.abs_sin_le_abs (x := y*Real.log t/2)
    have hu : |Real.log t/2| ≤ Real.exp (Real.log t/2)+Real.exp (-(Real.log t/2)) := by
      rcases le_total 0 (Real.log t/2) with h|h
      · rw [abs_of_nonneg h]
        linarith [Real.add_one_le_exp (Real.log t/2),Real.exp_pos (-(Real.log t/2))]
      · rw [abs_of_nonpos h]
        linarith [Real.add_one_le_exp (-(Real.log t/2)),Real.exp_pos (Real.log t/2)]
    have h := mul_le_mul_of_nonneg_left hs hw
    rw [mul_div_assoc,abs_mul] at h
    simp only [zero_add]
    rw [mul_div_assoc]
    refine h.trans ?_
    have hl (σ : ℝ) (a : ℝ) : lambdaWeight σ t * Real.exp (Real.log t*a) =
      lambdaWeight (σ+2*a) t := by
      unfold lambdaWeight
      rw [← Real.rpow_def_of_pos ht, mul_right_comm, ← Real.rpow_add ht]
      congr 2
      ring
    have hlp : lambdaWeight 1 t * Real.exp (Real.log t/2) = lambdaWeight 2 t := by
      convert hl 1 (1/2) using 2 <;> ring
    have hlm : lambdaWeight 1 t * Real.exp (-(Real.log t/2)) = lambdaWeight 0 t := by
      convert hl 1 (-1/2) using 2 <;> ring
    calc lambdaWeight 1 t * (|y| * |Real.log t/2|) ≤
        lambdaWeight 1 t * (|y| * (Real.exp (Real.log t/2)+Real.exp (-(Real.log t/2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hw
      _ = |y| * (lambdaWeight 2 t+lambdaWeight 0 t) := by rw [← hlp,← hlm]; ring
  have hmass := setIntegral_mono_on (hint.im.norm)
    (((lambdaWeight_integrable 2).add (lambdaWeight_integrable 0)).const_mul |y|)
    measurableSet_Ioi hbound
  have hmass' := hi.trans hmass
  rw [integral_const_mul] at hmass'
  change _ ≤ |y| * (∫ t in Ioi (0:ℝ), lambdaWeight 2 t + lambdaWeight 0 t) at hmass'
  rw [integral_add (lambdaWeight_integrable 2) (lambdaWeight_integrable 0)] at hmass' 
  have htotal := mul_le_mul_of_nonneg_left hmass' (by norm_num : (0:ℝ)≤1/2)
  have h₂ := realLambdaZero_integral 2
  have h₀ := realLambdaZero_integral 0
  have hB := mul_le_mul_of_nonneg_left (add_le_add lambda2_le_one32 lambda0_le_one32)
    (abs_nonneg y)
  refine htotal.trans ?_
  calc
    (1/2:ℝ) * (|y| * ((∫ t in Ioi (0:ℝ), lambdaWeight 2 t) +
        ∫ t in Ioi (0:ℝ), lambdaWeight 0 t)) =
      |y| * (realLambdaZero 2 + realLambdaZero 0) := by rw [h₂,h₀]; ring
    _ ≤ |y|/16 := by linarith

end

end TruthMines.Results.BeyondEndoscopySymPower
