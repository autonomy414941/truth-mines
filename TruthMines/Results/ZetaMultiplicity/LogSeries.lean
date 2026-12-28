module

public import TruthMines.Results.ZetaMultiplicity.Mangoldt
public import TruthMines.Results.ZetaMultiplicity.EulerBound
public import Mathlib.NumberTheory.LSeries.Deriv
import all TruthMines.Core.NumberTheory.Arith.Prime.PrimeIdeal
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import Mathlib.Tactic.Linarith

/-!
# Dirichlet series of the logarithmic derivative

Expand each Euler factor in the absolutely convergent half-plane.
Absolute convergence of the series over pairs follows from the
logarithmic derivative at the real part of the argument.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT
open Arith.Prime.PIT.Analytic Filter Complex LSeries

namespace TruthMines.ZetaMultiplicity

variable {K : Type} [Field K] [NumberField K] {s : ℂ}

private def primeTerm (s : ℂ) (i : FinPlace K × ℕ) : ℂ :=
  Real.log (normReal i.1) * x i.1 s ^ (i.2 + 1)

private lemma at_place (v : FinPlace K) (hs : 1 < s.re) :
    HasSum (fun k : ℕ => primeTerm s (v, k)) (logDeriv (d v) s) := by
  have hx : ‖x v s‖ < 1 := (x_small v hs.le).trans_lt
    (inv_lt_one_of_one_lt₀ (by linarith [norm_two v]))
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  have he := (hasSum_geometric_of_norm_lt_one hx).mul_left (x v s * Real.log (normReal v))
  rw [logDeriv_apply, hd.deriv, div_eq_mul_inv, d, ← sub_eq_add_neg]
  refine he.congr_fun ?_
  intro n
  simp only [primeTerm, pow_succ]
  ring

private lemma prime_norm (s : ℂ) (i : FinPlace K × ℕ) :
    ‖primeTerm s i‖ = (primeTerm s.re i).re := by
  have hp : 0 ≤ Real.log (normReal i.1) := Real.log_nonneg (by linarith [norm_two i.1])
  rw [primeTerm, primeTerm, norm_mul, norm_real, Real.norm_of_nonneg hp, norm_pow,
    x, x, norm_exp, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_pow, ← ofReal_mul,
    ofReal_re, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

private lemma prime_sum (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    HasSum (primeTerm (K := K) s) (logDeriv (zeta K)⁻¹ s) := by
  let := Thesis.assemblyStepLTheory.{0}
  have hr : 1 < (s.re : ℂ).re := hs
  have hsum : Summable (fun i : FinPlace K × ℕ => ‖primeTerm s i‖) := by
    simp_rw [prime_norm]
    have hn : 0 ≤ fun i : FinPlace K × ℕ => (primeTerm s.re i).re := by
      intro i
      change 0 ≤ (primeTerm s.re i).re
      rw [← prime_norm s i]
      exact norm_nonneg _
    apply (summable_prod_of_nonneg hn).mpr
    have h := fun v : FinPlace K => Complex.hasSum_re (at_place v hr)
    refine ⟨fun v => (h v).summable, ?_⟩
    exact (Complex.hasSum_re (logDerivative K hr)).summable.congr fun v => (h v).tsum_eq.symm
  have ht := hsum.of_norm
  rw [← (show HasSum _ (logDeriv (zeta K)⁻¹ s) from logDerivative K hs).tsum_eq]
  have he := ht.tsum_prod
  simp_rw [(at_place _ hs).tsum_eq] at he
  exact he ▸ ht.hasSum

private lemma primeTerm_eq (s : ℂ) (i : FinPlace K × ℕ) :
    primeTerm s i = Real.log (normReal i.1) / (primePower i : ℂ)^s := by
  have hp := one_pos.trans (power_gt i)
  rw [primeTerm, x, ← Complex.exp_nat_mul, div_eq_mul_inv, cpow_def_of_ne_zero
    (Nat.cast_ne_zero.mpr hp.ne'), ← exp_neg, ← ofReal_natCast (primePower i), ← ofReal_log (Nat.cast_nonneg (primePower i)),
    power_log, ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one, normReal]
  push_cast
  ring_nf

/-- Rational indexing of the ideal von Mangoldt function. -/
def coefficients (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ := mangoldt K n

theorem log_series (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    LSeriesHasSum (coefficients K) s (logDeriv (zeta K)⁻¹ s) := by
  refine ((prime_sum K hs).tsum_fiberwise primePower).congr_fun ?_
  intro n
  rw [term_def]
  by_cases hn : n = 0
  · have : IsEmpty (primePower (K := K) ⁻¹' {n}) := by
      constructor
      intro i
      exact (one_pos.trans (power_gt i.val)).ne' ((show primePower i.val = n from i.property).trans hn)
    simp [hn, tsum_empty]
  rw [ite_eq_right hn, coefficients, mangoldt, ofReal_tsum, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [primeTerm_eq, show primePower i.val = n from i.property, div_eq_mul_inv]
  rfl

theorem log_abscissa (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    abscissaOfAbsConv (coefficients K) < s.re := by
  obtain ⟨r, hr, hu⟩ := exists_between hs
  exact (log_series K (s := r) hr).LSeriesSummable.abscissaOfAbsConv_le.trans_lt
    (by simpa using hu)

theorem inv_log (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    logDeriv (zeta K)⁻¹ s = -logDeriv (zeta K) s := by
  change logDeriv (fun z => (zeta K z)⁻¹) s = _
  simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] using
    logDeriv_fun_zpow (zeta_clear K hs).analytic.differentiableAt (-1)

open scoped Topology

/-- The absolutely convergent real series to the right of the pole. -/
def mass (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  (logDeriv (zeta K)⁻¹ x).re

theorem mass_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ => mass K (1 + 1/n) / n) atTop (𝓝 1) := by
  let := Thesis.assemblyStepLTheory.{0}
  obtain ⟨g, hg, he⟩ := pole K 1
  rw [res_one] at he
  have ht : Tendsto (fun n : ℕ => ((1 / n : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hz := ht.const_add 1
  rw [add_zero] at hz
  have hw : Tendsto (fun n : ℕ => (1 : ℂ) + ↑(1 / n : ℝ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have hl := (continuous_re.tendsto _).comp ((ht.mul (hg.tendsto.comp hz)).const_add 1)
  rw [zero_mul, add_zero, one_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, eventually_gt_atTop 0] with n hr hn
  change _ = (logDeriv (L K)⁻¹ (↑(1 + 1/n : ℝ))).re / n
  simp only [Function.comp_apply, ofReal_add, ofReal_one, hr, add_sub_cancel_left, Int.cast_one]
  conv_rhs => rw [div_eq_inv_mul, ← one_div (n : ℝ), ← re_ofReal_mul]
  congr 1
  have : ((1 / n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem mass_le (K : Type) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, mass K (1 + 1/n) ≤ 2*n := by
  filter_upwards [(mass_limit K).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop 0] with n h hn
  exact ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp h).le

end TruthMines.ZetaMultiplicity
