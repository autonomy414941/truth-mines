module

public import TruthMines.Results.ZetaMultiplicity.LogSeries
public import TruthMines.Results.ZetaMultiplicity.ProbeUpper
import Mathlib.Tactic.Linarith

/-! # The Dirichlet series of the triangular average -/

@[expose] public noncomputable section

open Complex Filter LSeries Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {s : ℂ}

private lemma iterate_log (n m : ℕ) :
    logMul^[n] (coefficients K) m = ↑((Real.log m)^n * mangoldt K m) := by
  induction n with
  | zero => simp [coefficients]
  | succ n ih =>
    rw [Function.iterate_succ_apply', logMul, ih, ← ofReal_natCast m,
      ← ofReal_log (Nat.cast_nonneg m), pow_succ]
    push_cast
    ring

private lemma term_eq (s : ℂ) (n m : ℕ) :
    term (logMul^[n] (coefficients K)) s m =
      ↑((Real.log m)^n * mangoldt K m) * exp (-s * ↑(Real.log m)) := by
  by_cases hm : m = 0
  · simp [hm, term_def, mangoldt_zero]
  rw [term_of_ne_zero hm, iterate_log, div_eq_mul_inv, cpow_def_of_ne_zero
    (Nat.cast_ne_zero.mpr hm), ← exp_neg, ← ofReal_natCast m,
    ← ofReal_log (Nat.cast_nonneg m), mul_comm _ s, neg_mul]

theorem jet_series (hs : 1 < s.re) (n : ℕ) :
    HasSum (fun m : ℕ => ↑(mangoldt K m * (Real.log m)^n / n.factorial) *
      exp (-s * ↑(Real.log m))) (-jet n (zeta K) s) := by
  have he : logDeriv (zeta K) =ᶠ[𝓝 s] -LSeries (coefficients K) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    rw [Pi.neg_apply, (log_series K hz).LSeries_eq, inv_log K hz, neg_neg]
  have ha := log_abscissa K hs
  have hr := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (f := logMul^[n] (coefficients K)) (s := s) (by rwa [abscissaOfAbsConv_logPowMul])
  rw [jet, he.iteratedDeriv_eq, iteratedDeriv_neg, LSeries_iteratedDeriv n ha,
    mul_neg, neg_neg, ← mul_assoc, div_mul_eq_mul_div, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  apply (hr.hasSum.mul_left (1 / (n.factorial : ℂ))).congr_fun
  intro m
  rw [term_eq]
  push_cast
  ring

/-- Heights at which the series is sampled. -/
def linePoint (t : ℝ) : ℂ := 3 / 2 + t * I

@[simp] theorem linePoint_re (t : ℝ) : (linePoint t).re = 3/2 := by simp [linePoint]

@[simp] theorem linePoint_im (t : ℝ) : (linePoint t).im = t := by simp [linePoint]

/-- Oscillatory factor at real frequency `x` and height `t`. -/
def phase (x t : ℝ) : ℂ := exp (↑(-x*t) * I)

@[simp] theorem phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := norm_exp_ofReal_mul_I _

/-- A triangularly weighted exponential polynomial. -/
def taper (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, (N - (n : ℝ)) * (x^n / n.factorial)

/-- The coefficient of the logarithmic derivative with the two shifts combined. -/
def sampleCoeff (N m : ℕ) : ℝ :=
  mangoldt K m * (1 - Real.exp (-2 * Real.log m)) * Real.exp (-(3/2) * Real.log m) *
    taper N (Real.log m)

private lemma jet_shifted (n : ℕ) (t : ℝ) :
    HasSum (fun m : ℕ => mangoldt K m * (1 - Real.exp (-2 * Real.log m)) *
      Real.exp (-(3/2) * Real.log m) * ((Real.log m)^n / n.factorial) *
      (phase (Real.log m) t).re)
      (-(jet n (zeta K) (linePoint t)).re + (jet n (zeta K) (linePoint t + 2)).re) := by
  have h := (jet_series K (s := linePoint t) (by simp; norm_num) n).sub
    (jet_series K (s := linePoint t + 2) (by simp; norm_num) n)
  have hr := Complex.hasSum_re h
  rw [sub_neg_eq_add, add_re, neg_re] at hr
  apply hr.congr_fun
  intro m
  have h1 : exp (-(linePoint t) * (Real.log m : ℂ)) =
      (Real.exp (-(3 / 2) * Real.log m) : ℂ) * phase (Real.log m) t := by
    rw [ofReal_exp, phase, ← exp_add, linePoint]
    push_cast
    congr 1
    ring
  have h2 : exp (-(linePoint t + 2) * (Real.log m : ℂ)) =
      exp (-(linePoint t) * (Real.log m : ℂ)) * (Real.exp (-2 * Real.log m) : ℂ) := by
    rw [ofReal_exp, ← exp_add]
    push_cast
    congr 1
    ring
  rw [h2, h1, sub_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, mul_re,
    ofReal_re, ofReal_im, re_ofReal_mul]
  ring

theorem sample_sum (N : ℕ) (t : ℝ) :
    HasSum (fun m => sampleCoeff K N m * (phase (Real.log m) t).re)
      (-jetDifference K N (linePoint t)) := by
  have h := hasSum_sum (s := range N) fun n _ => (jet_shifted K n t).mul_left ((N:ℝ) - n)
  simp only [mul_add, mul_neg, sum_add_distrib, sum_neg_distrib] at h
  rw [jetDifference, triangle, triangle, neg_sub, sub_eq_neg_add]
  refine h.congr_fun ?_
  intro m
  rw [sampleCoeff, taper, mul_sum, sum_mul]
  apply sum_congr rfl
  intro n _
  ring

end TruthMines.ZetaMultiplicity
