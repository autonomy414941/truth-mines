module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TruthMines.SparseLehmer.Kernel

/-!
# Fourier coefficients of the angular sawtooth

Integrate the elementary modes on one period. The imaginary sign in the
coefficient is immaterial for the estimate, but we retain the exact formula.
-/

@[expose] public noncomputable section

namespace TruthMines.SparseLehmer

open Real MeasureTheory intervalIntegral
open scoped ComplexConjugate

def turn (t : ℝ) : ℂ := Complex.exp (↑t * Complex.I)
def mode (n : ℕ) (t : ℝ) : ℂ := conj (turn t ^ n)
def saw (z : ℂ) (t : ℝ) : ℂ := ↑(-(z * turn t)).arg

@[fun_prop] lemma turn_cont : Continuous turn := by unfold turn; fun_prop

@[fun_prop] lemma mode_cont (n : ℕ) : Continuous (mode n) := by unfold mode; fun_prop

lemma turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  rw [turn, turn, turn, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma norm_turn (s : ℝ) : ‖turn s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma turn_zero : turn 0 = 1 := by simp [turn]
lemma turn_period : turn (2 * π) = 1 := by
  simpa only [turn, Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I

private lemma mode_exp (n : ℕ) (t : ℝ) : mode n t =
    Complex.exp ((t : ℂ) * (-(n : ℂ) * Complex.I)) := by
  rw [mode, turn, ← Complex.exp_nat_mul, ← Complex.exp_conj, map_mul, map_mul,
    map_natCast, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

private lemma mode_hasDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (mode n) (mode n t * (-(n : ℂ) * Complex.I)) t := by
  simp_rw [funext (mode_exp n)]
  simpa only [id_eq, Complex.ofReal_one, one_mul] using
    ((hasDerivAt_id' t).ofReal_comp.mul_const (-(n : ℂ) * Complex.I)).cexp

private lemma conj_mode_hasDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ conj (mode n x)) (conj (mode n t) * (n * Complex.I)) t := by
  simp only [mode, starRingEnd_self_apply, turn, ← Complex.exp_nat_mul]
  convert! (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_mul
    (n : ℂ)).cexp using 1
  simp

private lemma periodic_derivative (f : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hd : ∀ t, HasDerivAt f (f t * c) t) (he : f (2 * π) = f 0) :
    ∫ t in (0 : ℝ)..(2 * π), f t = 0 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have h := integral_eq_sub_of_hasDerivAt (f := f) (f' := fun t ↦ f t * c)
    (a := 0) (b := 2 * π) (fun t _ ↦ hd t) ((hf.mul continuous_const).intervalIntegrable _ _)
  rw [he, sub_self, intervalIntegral.integral_mul_const] at h
  exact (mul_eq_zero.mp h).resolve_right hc

lemma mode_orthogonal (n m : ℕ) :
    ∫ t in (0 : ℝ)..(2 * π), mode n t * conj (mode m t) =
      if n = m then (↑(2 * π) : ℂ) else 0 := by
  split_ifs with h
  · subst m
    have he (t : ℝ) : mode n t * conj (mode n t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mode, Complex.norm_conj, norm_pow,
        norm_turn, one_pow, one_pow, Complex.ofReal_one]
    simp only [he, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  · have hc : (((m : ℂ) - n) * Complex.I) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) Complex.I_ne_zero
    apply periodic_derivative _ _ hc
    · intro t
      convert! (mode_hasDeriv n t).mul (conj_mode_hasDeriv m t) using 1
      ring
    · rw [mode, mode, mode, mode, turn_zero, turn_period]

private lemma mode_integral {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * π), mode n t = 0 := by
  apply periodic_derivative (mode n) _ (mul_ne_zero
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) Complex.I_ne_zero) (mode_hasDeriv n)
  rw [mode, mode, turn_zero, turn_period]

private lemma saw_base {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * π)) :
    saw 1 t = ↑(t - π) := by
  have he : -(1 * turn t) = turn (t - π) := by
    rw [sub_eq_add_neg, turn_add]
    have he : turn (-π) = -1 := by
      rw [turn, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      simp
    simp [he]
  rw [saw, he, turn, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma saw_base_integral {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * π), saw 1 t * mode n t = (↑(2 * π) : ℂ) * Complex.I / n := by
  let f := fun t : ℝ ↦ (↑(t - π) : ℂ) * mode n t
  have he : (∫ t in (0 : ℝ)..(2 * π), saw 1 t * mode n t) = ∫ t in (0 : ℝ)..(2 * π), f t := by
    apply integral_congr_uIoo
    rw [Set.uIoo_of_lt two_pi_pos]
    intro t ht
    simp only [f, saw_base ht]
  rw [he]
  have hc : Continuous f := by unfold f; fun_prop
  let c := -(n : ℂ) * Complex.I
  have hd (t : ℝ) : HasDerivAt f (mode n t + f t * c) t := by
    convert! (((hasDerivAt_id' t).sub_const π).ofReal_comp.mul (mode_hasDeriv n t)) using 1
    simp [f, c, mul_assoc]
  have hi := integral_eq_sub_of_hasDerivAt (f := f) (f' := fun t ↦ mode n t + f t * c)
    (a := 0) (b := 2 * π) (fun t _ ↦ hd t)
    (((mode_cont n).add (hc.mul continuous_const)).intervalIntegrable _ _)
  rw [integral_add ((mode_cont n).intervalIntegrable _ _)
    ((hc.intervalIntegrable _ _).mul_const c), mode_integral hn, zero_add,
    intervalIntegral.integral_mul_const] at hi
  apply mul_right_cancel₀ (show c ≠ 0 from mul_ne_zero
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) Complex.I_ne_zero)
  rw [hi]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [f, c, mode, turn_period, turn_zero, one_pow, map_one, mul_one, Complex.ofReal_sub,
    Complex.ofReal_zero]
  field_simp
  linear_combination ↑(2 * π) * Complex.I_sq

lemma saw_integrable (z : ℂ) : IntervalIntegrable (saw z) volume 0 (2 * π) := by
  apply (intervalIntegrable_const (c := π)).mono_fun
  · unfold saw
    exact (Complex.measurable_ofReal.comp
      (Complex.measurable_arg.comp (show Measurable fun t ↦ -(z * turn t) by fun_prop))).aestronglyMeasurable
  · filter_upwards with t
    rw [saw, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact Complex.abs_arg_le_pi _

lemma phase_turn {z : ℂ} (hz : z ≠ 0) : phase z = turn z.arg := by
  rw [phase, div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

lemma saw_integral {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * π), saw z t * mode n t =
      phase z ^ n * ((↑(2 * π) : ℂ) * Complex.I / n) := by
  let g := fun t ↦ saw 1 t * mode n t
  have hper : Function.Periodic g (2 * π) := by
    intro t
    simp [g, saw, mode, turn_add, turn_period]
  have he (t : ℝ) : saw z t * mode n t = phase z ^ n * g (z.arg + t) := by
    have hs : saw z t = saw 1 (z.arg + t) := by
      rw [saw, saw, turn_add, one_mul, ← Complex.arg_real_mul (-(turn z.arg * turn t)) (norm_pos_iff.mpr hz),
        mul_neg, ← mul_assoc, show (‖z‖ : ℂ) * turn z.arg = z from Complex.norm_mul_exp_arg_mul_I z]
    rw [hs, phase_turn hz]
    have hu : turn z.arg ^ n * conj (turn z.arg ^ n) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_turn, one_pow, one_pow,
        Complex.ofReal_one]
    unfold g
    rw [mode, mode, turn_add, mul_pow, map_mul]
    linear_combination -saw 1 (z.arg + t) * conj (turn t ^ n) * hu
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_comp_add_left, add_zero, hper.intervalIntegral_add_eq _ 0,
    zero_add]
  unfold g
  rw [saw_base_integral hn]

end TruthMines.SparseLehmer
