module

public import TruthMines.Results.TwistDivisors.Characters
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Summable envelopes for the prime log and the polar translation -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data

def wt (i : Twist) := (1 + Real.log i.q) / (i.q : ℝ) ^ 4

lemma wt_nonneg (i : Twist) : 0 ≤ wt i := by
  unfold wt
  have := Real.log_nonneg (q_one i)
  positivity

lemma wt_summable : Summable wt := by
  refine Summable.of_nonneg_of_le wt_nonneg (fun i => ?_)
    ((conductor_sum (by norm_num : (2 : ℝ) < 3)).mul_left 2)
  have h : 0 < (i.q : ℝ) := q_pos i
  rw [wt, Real.rpow_neg h.le, show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  linarith [Real.log_le_sub_one_of_pos h]

def W := ∑' i, wt i
lemma W_nonneg : 0 ≤ W := tsum_nonneg wt_nonneg

lemma summable_log_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun p : Nat.Primes => Real.log p * (p : ℝ) ^ (-s) := by
  let d := (s - 1) / 2
  have hd : 0 < d := by unfold d; linarith
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    ((Nat.Primes.summable_rpow.mpr (show d - s < -1 by unfold d; linarith)).div_const d)
  · have := Real.log_nonneg (prime_one p)
    positivity
  · rw [sub_eq_add_neg, Real.rpow_add (prime_pos p), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Real.log_le_rpow_div (prime_pos p).le hd) (by positivity)

def pt (x t : ℝ) : ℂ := x + (t : ℂ) * I

@[simp] lemma pt_re (x t : ℝ) : (pt x t).re = x := by simp [pt]
@[simp] lemma pt_im (x t : ℝ) : (pt x t).im = t := by simp [pt]

@[fun_prop] lemma pt_cont (x : ℝ) : Continuous (pt x) := by unfold pt;fun_prop

lemma norm_exp_sub_exp_le (u v : ℂ) :
    ‖cexp u - cexp v‖ ≤ max ‖cexp u‖ ‖cexp v‖ * ‖u - v‖ := by
  let V := {z : ℂ | z.re ≤ max u.re v.re}
  have hu : u ∈ V := le_max_left u.re v.re
  have hv : v ∈ V := le_max_right u.re v.re
  refine (convex_halfSpace_re_le (max u.re v.re)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) ?_ hv hu
  intro z hz
  simp only [norm_exp]
  exact (Real.exp_le_exp.mpr hz).trans_eq (Real.exp_monotone.map_max)

end TruthMines.Results.TwistDivisors
