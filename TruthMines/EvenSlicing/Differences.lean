module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A positive formula for differences of iterated tails
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open Finset

/-- The signed coefficients of the reversed forward difference. -/
def signBin (n i : ℕ) : ℝ := (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n - i) * n.choose i)

lemma signBin_mass (n : ℕ) :
    ∑ i ∈ range (n+1), |signBin n i| = (2 : ℝ)^n := by
  simp only [signBin, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

def changeSum (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (-1 : ℝ)^n * (fwdDiff h)^[n] f x

lemma changeSum_eq (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    changeSum n h f x = ∑ i ∈ range (n+1), signBin n i * f (x + i*h) := by
  rw [changeSum, fwdDiff_iter_eq_sum_shift, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [signBin, zsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_assoc]

lemma changeSum_step (n : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    changeSum (n+1) h f x = changeSum n h f x - changeSum n h f (x+h) := by
  simp only [changeSum, Function.iterate_succ_apply', fwdDiff, pow_succ]
  ring

lemma signBin_zero {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range (n+1), signBin n i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e := changeSum_eq (m+1) 0 (fun _ => 1) 0
  simpa [changeSum_step] using e.symm

def primitive (B : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ u in t..B, f u

lemma primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (B t : ℝ) :
    HasDerivAt (primitive B f) (-f t) t :=
  intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t B)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma primitive_cont {f : ℝ → ℝ} (hf : Continuous f) (B : ℝ) :
    Continuous (primitive B f) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_deriv hf B t).continuousAt

lemma iter_cont {f : ℝ → ℝ} (hf : Continuous f) (B : ℝ) (n : ℕ) :
    Continuous ((primitive B)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact primitive_cont ih B

lemma primitive_formula {f : ℝ → ℝ} (hf : Continuous f) (B t : ℝ) (n : ℕ) :
    (∫ u in t..B, (u-t)^n * f u) = (n.factorial : ℝ) * (primitive B)^[n+1] f t := by
  induction n generalizing f with
  | zero => simp [primitive]
  | succ n ih =>
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := t) (b := B)
      (u := fun x => (x-t)^(n+1)) (v := primitive B f)
      (u' := fun x => (↑n+1:ℝ)*(x-t)^n) (v' := fun x => -f x)
      (fun x _ => by simpa using ((hasDerivAt_id' x).sub_const t).fun_pow (n+1))
      (fun x _ => primitive_deriv hf B x)
      (by exact (by fun_prop : Continuous (fun x : ℝ => (↑n+1:ℝ)*(x-t)^n)).intervalIntegrable t B)
      (hf.neg.intervalIntegrable t B)
    have h0 : primitive B f B = 0 := by simp [primitive]
    simp only [h0, mul_zero, sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul,
      mul_neg, intervalIntegral.integral_neg, zero_sub, neg_inj] at h
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, ih (primitive_cont hf B)] at h
    rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc,
      Function.iterate_succ_apply (primitive B) (n+1)]

private lemma deriv_change {f : ℝ → ℝ} (hf : Continuous f) (B h : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (changeSum n h (primitive B f)) (-changeSum n h f x) x := by
  change HasDerivAt (fun y => changeSum n h (primitive B f) y) _ x
  induction n generalizing x with
  | zero => simpa [changeSum] using primitive_deriv hf B x
  | succ n ih =>
    have hh := (ih x).fun_sub ((ih (x+h)).comp_add_const x h)
    simpa only [changeSum_step, neg_sub_neg, neg_sub] using hh

theorem primitive_mean {f : ℝ → ℝ} (hf : Continuous f) (B : ℝ) (n : ℕ)
    {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    ∃ c ∈ Icc t (t+n*h), changeSum n h ((primitive B)^[n] f) t = h^n * f c := by
  induction n generalizing t with
  | zero => exact ⟨t, by simp, by simp [changeSum]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', changeSum_step]
    rcases hh.eq_or_lt with rfl | hh
    · exact ⟨t, by simp, by simp⟩
    have d := deriv_change (iter_cont hf B n) B h n
    obtain ⟨x, ⟨hx,hx'⟩, ex⟩ := exists_hasDerivAt_eq_slope _ _
      (show t < t+h by linarith) (continuous_iff_continuousAt.mpr
        fun x => (d x).continuousAt).continuousOn (fun x _ => d x)
    obtain ⟨c, ⟨hc,hc'⟩, ec⟩ := ih x
    refine ⟨c, ⟨hx.le.trans hc, by push_cast; linarith⟩, ?_⟩
    rw [ec, add_sub_cancel_left] at ex
    rw [eq_div_iff hh.ne'] at ex
    rw [pow_succ]
    linarith

end TruthMines.EvenSlicing
