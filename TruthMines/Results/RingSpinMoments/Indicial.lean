module

public import TruthMines.Results.RingSpinMoments.WeightedIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The smooth solution of 2 x y' − y = q and a smooth division formula. -/
@[expose] public noncomputable section
open Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {q : ℝ → ℝ}

lemma smooth_remainder (hq : ContDiff ℝ ∞ q) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ a 0 = deriv q 0 ∧ ∀ x, q x = q 0 + x * a x := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hq
  refine ⟨average 1 0 (deriv q),average_smooth _ _ hc,?_,?_⟩
  · simp [average]
  intro x
  have hi := (continuous_const.fun_mul (average_cont 1 0 hc.continuous x)
    (f := fun _ => x)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => q (s*x)) (fun s _ => by
      convert ((hd (s*x)).hasDerivAt.comp s ((hasDerivAt_id' s).mul_const x)) using 1
      · rfl
      simp [mul_comm]) hi
  rw [intervalIntegral.integral_const_mul, one_mul, zero_mul] at hf
  unfold average
  rw [hf]
  ring

lemma integrate_weight (hq : ContDiff ℝ ∞ q) (x : ℝ) :
    average 2 0 q x + 2*x * average 2 2 (deriv q) x = q x := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hq
  have hi := (average_cont 2 0 hq.continuous x).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have hj := (continuous_const.fun_mul (average_cont 2 2 hc.continuous x)
    (f := fun _ => 2*x)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => s * q (s^2*x)) (fun s _ => by
      convert (hasDerivAt_id' s).mul ((hd (s^2*x)).hasDerivAt.comp s
        ((hasDerivAt_pow 2 s).mul_const x)) using 1
      · rfl
      simp only [Function.comp_apply]
      norm_num
      ring) (hi.add hj)
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul] at hf
  unfold average
  simpa only [one_pow,one_mul,zero_mul,sub_zero] using hf

/-- An integral solution adapted to the simple zero of the quartic. -/
lemma solve_indicial (hq : ContDiff ℝ ∞ q) :
    ∃ y : ℝ → ℝ, ContDiff ℝ ∞ y ∧ ∀ x, 2*x*deriv y x - y x = q x := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hq
  let I := average 2 0 (deriv q)
  have hI := average_smooth 2 0 hc
  refine ⟨fun x => -q x + 2*x*I x, hq.neg.add
    ((contDiff_const.mul contDiff_id).mul hI),?_⟩
  intro x
  have hh := (hd x).hasDerivAt.neg.add (((hasDerivAt_id' x).const_mul 2).mul
    (average_deriv 2 0 hc x))
  erw [hh.deriv]
  have he := integrate_weight hc x
  unfold I
  rw [show 0+2=2 from rfl]
  linear_combination 2*x*he

end Chart

end TruthMines.Results.RingSpinMoments
