module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Principal


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

def traceC (a : Block) : ℂ :=
  (∑ i, (orbital (a i i) + a i i 9 / a i i 0)) -
  ∑ i, ∑ j, a i j 6 * a j i 6 / (2 * a i i 0 * a j j 0)

lemma trace_re (a : Block) : trace a = (traceC a).re := by
  simp only [trace, traceC, Complex.sub_re, Complex.re_sum]

lemma flatA_traceC (x y : ℂ) :
    traceC (flatA x y) = -8 - (32/3)*(x^2+y^2) := by
  simp only [traceC, orbital, flatA, jet]
  simp [show ∀ i, diag i i = 1 by simp [diag], ← Finset.sum_div, pol_square]
  norm_num [Fin.sum_univ_four, spinSquare]
  ring

lemma flatP_traceC (x y : ℂ) :
    traceC (flatP 1 x y) = 8 + (32/3)*(x^2+y^2) := by
  simp only [traceC, orbital, flatP, jet]
  simp [show ∀ i, diag i i = 1 by simp [diag], ← Finset.sum_div, pol_square]
  norm_num [Fin.sum_univ_four, spinSquare]
  ring

lemma flatA_trace (x y : ℝ) :
    trace (flatA x y) = -8 - (32/3)*(x^2+y^2) := by
  rw [trace_re, flatA_traceC]
  refine Eq.trans ?_ (Complex.ofReal_re _)
  apply congrArg Complex.re
  push_cast
  rfl

lemma flatP_trace (x y : ℝ) :
    trace (flatP 1 x y) = 8 + (32/3)*(x^2+y^2) := by
  rw [trace_re, flatP_traceC]
  refine Eq.trans ?_ (Complex.ofReal_re _)
  apply congrArg Complex.re
  push_cast
  rfl

lemma flatLap_scalar (x y : ℝ) :
    scalar (flatLap x y) = 2 - (8/3)*(x^2+y^2) := by
  have h : orbital (flatLap x y) = ((2 - (8/3)*(x^2+y^2) : ℝ) : ℂ) := by
    simp [orbital, flatLap, jet]
    ring
  rw [scalar, h]
  have hs : flatLap x y 9 = 0 ∧ flatLap x y 6 = 0 := by simp [flatLap, jet]
  rw [hs.1, hs.2]
  simp only [zero_div, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, Complex.ofReal_re]

lemma eye_first : firstInv eye = eye := by
  funext i j k
  by_cases h : i = j
  · subst j
    fin_cases k <;> simp [firstInv, eye, recip, atom, jet]
  · fin_cases k <;> simp [firstInv, eye, h, recip, atom, jet]

lemma eye_inv : inv eye = eye := by
  have hz (i l j : Axis) : mul (eye i l) (eye l j) 9 = 0 := by
    by_cases h : i = l
    · simp only [eye, ite_eq_left h, mul_one_left]
      split <;> simp [atom, jet]
    · simp [eye, h, mul_zero_left]
  funext i j
  simp only [inv, eye_first, hz, Finset.sum_const_zero, zero_div, neg_zero]
  funext k
  fin_cases k <;> simp [jet]

lemma eye_trace : trace eye = 0 := by
  have h (i j : Axis) : eye i j 6 = 0 := by
    unfold eye
    split <;> simp [atom, jet]
  simp only [trace, h, zero_mul, zero_div, Complex.zero_re, Finset.sum_const_zero]
  simp [orbital, eye, atom, jet]

end

end TruthMines.Results.WilsonThinSlope
