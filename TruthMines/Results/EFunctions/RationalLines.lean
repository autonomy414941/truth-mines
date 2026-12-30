module

public import TruthMines.Results.EFunctions.Statement
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.Core.Algebra.Polynomial.Wronskian

/-!
# Ratios in a polynomial differential system

Any two nonzero rational functions with the same logarithmic derivative
are constant multiples of one another. We work with numerator and
denominator pairs to keep later arguments over the polynomial ring.
-/

public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial

lemma ratio_constant {p q : Poly} (hq : q ≠ 0)
    (h : derivative p * q = p * derivative q) : ∃ t : ℚ, p = C t * q :=
  TruthMines.Core.Algebra.Polynomial.Wronskian.eq_C_mul_of_derivative_wronskian hq h

/-- A fixed pair represents all ratios satisfying a given equation.
The numerator may be zero if the equation admits no nonzero ratio. -/
lemma ratio_model (g a : Poly) (hg : g ≠ 0) :
    ∃ p q : Poly, q ≠ 0 ∧ ∀ x y : Poly, y ≠ 0 →
      g * (derivative x * y - x * derivative y) = a * x * y →
      ∃ t : ℚ, x * q = C t * (y * p) := by
  by_cases he : ∃ p q : Poly, p ≠ 0 ∧ q ≠ 0 ∧
      g * (derivative p * q - p * derivative q) = a * p * q
  · obtain ⟨p,q,hp,hq,h⟩ := he
    refine ⟨p,q,hq,fun x y hy hxy => ratio_constant (mul_ne_zero hy hp) ?_⟩
    rw [derivative_mul, derivative_mul]
    apply mul_left_cancel₀ hg
    linear_combination p * q * hxy - x * y * h
  · refine ⟨0, 1, one_ne_zero, fun x y hy h => ⟨0, ?_⟩⟩
    have hx : x = 0 := by_contra fun hn => he ⟨x,y,hn,hy,h⟩
    simp [hx]

end TruthMines.EFunctions
